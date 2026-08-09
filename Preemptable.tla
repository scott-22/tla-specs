--------------------------- MODULE Preemptable ---------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANT Sandboxes, UnreliableNetworks, UnreliableTiming

ProcStates == { "INIT", "RUNNING", "TERMINATED" }
LockStates == { "FREE", "ACQUIRED", "COMMITTED" }

(* Model each sandbox as being on a separate worker. Note that
 * this is a strict superset of behaviours where sandboxes are
 * on the same worker (i.e, there exists an interleaving that
 * makes the state identical).
 * For simplicity, a sandbox and the worker it belongs to will
 * share the same ID. That is, the map of sandbox |-> worker
 * is just the identity function. *)
Workers == Sandboxes

(* --algorithm SandboxNames {

variables
    Lock = "NONE",
    LockState = "FREE",
    Proc = [s \in Sandboxes |-> "INIT"],
    Acquiring = [s \in Sandboxes |-> FALSE],
    Critical = [s \in Sandboxes |-> FALSE],
    WorkerLiveness = [w \in Workers |-> TRUE],
    HeartbeatNetworkFailure = [w \in Workers |-> FALSE],
    LastHeartbeat = [w \in Workers |-> FALSE],
    LastSweep = [w \in Workers |-> FALSE];

define {
    CriticalWorkers == {s \in Sandboxes: Critical[s]}

    \* Naming helpers. We represent a process as a pair (tag, id)
    \* to avoid naming collisions (each process needs a unique name)

    Process(tag) == <<tag>>
    SandboxProcess(tag) == {tag} \X Sandboxes
    WorkerProcess(tag) == {tag} \X Workers
    SandboxId(name) == name[2]
    WorkerId(name) == name[2]

    \* Model correctness

    TypeOk ==
        /\ Lock \in Sandboxes \cup {"NONE"}
        /\ LockState \in LockStates
        /\ Proc \in [Sandboxes -> ProcStates]
        /\ Acquiring \in [Sandboxes -> BOOLEAN]
        /\ Critical \in [Sandboxes -> BOOLEAN]
        /\ WorkerLiveness \in [Workers -> BOOLEAN]
        /\ HeartbeatNetworkFailure \in [Workers -> BOOLEAN]
        /\ LastHeartbeat \in [Workers -> BOOLEAN]
        /\ LastSweep \in [Workers -> BOOLEAN]
    
    CriticalOnlyIfRunning ==
        \A s \in Sandboxes: Critical[s] => Proc[s] = "RUNNING"
    
    \* Lock State

    Preemptable ==
        \/ LockState = "FREE"
        \/ /\ LockState = "COMMITTED"
           /\ (~WorkerLiveness[Lock] \/ Proc[Lock] = "TERMINATED")

    \* Properties

    MutualExclusion ==
        \A s \in Sandboxes: Critical[s] => (Lock = s /\ ~Preemptable)
    
    EventualMutualExclusion ==
        \A s \in Sandboxes: (Critical[s] /\ Lock # s) ~> [](~Critical[s])

    Liveness ==
        \A s \in Sandboxes: (~Critical[s] /\ Lock = s /\ ~Preemptable) ~> Critical[s] \/ Preemptable

    \* Timing relations

    AcquiringCompleteBeforeLockExpiry ==
        \/ \A s \in Sandboxes: ~Acquiring[s]
        \/ UnreliableTiming

    HeartbeatBeforeWorkerSweep(worker) ==
        \/ LastHeartbeat[worker]
        \/ UnreliableTiming
    
    SweepBeforeWorkerExpiry(worker) ==
        \/ LastSweep[worker]
        \/ UnreliableTiming
}

macro acquire(id) {
    Lock := id;
    LockState := "ACQUIRED";
    Acquiring[id] := TRUE;
}

macro abort(id) {
    Acquiring[id] := FALSE;
    LastHeartbeat[WorkerId(self)] := FALSE;
    LastSweep[WorkerId(self)] := FALSE;
}

macro commit(id) {
    LockState := "COMMITTED";
    Acquiring[id] := FALSE;
}

macro release() {
    Lock := "NONE";
    LockState := "FREE";
}

(* Create sandbox and acquire lease *)
fair process (sandboxcreation \in SandboxProcess("SandboxCreation")) {
    Create:
        either {
            (* Create a named sandbox *)
            AcquireBeforeSchedule:
                await Preemptable;
                acquire(SandboxId(self));
            ScheduleAfterAcquire:
                either {
                    if (~HeartbeatNetworkFailure[WorkerId(self)]) {
                        Proc[SandboxId(self)] := "RUNNING";
                        Critical[SandboxId(self)] := TRUE;
                    } else {
                        abort(SandboxId(self));
                        goto AcquireBeforeSchedule;
                    };
                } or {
                    await UnreliableNetworks;
                    abort(SandboxId(self));
                    goto AcquireBeforeSchedule;
                };
            CommitAfterSchedule:
                either {
                    if (Lock = SandboxId(self)) {
                        commit(SandboxId(self));
                    } else {
                        abort(SandboxId(self));
                        goto Done;
                    };
                } or {
                    await UnreliableNetworks;
                    abort(SandboxId(self));
                    (* Below line isn't feasible in practice, mutex violation occurs here!
                     * Can fix this by by making commits done via heartbeat. *)
                    Critical[SandboxId(self)] := FALSE;
                    goto Done;
                };
        } or {
            (* Set name on an existing unnamed sandbox *)
            ScheduleBeforeAcquire:
                Proc[SandboxId(self)] := "RUNNING";
            AcquireAfterSchedule:
                await Preemptable;
                acquire(SandboxId(self));
            BecomeCritical:
                either {
                    if (
                        /\ Proc[SandboxId(self)] = "RUNNING"
                        /\ ~HeartbeatNetworkFailure[WorkerId(self)]
                    ) {
                        Critical[SandboxId(self)] := TRUE;
                    } else {
                        abort(SandboxId(self));
                        goto AcquireAfterSchedule;
                    };
                } or {
                    await UnreliableNetworks;
                    abort(SandboxId(self));
                    goto AcquireAfterSchedule;
                };
            CommitAfterAcquire:
                either {
                    if (Lock = SandboxId(self)) {
                        commit(SandboxId(self));
                    } else {
                        abort(SandboxId(self));
                        goto Done;
                    };
                } or {
                    await UnreliableNetworks;
                    abort(SandboxId(self));
                    (* Below line isn't feasible in practice, mutex violation occurs here!
                     * Can fix this by by making commits done via heartbeat. *)
                    Critical[SandboxId(self)] := FALSE;
                    goto Done;
                };
        };
}

(* Allow termination at any time *)
process (sandbox \in SandboxProcess("SandboxRunning")) {
    CriticalSection:
        await Critical[SandboxId(self)] /\ ~Acquiring[SandboxId(self)];
    Release:
        Critical[SandboxId(self)] := FALSE;
        if (Lock = SandboxId(self)) {
            release();
        };
    Terminate:
        Proc[SandboxId(self)] := "TERMINATED";
}

(* Refresh worker liveness *)
fair process (workerheartbeat \in WorkerProcess("WorkerHeartbeat")) {
    Heartbeat:
        while (TRUE) {
            LastHeartbeat[WorkerId(self)] := TRUE;
            either {
                HeartbeatNetworkFailure[WorkerId(self)] := FALSE;
                WorkerLiveness[WorkerId(self)] := TRUE;
                if (Critical[SandboxId(self)] /\ Lock # SandboxId(self)) {
                    Critical[SandboxId(self)] := FALSE;
                    Proc[SandboxId(self)] := "TERMINATED";
                };
            } or {
                await UnreliableNetworks;
                HeartbeatNetworkFailure[WorkerId(self)] := TRUE;
            };
            LastSweep[WorkerId(self)] := FALSE;
        };
}

(* Killswitch on heartbeat failures *)
fair process (workersweep \in WorkerProcess("WorkerSweep")) {
    Sweep:
        while (TRUE) {
            await HeartbeatBeforeWorkerSweep(WorkerId(self));
            LastSweep[WorkerId(self)] := TRUE;
            if (
                /\ Critical[SandboxId(self)]
                /\ HeartbeatNetworkFailure[WorkerId(self)]
            ) {
                Critical[SandboxId(self)] := FALSE;
                Proc[SandboxId(self)] := "TERMINATED";
            };
        };
}

(* Expire worker liveness if no heartbeat *)
fair process (workerliveness \in WorkerProcess("WorkerLivenessExpiry")) {
    WorkerExpire:
        while (TRUE) {
            await SweepBeforeWorkerExpiry(WorkerId(self));
            if (HeartbeatNetworkFailure[WorkerId(self)]) {
                WorkerLiveness[WorkerId(self)] := FALSE;
            };
            LastSweep[WorkerId(self)] := FALSE;
        };
}

(* Expire uncommitted lock *)
fair process (lockproc = Process("LockExpiry")) {
    LockExpire:
        while (TRUE) {
            await AcquiringCompleteBeforeLockExpiry;
            if (LockState = "ACQUIRED") {
                release();
            };
        };
}

} *)
\* BEGIN TRANSLATION (chksum(pcal) = "3773c2fc" /\ chksum(tla) = "f0d53afd")
VARIABLES pc, Lock, LockState, Proc, Acquiring, Critical, WorkerLiveness, 
          HeartbeatNetworkFailure, LastHeartbeat, LastSweep

(* define statement *)
CriticalWorkers == {s \in Sandboxes: Critical[s]}




Process(tag) == <<tag>>
SandboxProcess(tag) == {tag} \X Sandboxes
WorkerProcess(tag) == {tag} \X Workers
SandboxId(name) == name[2]
WorkerId(name) == name[2]



TypeOk ==
    /\ Lock \in Sandboxes \cup {"NONE"}
    /\ LockState \in LockStates
    /\ Proc \in [Sandboxes -> ProcStates]
    /\ Acquiring \in [Sandboxes -> BOOLEAN]
    /\ Critical \in [Sandboxes -> BOOLEAN]
    /\ WorkerLiveness \in [Workers -> BOOLEAN]
    /\ HeartbeatNetworkFailure \in [Workers -> BOOLEAN]
    /\ LastHeartbeat \in [Workers -> BOOLEAN]
    /\ LastSweep \in [Workers -> BOOLEAN]

CriticalOnlyIfRunning ==
    \A s \in Sandboxes: Critical[s] => Proc[s] = "RUNNING"



Preemptable ==
    \/ LockState = "FREE"
    \/ /\ LockState = "COMMITTED"
       /\ (~WorkerLiveness[Lock] \/ Proc[Lock] = "TERMINATED")



MutualExclusion ==
    \A s \in Sandboxes: Critical[s] => (Lock = s /\ ~Preemptable)

EventualMutualExclusion ==
    \A s \in Sandboxes: (Critical[s] /\ Lock # s) ~> [](~Critical[s])

Liveness ==
    \A s \in Sandboxes: (~Critical[s] /\ Lock = s /\ ~Preemptable) ~> Critical[s] \/ Preemptable



AcquiringCompleteBeforeLockExpiry ==
    \/ \A s \in Sandboxes: ~Acquiring[s]
    \/ UnreliableTiming

HeartbeatBeforeWorkerSweep(worker) ==
    \/ LastHeartbeat[worker]
    \/ UnreliableTiming

SweepBeforeWorkerExpiry(worker) ==
    \/ LastSweep[worker]
    \/ UnreliableTiming


vars == << pc, Lock, LockState, Proc, Acquiring, Critical, WorkerLiveness, 
           HeartbeatNetworkFailure, LastHeartbeat, LastSweep >>

ProcSet == (SandboxProcess("SandboxCreation")) \cup (SandboxProcess("SandboxRunning")) \cup (WorkerProcess("WorkerHeartbeat")) \cup (WorkerProcess("WorkerSweep")) \cup (WorkerProcess("WorkerLivenessExpiry")) \cup {Process("LockExpiry")}

Init == (* Global variables *)
        /\ Lock = "NONE"
        /\ LockState = "FREE"
        /\ Proc = [s \in Sandboxes |-> "INIT"]
        /\ Acquiring = [s \in Sandboxes |-> FALSE]
        /\ Critical = [s \in Sandboxes |-> FALSE]
        /\ WorkerLiveness = [w \in Workers |-> TRUE]
        /\ HeartbeatNetworkFailure = [w \in Workers |-> FALSE]
        /\ LastHeartbeat = [w \in Workers |-> FALSE]
        /\ LastSweep = [w \in Workers |-> FALSE]
        /\ pc = [self \in ProcSet |-> CASE self \in SandboxProcess("SandboxCreation") -> "Create"
                                        [] self \in SandboxProcess("SandboxRunning") -> "CriticalSection"
                                        [] self \in WorkerProcess("WorkerHeartbeat") -> "Heartbeat"
                                        [] self \in WorkerProcess("WorkerSweep") -> "Sweep"
                                        [] self \in WorkerProcess("WorkerLivenessExpiry") -> "WorkerExpire"
                                        [] self = Process("LockExpiry") -> "LockExpire"]

Create(self) == /\ pc[self] = "Create"
                /\ \/ /\ pc' = [pc EXCEPT ![self] = "AcquireBeforeSchedule"]
                   \/ /\ pc' = [pc EXCEPT ![self] = "ScheduleBeforeAcquire"]
                /\ UNCHANGED << Lock, LockState, Proc, Acquiring, Critical, 
                                WorkerLiveness, HeartbeatNetworkFailure, 
                                LastHeartbeat, LastSweep >>

AcquireBeforeSchedule(self) == /\ pc[self] = "AcquireBeforeSchedule"
                               /\ Preemptable
                               /\ Lock' = SandboxId(self)
                               /\ LockState' = "ACQUIRED"
                               /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = TRUE]
                               /\ pc' = [pc EXCEPT ![self] = "ScheduleAfterAcquire"]
                               /\ UNCHANGED << Proc, Critical, WorkerLiveness, 
                                               HeartbeatNetworkFailure, 
                                               LastHeartbeat, LastSweep >>

ScheduleAfterAcquire(self) == /\ pc[self] = "ScheduleAfterAcquire"
                              /\ \/ /\ IF ~HeartbeatNetworkFailure[WorkerId(self)]
                                          THEN /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "RUNNING"]
                                               /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = TRUE]
                                               /\ pc' = [pc EXCEPT ![self] = "CommitAfterSchedule"]
                                               /\ UNCHANGED << Acquiring, 
                                                               LastHeartbeat, 
                                                               LastSweep >>
                                          ELSE /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                               /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                               /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                               /\ pc' = [pc EXCEPT ![self] = "AcquireBeforeSchedule"]
                                               /\ UNCHANGED << Proc, Critical >>
                                 \/ /\ UnreliableNetworks
                                    /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                    /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                    /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                    /\ pc' = [pc EXCEPT ![self] = "AcquireBeforeSchedule"]
                                    /\ UNCHANGED <<Proc, Critical>>
                              /\ UNCHANGED << Lock, LockState, WorkerLiveness, 
                                              HeartbeatNetworkFailure >>

CommitAfterSchedule(self) == /\ pc[self] = "CommitAfterSchedule"
                             /\ \/ /\ IF Lock = SandboxId(self)
                                         THEN /\ LockState' = "COMMITTED"
                                              /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                              /\ pc' = [pc EXCEPT ![self] = "Done"]
                                              /\ UNCHANGED << LastHeartbeat, 
                                                              LastSweep >>
                                         ELSE /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                              /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                              /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                              /\ pc' = [pc EXCEPT ![self] = "Done"]
                                              /\ UNCHANGED LockState
                                   /\ UNCHANGED Critical
                                \/ /\ UnreliableNetworks
                                   /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                   /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                   /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                   /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                                   /\ pc' = [pc EXCEPT ![self] = "Done"]
                                   /\ UNCHANGED LockState
                             /\ UNCHANGED << Lock, Proc, WorkerLiveness, 
                                             HeartbeatNetworkFailure >>

ScheduleBeforeAcquire(self) == /\ pc[self] = "ScheduleBeforeAcquire"
                               /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "RUNNING"]
                               /\ pc' = [pc EXCEPT ![self] = "AcquireAfterSchedule"]
                               /\ UNCHANGED << Lock, LockState, Acquiring, 
                                               Critical, WorkerLiveness, 
                                               HeartbeatNetworkFailure, 
                                               LastHeartbeat, LastSweep >>

AcquireAfterSchedule(self) == /\ pc[self] = "AcquireAfterSchedule"
                              /\ Preemptable
                              /\ Lock' = SandboxId(self)
                              /\ LockState' = "ACQUIRED"
                              /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = TRUE]
                              /\ pc' = [pc EXCEPT ![self] = "BecomeCritical"]
                              /\ UNCHANGED << Proc, Critical, WorkerLiveness, 
                                              HeartbeatNetworkFailure, 
                                              LastHeartbeat, LastSweep >>

BecomeCritical(self) == /\ pc[self] = "BecomeCritical"
                        /\ \/ /\ IF /\ Proc[SandboxId(self)] = "RUNNING"
                                    /\ ~HeartbeatNetworkFailure[WorkerId(self)]
                                    THEN /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = TRUE]
                                         /\ pc' = [pc EXCEPT ![self] = "CommitAfterAcquire"]
                                         /\ UNCHANGED << Acquiring, 
                                                         LastHeartbeat, 
                                                         LastSweep >>
                                    ELSE /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                         /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                         /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                         /\ pc' = [pc EXCEPT ![self] = "AcquireAfterSchedule"]
                                         /\ UNCHANGED Critical
                           \/ /\ UnreliableNetworks
                              /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                              /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                              /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                              /\ pc' = [pc EXCEPT ![self] = "AcquireAfterSchedule"]
                              /\ UNCHANGED Critical
                        /\ UNCHANGED << Lock, LockState, Proc, WorkerLiveness, 
                                        HeartbeatNetworkFailure >>

CommitAfterAcquire(self) == /\ pc[self] = "CommitAfterAcquire"
                            /\ \/ /\ IF Lock = SandboxId(self)
                                        THEN /\ LockState' = "COMMITTED"
                                             /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                             /\ pc' = [pc EXCEPT ![self] = "Done"]
                                             /\ UNCHANGED << LastHeartbeat, 
                                                             LastSweep >>
                                        ELSE /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                             /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                             /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                             /\ pc' = [pc EXCEPT ![self] = "Done"]
                                             /\ UNCHANGED LockState
                                  /\ UNCHANGED Critical
                               \/ /\ UnreliableNetworks
                                  /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                                  /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = FALSE]
                                  /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                                  /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                                  /\ pc' = [pc EXCEPT ![self] = "Done"]
                                  /\ UNCHANGED LockState
                            /\ UNCHANGED << Lock, Proc, WorkerLiveness, 
                                            HeartbeatNetworkFailure >>

sandboxcreation(self) == Create(self) \/ AcquireBeforeSchedule(self)
                            \/ ScheduleAfterAcquire(self)
                            \/ CommitAfterSchedule(self)
                            \/ ScheduleBeforeAcquire(self)
                            \/ AcquireAfterSchedule(self)
                            \/ BecomeCritical(self)
                            \/ CommitAfterAcquire(self)

CriticalSection(self) == /\ pc[self] = "CriticalSection"
                         /\ Critical[SandboxId(self)] /\ ~Acquiring[SandboxId(self)]
                         /\ pc' = [pc EXCEPT ![self] = "Release"]
                         /\ UNCHANGED << Lock, LockState, Proc, Acquiring, 
                                         Critical, WorkerLiveness, 
                                         HeartbeatNetworkFailure, 
                                         LastHeartbeat, LastSweep >>

Release(self) == /\ pc[self] = "Release"
                 /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                 /\ IF Lock = SandboxId(self)
                       THEN /\ Lock' = "NONE"
                            /\ LockState' = "FREE"
                       ELSE /\ TRUE
                            /\ UNCHANGED << Lock, LockState >>
                 /\ pc' = [pc EXCEPT ![self] = "Terminate"]
                 /\ UNCHANGED << Proc, Acquiring, WorkerLiveness, 
                                 HeartbeatNetworkFailure, LastHeartbeat, 
                                 LastSweep >>

Terminate(self) == /\ pc[self] = "Terminate"
                   /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "TERMINATED"]
                   /\ pc' = [pc EXCEPT ![self] = "Done"]
                   /\ UNCHANGED << Lock, LockState, Acquiring, Critical, 
                                   WorkerLiveness, HeartbeatNetworkFailure, 
                                   LastHeartbeat, LastSweep >>

sandbox(self) == CriticalSection(self) \/ Release(self) \/ Terminate(self)

Heartbeat(self) == /\ pc[self] = "Heartbeat"
                   /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![WorkerId(self)] = TRUE]
                   /\ \/ /\ HeartbeatNetworkFailure' = [HeartbeatNetworkFailure EXCEPT ![WorkerId(self)] = FALSE]
                         /\ WorkerLiveness' = [WorkerLiveness EXCEPT ![WorkerId(self)] = TRUE]
                         /\ IF Critical[SandboxId(self)] /\ Lock # SandboxId(self)
                               THEN /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                                    /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "TERMINATED"]
                               ELSE /\ TRUE
                                    /\ UNCHANGED << Proc, Critical >>
                      \/ /\ UnreliableNetworks
                         /\ HeartbeatNetworkFailure' = [HeartbeatNetworkFailure EXCEPT ![WorkerId(self)] = TRUE]
                         /\ UNCHANGED <<Proc, Critical, WorkerLiveness>>
                   /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                   /\ pc' = [pc EXCEPT ![self] = "Heartbeat"]
                   /\ UNCHANGED << Lock, LockState, Acquiring >>

workerheartbeat(self) == Heartbeat(self)

Sweep(self) == /\ pc[self] = "Sweep"
               /\ HeartbeatBeforeWorkerSweep(WorkerId(self))
               /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = TRUE]
               /\ IF /\ Critical[SandboxId(self)]
                     /\ HeartbeatNetworkFailure[WorkerId(self)]
                     THEN /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                          /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "TERMINATED"]
                     ELSE /\ TRUE
                          /\ UNCHANGED << Proc, Critical >>
               /\ pc' = [pc EXCEPT ![self] = "Sweep"]
               /\ UNCHANGED << Lock, LockState, Acquiring, WorkerLiveness, 
                               HeartbeatNetworkFailure, LastHeartbeat >>

workersweep(self) == Sweep(self)

WorkerExpire(self) == /\ pc[self] = "WorkerExpire"
                      /\ SweepBeforeWorkerExpiry(WorkerId(self))
                      /\ IF HeartbeatNetworkFailure[WorkerId(self)]
                            THEN /\ WorkerLiveness' = [WorkerLiveness EXCEPT ![WorkerId(self)] = FALSE]
                            ELSE /\ TRUE
                                 /\ UNCHANGED WorkerLiveness
                      /\ LastSweep' = [LastSweep EXCEPT ![WorkerId(self)] = FALSE]
                      /\ pc' = [pc EXCEPT ![self] = "WorkerExpire"]
                      /\ UNCHANGED << Lock, LockState, Proc, Acquiring, 
                                      Critical, HeartbeatNetworkFailure, 
                                      LastHeartbeat >>

workerliveness(self) == WorkerExpire(self)

LockExpire == /\ pc[Process("LockExpiry")] = "LockExpire"
              /\ AcquiringCompleteBeforeLockExpiry
              /\ IF LockState = "ACQUIRED"
                    THEN /\ Lock' = "NONE"
                         /\ LockState' = "FREE"
                    ELSE /\ TRUE
                         /\ UNCHANGED << Lock, LockState >>
              /\ pc' = [pc EXCEPT ![Process("LockExpiry")] = "LockExpire"]
              /\ UNCHANGED << Proc, Acquiring, Critical, WorkerLiveness, 
                              HeartbeatNetworkFailure, LastHeartbeat, 
                              LastSweep >>

lockproc == LockExpire

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == lockproc
           \/ (\E self \in SandboxProcess("SandboxCreation"): sandboxcreation(self))
           \/ (\E self \in SandboxProcess("SandboxRunning"): sandbox(self))
           \/ (\E self \in WorkerProcess("WorkerHeartbeat"): workerheartbeat(self))
           \/ (\E self \in WorkerProcess("WorkerSweep"): workersweep(self))
           \/ (\E self \in WorkerProcess("WorkerLivenessExpiry"): workerliveness(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in SandboxProcess("SandboxCreation") : WF_vars(sandboxcreation(self))
        /\ \A self \in WorkerProcess("WorkerHeartbeat") : WF_vars(workerheartbeat(self))
        /\ \A self \in WorkerProcess("WorkerSweep") : WF_vars(workersweep(self))
        /\ \A self \in WorkerProcess("WorkerLivenessExpiry") : WF_vars(workerliveness(self))
        /\ WF_vars(lockproc)

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 

==========================================================================
