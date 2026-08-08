------------------------------ MODULE Lease ------------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANT Sandboxes, UnreliableNetworks, UnreliableTiming

ProcStates == { "INIT", "RUNNING", "TERMINATED" }


(* --algorithm SandboxNames {

variables
    Lock = "NONE",
    Refreshed = FALSE,
    Acquiring = [s \in Sandboxes |-> FALSE],
    Proc = [s \in Sandboxes |-> "INIT"],
    Critical = [s \in Sandboxes |-> FALSE],
    HeartbeatNetworkFailure = [s \in Sandboxes |-> FALSE],
    LastHeartbeat = [s \in Sandboxes |-> FALSE],
    LastSweep = [s \in Sandboxes |-> FALSE];

define {
    CriticalSandboxes == {s \in Sandboxes: Critical[s]}

    \* Naming helpers. We represent a process as a pair (tag, id)
    \* to avoid naming collisions (each process needs a unique name)

    Process(tag) == <<tag>>
    SandboxProcess(tag) == {tag} \X Sandboxes
    SandboxId(name) == name[2]

    \* Type checking

    TypeOk ==
        /\ Lock \in Sandboxes \cup {"NONE"}
        /\ Refreshed \in BOOLEAN
        /\ Acquiring \in [Sandboxes -> BOOLEAN]
        /\ Proc \in [Sandboxes -> ProcStates]
        /\ Critical \in [Sandboxes -> BOOLEAN]
        /\ HeartbeatNetworkFailure \in [Sandboxes -> BOOLEAN]
        /\ LastHeartbeat \in [Sandboxes -> BOOLEAN]
        /\ LastSweep \in [Sandboxes -> BOOLEAN]

    \* Properties

    MutualExclusion ==
        \A s \in Sandboxes: Critical[s] => Lock = s
    
    EventualMutualExclusion ==
        \A s \in Sandboxes: (Critical[s] /\ Lock # s) ~> [](~Critical[s])

    Liveness ==
        \A s \in Sandboxes: (~Critical[s] /\ Lock = s) ~> Critical[s] \/ Lock # s

    \* Timing relations

    AcquiringCompleteBeforeLockExpiry ==
        \/ \A s \in Sandboxes: ~Acquiring[s]
        \/ UnreliableTiming

    HeartbeatBeforeSweep ==
        \/ \A s \in Sandboxes: Critical[s] => LastHeartbeat[s]
        \/ UnreliableTiming

    SweepBeforeExpiry ==
        \/ \A s \in Sandboxes: Critical[s] => LastSweep[s]
        \/ UnreliableTiming
}

macro acquire(id) {
    Lock := id;
    Acquiring[id] := TRUE;
}

macro schedule(id) {
    Acquiring[id] := FALSE;
}

macro release() {
    Lock := "NONE";
}

(* Create sandbox and acquire lease *)
fair process (sandboxcreation \in SandboxProcess("SandboxCreation")) {
    Create:
        either {
            AcquireBeforeSchedule:
                await Lock = "NONE";
                acquire(SandboxId(self));
            ScheduleAfterAcquire:
                schedule(SandboxId(self));
                either {
                    Proc[SandboxId(self)] := "RUNNING";
                    Critical[SandboxId(self)] := TRUE;
                } or {
                    await UnreliableNetworks;
                    goto AcquireBeforeSchedule;
                };
        } or {
            ScheduleBeforeAcquire:
                Proc[SandboxId(self)] := "RUNNING";
            AcquireAfterSchedule:
                await Lock = "NONE";
                acquire(SandboxId(self));
            BecomeCritical:
                schedule(SandboxId(self));
                either {
                    Critical[SandboxId(self)] := TRUE;
                } or {
                    await UnreliableNetworks;
                    goto AcquireAfterSchedule;
                };
        };
}

(* Allow termination at any time *)
process (sandbox \in SandboxProcess("SandboxRunning")) {
    CriticalSection:
        await Critical[SandboxId(self)];
    Release:
        Critical[SandboxId(self)] := FALSE;
        either {
            if (Lock = SandboxId(self)) {
                release();
            };
        } or {
            await UnreliableNetworks;
        };
    Terminate:
        Proc[SandboxId(self)] := "TERMINATED";
}

(* Refresh the lease *)
fair process (workerheartbeat \in SandboxProcess("WorkerHeartbeat")) {
    Heartbeat:
        while (TRUE) {
            await Critical[SandboxId(self)];
            LastHeartbeat[SandboxId(self)] := TRUE;
            either {
                HeartbeatNetworkFailure[SandboxId(self)] := FALSE;
                if (Lock = SandboxId(self)) {
                    Refreshed := TRUE;
                } else {
                    Critical[SandboxId(self)] := FALSE;
                    Proc[SandboxId(self)] := "TERMINATED";
                }
            } or {
                await UnreliableNetworks;
                HeartbeatNetworkFailure[SandboxId(self)] := TRUE;
            };
        };
}

(* Killswitch on heartbeat failures *)
fair process (workersweep = Process("WorkerSweep")) {
    Sweep:
        while (TRUE) {
            await HeartbeatBeforeSweep;
            with (SandboxesToTerminate = {s \in CriticalSandboxes : HeartbeatNetworkFailure[s]}) {
                Critical := [s \in SandboxesToTerminate |-> FALSE] @@ Critical;
                Proc := [s \in SandboxesToTerminate |-> "TERMINATED"] @@ Proc;
                LastSweep := [s \in CriticalSandboxes |-> TRUE] @@ LastSweep;
            };
        };
}

(* Expire the lease if no heartbeat *)
fair process (lockproc = Process("LockExpiry")) {
    Expire:
        while (TRUE) {
            await AcquiringCompleteBeforeLockExpiry;
            await SweepBeforeExpiry;
            if (Refreshed) {
                Refreshed := FALSE;
            } else {
                release();
            };
            LastHeartbeat := [s \in Sandboxes |-> FALSE];
            LastSweep := [s \in Sandboxes |-> FALSE];
        };
}

} *)
\* BEGIN TRANSLATION (chksum(pcal) = "953398d1" /\ chksum(tla) = "b2343c0d")
VARIABLES pc, Lock, Refreshed, Acquiring, Proc, Critical, 
          HeartbeatNetworkFailure, LastHeartbeat, LastSweep

(* define statement *)
CriticalSandboxes == {s \in Sandboxes: Critical[s]}




Process(tag) == <<tag>>
SandboxProcess(tag) == {tag} \X Sandboxes
SandboxId(name) == name[2]



TypeOk ==
    /\ Lock \in Sandboxes \cup {"NONE"}
    /\ Refreshed \in BOOLEAN
    /\ Acquiring \in [Sandboxes -> BOOLEAN]
    /\ Proc \in [Sandboxes -> ProcStates]
    /\ Critical \in [Sandboxes -> BOOLEAN]
    /\ HeartbeatNetworkFailure \in [Sandboxes -> BOOLEAN]
    /\ LastHeartbeat \in [Sandboxes -> BOOLEAN]
    /\ LastSweep \in [Sandboxes -> BOOLEAN]



MutualExclusion ==
    \A s \in Sandboxes: Critical[s] => Lock = s

EventualMutualExclusion ==
    \A s \in Sandboxes: (Critical[s] /\ Lock # s) ~> [](~Critical[s])

Liveness ==
    \A s \in Sandboxes: (~Critical[s] /\ Lock = s) ~> Critical[s] \/ Lock # s



AcquiringCompleteBeforeLockExpiry ==
    \/ \A s \in Sandboxes: ~Acquiring[s]
    \/ UnreliableTiming

HeartbeatBeforeSweep ==
    \/ \A s \in Sandboxes: Critical[s] => LastHeartbeat[s]
    \/ UnreliableTiming

SweepBeforeExpiry ==
    \/ \A s \in Sandboxes: Critical[s] => LastSweep[s]
    \/ UnreliableTiming


vars == << pc, Lock, Refreshed, Acquiring, Proc, Critical, 
           HeartbeatNetworkFailure, LastHeartbeat, LastSweep >>

ProcSet == (SandboxProcess("SandboxCreation")) \cup (SandboxProcess("SandboxRunning")) \cup (SandboxProcess("WorkerHeartbeat")) \cup {Process("WorkerSweep")} \cup {Process("LockExpiry")}

Init == (* Global variables *)
        /\ Lock = "NONE"
        /\ Refreshed = FALSE
        /\ Acquiring = [s \in Sandboxes |-> FALSE]
        /\ Proc = [s \in Sandboxes |-> "INIT"]
        /\ Critical = [s \in Sandboxes |-> FALSE]
        /\ HeartbeatNetworkFailure = [s \in Sandboxes |-> FALSE]
        /\ LastHeartbeat = [s \in Sandboxes |-> FALSE]
        /\ LastSweep = [s \in Sandboxes |-> FALSE]
        /\ pc = [self \in ProcSet |-> CASE self \in SandboxProcess("SandboxCreation") -> "Create"
                                        [] self \in SandboxProcess("SandboxRunning") -> "CriticalSection"
                                        [] self \in SandboxProcess("WorkerHeartbeat") -> "Heartbeat"
                                        [] self = Process("WorkerSweep") -> "Sweep"
                                        [] self = Process("LockExpiry") -> "Expire"]

Create(self) == /\ pc[self] = "Create"
                /\ \/ /\ pc' = [pc EXCEPT ![self] = "AcquireBeforeSchedule"]
                   \/ /\ pc' = [pc EXCEPT ![self] = "ScheduleBeforeAcquire"]
                /\ UNCHANGED << Lock, Refreshed, Acquiring, Proc, Critical, 
                                HeartbeatNetworkFailure, LastHeartbeat, 
                                LastSweep >>

AcquireBeforeSchedule(self) == /\ pc[self] = "AcquireBeforeSchedule"
                               /\ Lock = "NONE"
                               /\ Lock' = SandboxId(self)
                               /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = TRUE]
                               /\ pc' = [pc EXCEPT ![self] = "ScheduleAfterAcquire"]
                               /\ UNCHANGED << Refreshed, Proc, Critical, 
                                               HeartbeatNetworkFailure, 
                                               LastHeartbeat, LastSweep >>

ScheduleAfterAcquire(self) == /\ pc[self] = "ScheduleAfterAcquire"
                              /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                              /\ \/ /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "RUNNING"]
                                    /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = TRUE]
                                    /\ pc' = [pc EXCEPT ![self] = "Done"]
                                 \/ /\ UnreliableNetworks
                                    /\ pc' = [pc EXCEPT ![self] = "AcquireBeforeSchedule"]
                                    /\ UNCHANGED <<Proc, Critical>>
                              /\ UNCHANGED << Lock, Refreshed, 
                                              HeartbeatNetworkFailure, 
                                              LastHeartbeat, LastSweep >>

ScheduleBeforeAcquire(self) == /\ pc[self] = "ScheduleBeforeAcquire"
                               /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "RUNNING"]
                               /\ pc' = [pc EXCEPT ![self] = "AcquireAfterSchedule"]
                               /\ UNCHANGED << Lock, Refreshed, Acquiring, 
                                               Critical, 
                                               HeartbeatNetworkFailure, 
                                               LastHeartbeat, LastSweep >>

AcquireAfterSchedule(self) == /\ pc[self] = "AcquireAfterSchedule"
                              /\ Lock = "NONE"
                              /\ Lock' = SandboxId(self)
                              /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = TRUE]
                              /\ pc' = [pc EXCEPT ![self] = "BecomeCritical"]
                              /\ UNCHANGED << Refreshed, Proc, Critical, 
                                              HeartbeatNetworkFailure, 
                                              LastHeartbeat, LastSweep >>

BecomeCritical(self) == /\ pc[self] = "BecomeCritical"
                        /\ Acquiring' = [Acquiring EXCEPT ![(SandboxId(self))] = FALSE]
                        /\ \/ /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = TRUE]
                              /\ pc' = [pc EXCEPT ![self] = "Done"]
                           \/ /\ UnreliableNetworks
                              /\ pc' = [pc EXCEPT ![self] = "AcquireAfterSchedule"]
                              /\ UNCHANGED Critical
                        /\ UNCHANGED << Lock, Refreshed, Proc, 
                                        HeartbeatNetworkFailure, LastHeartbeat, 
                                        LastSweep >>

sandboxcreation(self) == Create(self) \/ AcquireBeforeSchedule(self)
                            \/ ScheduleAfterAcquire(self)
                            \/ ScheduleBeforeAcquire(self)
                            \/ AcquireAfterSchedule(self)
                            \/ BecomeCritical(self)

CriticalSection(self) == /\ pc[self] = "CriticalSection"
                         /\ Critical[SandboxId(self)]
                         /\ pc' = [pc EXCEPT ![self] = "Release"]
                         /\ UNCHANGED << Lock, Refreshed, Acquiring, Proc, 
                                         Critical, HeartbeatNetworkFailure, 
                                         LastHeartbeat, LastSweep >>

Release(self) == /\ pc[self] = "Release"
                 /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                 /\ \/ /\ IF Lock = SandboxId(self)
                             THEN /\ Lock' = "NONE"
                             ELSE /\ TRUE
                                  /\ Lock' = Lock
                    \/ /\ UnreliableNetworks
                       /\ Lock' = Lock
                 /\ pc' = [pc EXCEPT ![self] = "Terminate"]
                 /\ UNCHANGED << Refreshed, Acquiring, Proc, 
                                 HeartbeatNetworkFailure, LastHeartbeat, 
                                 LastSweep >>

Terminate(self) == /\ pc[self] = "Terminate"
                   /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "TERMINATED"]
                   /\ pc' = [pc EXCEPT ![self] = "Done"]
                   /\ UNCHANGED << Lock, Refreshed, Acquiring, Critical, 
                                   HeartbeatNetworkFailure, LastHeartbeat, 
                                   LastSweep >>

sandbox(self) == CriticalSection(self) \/ Release(self) \/ Terminate(self)

Heartbeat(self) == /\ pc[self] = "Heartbeat"
                   /\ Critical[SandboxId(self)]
                   /\ LastHeartbeat' = [LastHeartbeat EXCEPT ![SandboxId(self)] = TRUE]
                   /\ \/ /\ HeartbeatNetworkFailure' = [HeartbeatNetworkFailure EXCEPT ![SandboxId(self)] = FALSE]
                         /\ IF Lock = SandboxId(self)
                               THEN /\ Refreshed' = TRUE
                                    /\ UNCHANGED << Proc, Critical >>
                               ELSE /\ Critical' = [Critical EXCEPT ![SandboxId(self)] = FALSE]
                                    /\ Proc' = [Proc EXCEPT ![SandboxId(self)] = "TERMINATED"]
                                    /\ UNCHANGED Refreshed
                      \/ /\ UnreliableNetworks
                         /\ HeartbeatNetworkFailure' = [HeartbeatNetworkFailure EXCEPT ![SandboxId(self)] = TRUE]
                         /\ UNCHANGED <<Refreshed, Proc, Critical>>
                   /\ pc' = [pc EXCEPT ![self] = "Heartbeat"]
                   /\ UNCHANGED << Lock, Acquiring, LastSweep >>

workerheartbeat(self) == Heartbeat(self)

Sweep == /\ pc[Process("WorkerSweep")] = "Sweep"
         /\ HeartbeatBeforeSweep
         /\ LET SandboxesToTerminate == {s \in CriticalSandboxes : HeartbeatNetworkFailure[s]} IN
              /\ Critical' = [s \in SandboxesToTerminate |-> FALSE] @@ Critical
              /\ Proc' = [s \in SandboxesToTerminate |-> "TERMINATED"] @@ Proc
              /\ LastSweep' = [s \in CriticalSandboxes |-> TRUE] @@ LastSweep
         /\ pc' = [pc EXCEPT ![Process("WorkerSweep")] = "Sweep"]
         /\ UNCHANGED << Lock, Refreshed, Acquiring, HeartbeatNetworkFailure, 
                         LastHeartbeat >>

workersweep == Sweep

Expire == /\ pc[Process("LockExpiry")] = "Expire"
          /\ AcquiringCompleteBeforeLockExpiry
          /\ SweepBeforeExpiry
          /\ IF Refreshed
                THEN /\ Refreshed' = FALSE
                     /\ Lock' = Lock
                ELSE /\ Lock' = "NONE"
                     /\ UNCHANGED Refreshed
          /\ LastHeartbeat' = [s \in Sandboxes |-> FALSE]
          /\ LastSweep' = [s \in Sandboxes |-> FALSE]
          /\ pc' = [pc EXCEPT ![Process("LockExpiry")] = "Expire"]
          /\ UNCHANGED << Acquiring, Proc, Critical, HeartbeatNetworkFailure >>

lockproc == Expire

Next == workersweep \/ lockproc
           \/ (\E self \in SandboxProcess("SandboxCreation"): sandboxcreation(self))
           \/ (\E self \in SandboxProcess("SandboxRunning"): sandbox(self))
           \/ (\E self \in SandboxProcess("WorkerHeartbeat"): workerheartbeat(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in SandboxProcess("SandboxCreation") : WF_vars(sandboxcreation(self))
        /\ \A self \in SandboxProcess("WorkerHeartbeat") : WF_vars(workerheartbeat(self))
        /\ WF_vars(workersweep)
        /\ WF_vars(lockproc)

\* END TRANSLATION 

==========================================================================
