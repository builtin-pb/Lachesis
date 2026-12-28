import Kernels.MoeDispatch.Send.Cells

/-! # One warp chooses the routes of a row

The first eight lanes read the IDs and publish the rank, ticket and
four destinations. All thirty-two participate in deduplication. Every
other warp goes directly to the width check. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

structure Lane where
  id : VectorRead
  votes : Ballots
  counter : VectorRead

def idle : Lane := ⟨⟨.all,.all⟩,⟨.all,.all,.all,.all⟩,⟨.all,.all⟩⟩

namespace Lane

variable {S : Launches} (a : Lane)

def expert (u : Nat) := idWord u a.id
def peers (u : Nat) := a.votes.same (rank (a.expert u))
def peer (u : Nat) := destination (a.expert u) u (a.peers u)
def ticket (u : Nat) := slot (a.expert u) u (a.peers u) a.counter
def voteAt (i u : Nat) := labelEnd (idEnd (i+2) u) (a.expert u)
def allocAt (i u : Nat) := a.voteAt i u + 38 + 2
def mapAt (i u : Nat) := allocEnd (a.allocAt i u) (a.expert u) u (a.peers u)
def cellsAt (i u : Nat) := a.mapAt i u + 16 + 21

def routeEnd (i u m : Nat) :=
  if u < 32 then
    if u < 8 then cellsEnd (a.cellsAt i u) m (a.ticket u) else a.allocAt i u
  else i+2

noncomputable def publishAt (t : S.Thread) (C : Calls) (i j r z u : Nat) : Actions :=
  allocation (S := S) t.1 (a.allocAt i u) (a.expert u) r u (C.buffer r r) (a.peers u) a.counter ++
  maps (S := S) t (a.mapAt i u) C.capacity (C.buffer r r) r z u (a.peer u) (a.ticket u) ++
  cells (S := S) t C (a.cellsAt i u) j r (a.peer u) (a.ticket u) u

noncomputable def records (t : S.Thread) (C : Calls) (i j r z u : Nat) : Actions :=
  if u < 32 then
    idRead t.1.val (i+2) z u a.id ++
    ballots (S := S) t (a.voteAt i u) (a.expert u) a.votes ++
    (if u < 8 then a.publishAt (S := S) t C i j r z u else [])
  else []

end Lane

def firstMeet (u : Nat) := if u < 32 then 4 else 0

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n z u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

theorem route (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n)
    (ha : Open (S := S) t.1 allow)
    (arg : Table C j r (S.launches[t.1].ℓ.arg 1)) (hz : z < n) (hu : u < 256)
    (w : T.Walk i i 20 0 (row (C.tensor j r 2) (C.slots j) n r u z) []) :
    ∃ a : Lane, T.Walk i (a.routeEnd i u (C.slots j)) 301 (firstMeet u)
      (block n r u z) (a.records (S := S) t C i j r z u) := by
  have h := H.kernel_text t hk
  have step := H.contract.valid.step j (hj ▸ H.contract.bound t.1)
  have size := step.2.1
  have rows := step.2.2.1 r (by omega)
  have w := w.alu (ns := [u,31]) (w := ind (31 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by omega : u < 2^32)]; rfl)
  have w := w.branch (w := ind (31 < u)) h rfl rfl rfl
  by_cases warp : u < 32
  case neg =>
    rw [ite_eq_right (ind_ne.mpr (by omega : 31 < u))] at w
    refine ⟨idle,?_⟩
    simp only [Lane.records,Lane.routeEnd,firstMeet,warp,↓reduceIte]
    exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero (by omega : ¬31 < u))] at w
  obtain ⟨a,p⟩ := identify (m := C.slots j) H hk hj hr hn hz warp
    (w.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
  have q := label h p.resume
  obtain ⟨v,pv⟩ := select h ha.meet q.resume
  have front := ((w.join p).join q)
  rw [List.append_nil] at front
  have pv := pv.alu (ns := [u,7]) (w := ind (7 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by omega : u < 2^32)]; rfl)
  have pv := pv.branch (w := ind (7 < u)) h rfl rfl rfl
  by_cases leader : u < 8
  case neg =>
    rw [ite_eq_right (ind_ne.mpr (by omega : 7 < u))] at pv
    refine ⟨⟨a,v,idle.counter⟩,?_⟩
    simp only [Lane.records,Lane.routeEnd,firstMeet,warp,leader,↓reduceIte,List.append_nil]
    exact (front.join pv).keep (block n r u z)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero (by omega : ¬7 < u))] at pv
  obtain ⟨b,k⟩ := allocate H hk hr ha arg leader
    (pv.resume.keep (bitRegs (idWord u a) (C.slots j) n r u z (v.same (rank (idWord u a))) 8)
      (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
  have pair := reserved_ok (idWord u a) u (v.same (rank (idWord u a))) b
  have wm := write_maps H hk hr ha arg (z := z) (by omega) leader k.resume
  have init := setup h pair (size.trans H.contract.valid.room) (by omega) leader wm.resume
  have ep := publish H hk hj hr ha arg leader pair init.resume
  refine ⟨⟨a,v,b⟩,?_⟩
  simp only [Lane.records,Lane.routeEnd,firstMeet,warp,leader,↓reduceIte]
  have back := (k.join wm).join init
  rw [List.append_nil] at back
  exact (front.join pv).join (back.join ep)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.route
