import Kernels.MoeDispatch.Combine.Schedule

/-! # Shared cells in the prefix

Before the row barrier only the first warp can touch shared memory.
Neither of its two publications reads a value. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow
open AllReduce (sharedBytes sharedVec)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}
    {r : Record} {i : Nat}

def Share (l : List Location) : Prop :=
  ∃ κ name c b, (some κ,Loc.byte name (some (c,none)) b) ∈ l

def Touch (r : Record) : Prop :=
  ∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ Share a.fp

def countStep (t : S.Thread) :=
  countStart (barStep (S:=S) t+5+1) t.2.2.val + 3

def sourceStep (t : S.Thread) :=
  publishStart (barStep (S:=S) t+5+1) t.2.2.val + 19

inductive Sharing (t : S.Thread) (C : Calls) (a : Routes) (v : Told) : Nat → Record → Prop where
  | count (first : t.2.2.val = 0) :
      Sharing t C a v (countStep (S:=S) t) (countWrite t.1.val t.2.1.val v)
  | pointer (live : a.active t.2.2.val) :
      Sharing t C a v (sourceStep (S:=S) t) (sourceWrite t.1.val t.2.1.val
        (place v t.2.2.val) (a.ptr C (t.1.val/48) (t.1.val%8) t.2.2.val))

theorem Touch.silent (hit : Touch ⟨[],[]⟩) : False := by simp [Touch] at hit

theorem Touch.param {p : Var} {o n : Nat} {v : Val} {κ : Fin S.launches.length}
    (hit : Touch (argumentRead (S:=S) κ p o n v)) : False := by
  simp [Touch,argumentRead,Share,paramBytes] at hit

theorem Touch.heap {κ q o n : Nat} {op}
    (hit : Touch ⟨[[.acc ⟨heapBytes κ q o n,op⟩]],[]⟩) : False := by
  simp [Touch,Share,heapBytes] at hit

theorem Touch.bar {m pc : Nat} {v : Told}
    (hit : Touch (barrier (S:=S) t m pc v)) : False := by
  simp [Touch,Share,barrier,rendezvous,barEvs,History.meet,History.bar] at hit

theorem Touch.vote {m pc x : Nat} {v : Told}
    (hit : Touch (ballot (S:=S) t m pc x v)) : False := by
  simp [Touch,Share,ballot,rendezvous,History.meet] at hit

theorem Touch.one {l : List Location} {v : Val} (hl : Share l) :
    Touch (oneRead l v) := ⟨_,List.mem_singleton_self _,_,List.mem_singleton_self _,hl⟩

set_option maxRecDepth 6000 in
private theorem apart_front {f s : Told} {c : Pick}
    (hit : Touch r)
    (mem : (i,r) ∈ admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
      announce (S:=S) t.1 C (t.1.val%8) t.2.1.val t.2.2.val (entry t.1.val+14) f c s) :
    False := by
  rcases List.mem_append.mp mem with start|send
  · rcases List.mem_append.mp start with adm|grid'
    · unfold admission at adm
      split at adm
      · contradiction
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp adm)
      simp [Touch] at hit
    simp only [grid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at grid'
    rcases grid' with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals first | exact hit.param | simp [Touch] at hit
  unfold announce at send
  split at send
  case isFalse => contradiction
  simp only [List.mem_append] at send
  rcases send with ((phase|signal')|spin')|acquire
  · simp only [phaseRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at phase
    rcases phase with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hit.param
    exact hit.heap
  · split at signal'
    case isFalse => contradiction
    simp only [signal,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at signal'
    rcases signal' with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact hit.param
    · simp [Touch] at hit
    exact hit.heap
  · split at spin'
    case isFalse => contradiction
    simp only [poll,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at spin'
    rcases spin' with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hit.param
    simp [Touch,Share,spin,heapBytes] at hit
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp acquire)
  simp [Touch] at hit

private theorem within_warp {v w : Told} (hit : Touch r)
    (mem : (i,r) ∈ compaction (S:=S) t C (t.1.val/48) (t.1.val%8) t.2.2.val
      (barStep (S:=S) t+5) a v w) :
    Sharing (S:=S) t C a v i r := by
  rcases List.mem_append.mp mem with warp|bar
  case inr =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp bar)
    exact hit.bar.elim
  split at warp
  case isFalse => contradiction
  simp only [firstWarp,List.mem_append] at warp
  rcases warp with ((idx|vote')|count)|rank'
  · unfold fetchIndex at idx
    split at idx
    case isFalse => contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at idx
    rcases idx with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hit.param.elim
    exact hit.heap.elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp vote')
    exact hit.vote.elim
  · unfold publishCount at count
    split at count
    case isFalse => contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp count)
    exact .count (by assumption)
  split at rank'
  case isFalse => contradiction
  simp only [sourceEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rank'
  rcases rank' with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨rfl,rfl⟩
  · exact hit.param.elim
  · exact hit.heap.elim
  · exact hit.param.elim
  · exact .pointer (by assumption)

theorem Plan.touch (p : Plan P a) (live : i < endStep (S:=S) t C a)
    (hit : Touch (P.recd i)) :
    active (S:=S) t C ∧ (Sharing (S:=S) t C a p.data.vote i (P.recd i) ∨ rowsStep (S:=S) t a < i) := by
  by_cases before : i < barStep (S:=S) t
  · rcases (p.front.path.at_step (Nat.zero_le _) before).2 with eq|mem
    · rw [eq] at hit; exact hit.silent.elim
    exact (apart_front hit mem).elim
  have lo := Nat.le_of_not_lt before
  by_cases hn : active (S:=S) t C
  · refine ⟨hn,?_⟩
    rcases Nat.lt_or_ge (rowsStep (S:=S) t a) i with lt|le
    · exact .inr lt
    rcases ((p.middle hn).path.at_step lo (Nat.lt_succ_of_le le)).2 with eq|mem
    · rw [eq] at hit; exact hit.silent.elim
    rcases List.mem_append.mp mem with early|warp
    · rcases List.mem_cons.mp early with bar|field
      · rw [(Prod.mk.inj bar).2] at hit; exact hit.bar.elim
      rw [(Prod.mk.inj (List.mem_singleton.mp field)).2] at hit
      exact hit.param.elim
    exact .inl (within_warp hit warp)
  rcases (p.back.path.at_step lo live).2 with eq|mem
  · rw [eq] at hit; exact hit.silent.elim
  rw [records,ite_eq_right hn] at mem
  rcases List.mem_cons.mp mem with bar|ex
  · rw [(Prod.mk.inj bar).2] at hit; exact hit.bar.elim
  rw [(Prod.mk.inj (List.mem_singleton.mp ex)).2] at hit
  simp [Touch] at hit

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.touch
