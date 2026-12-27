import Kernels.SparseAttention.PeerSerial
import Kernels.SparseAttention.Transfer
import Kernels.SparseAttention.MeetHistory

/-! # Actions on softmax scratch permissions -/

namespace Lachesis.SparseAttention.Soft.Checks
open Front

variable {k : KLaunch} {t : Thread k} {p z : Permit} {q : Tree}
  {pc arg c o i j x y : Nat} {b : Bar} {r : Rec} {next : Told → Pick → Tree}
  {check : Told → Pick → Prop}

theorem meeting {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool}
    (rest : ∀ u v, Checks t p (next u v)) :
    Checks t p (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine .step (q := p) ?_ rest
  rintro m u v _ rfl good
  rw [(Tree.meetRecord_ok good).2.2.2]
  exact .idle (by simp [Wrote,Tree.met])

theorem transfer {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    (rest : ∀ u v, Checks t p (next u v)) :
    Checks t p (.ask (Tree.transfer t pc arg op accesses check) next) := by
  refine .step (q := p) ?_ rest
  rintro m u v _ rfl _
  exact .idle (by simp [Wrote])

theorem read {ls : List (List Loc)} (rest : ∀ u v, Checks t p (next u v)) :
    Checks t p (.ask (Tree.read ls check) next) := by
  refine .step (q := p) ?_ rest
  rintro m u v _ rfl _
  exact .idle (by simp [Wrote,List.mem_map])

theorem remember {P : (Nat → Nat) → Prop} {f : (Nat → Nat) → Tree}
    (rest : ∀ v, Checks t p (f v)) :
    Checks t p (Tree.remember P f) := by
  refine .step (q := p) ?_ (fun _ _ => rest _)
  rintro m u v _ ⟨rfl,_⟩ _
  exact .idle (by simp [Wrote])

theorem fixed {tick : Option MbOp} {f : Told → Rec}
    (away : ∀ u c o, PeerByte o → ¬Wrote (f u) (sm c o)) (rest : Checks t p q) :
    Checks t p (Tree.record tick f q) := by
  refine .step (q := p) ?_ (fun _ _ => rest)
  rintro m u v _ rfl _
  exact .idle (away u)

theorem wait (rest : Checks t p q) : Checks t p (Tree.wait c o i q) :=
  fixed (by simp [Wrote]) rest

theorem fence {f : Fence} (rest : Checks t p q) : Checks t p (Tree.fence f q) :=
  fixed (by simp [Wrote]) rest

theorem arrive (rest : Checks t p q) : Checks t p (Tree.arrive c o i j x q) :=
  fixed (by simp [Wrote]) rest

theorem barrier (release : ∀ a, z a → p a ∨ a.bar t = b) (rest : Checks t z q) :
    Checks t p (Tree.bar t pc b q) := by
  refine .step (q := z) ?_ (fun _ _ => rest)
  rintro m u v _ rfl good
  rw [(Tree.meetRecord_ok good).2.2.2]
  refine ⟨by simp [Wrote,Tree.met],fun a h => (release _ h).imp_right ?_⟩
  intro eq
  rw [eq]
  exact ⟨u.own 2,u.own 3,rfl,rfl⟩

theorem spend {a : Slot} {w : Nat}
    (fit : ∀ d < w, a.Fits t (sm t.1 (o+d))) (ready : p a) (spent : ¬z a)
    (keep : ∀ k, z k → p k) (rest : Checks t z q) :
    Checks t p (Tree.store w [smBytesAt t.1 o w] [x] q) := by
  refine .step (q := z) ?_ (fun _ _ => rest)
  rintro m u v _ rfl _
  refine ⟨?_,fun k h => .inl (keep k h)⟩
  rintro c l _ ⟨st,ys,v,e,h,hit⟩
  obtain rfl := (Option.some.inj e).symm
  have val := List.mem_singleton.mp h
  cases val
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp hit
  exact ⟨a,eq ▸ fit d (List.mem_range.mp hd),ready,spent⟩

theorem awayStore {w : Nat} {ls : List (List Loc)} {vs : List Nat}
    (away : ∀ c o, PeerByte o → ∀ xs ∈ ls, sm c o ∉ xs) (rest : Checks t p q) :
    Checks t p (Tree.store w ls vs q) := by
  refine fixed ?_ rest
  rintro u c o peer ⟨st,ys,v,e,h,hit⟩
  obtain rfl := (Option.some.inj e).symm
  obtain ⟨⟨fp,z⟩,hz,eq⟩ := List.mem_map.mp h
  cases eq
  exact away c o peer _ (List.of_mem_zip hz).1 hit

end Lachesis.SparseAttention.Soft.Checks
#print axioms Lachesis.SparseAttention.Soft.Checks.barrier
