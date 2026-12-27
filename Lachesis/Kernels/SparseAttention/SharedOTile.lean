import Kernels.SparseAttention.SharedOExchange

/-! # No other turns in the softmax tile -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y z j i w a r m p I pc : Nat} {q : Tree} {s : Frame} {b : Bool}
    {next : Told → Pick → Tree} {f : Nat → Nat}

theorem store {ls : List (List Loc)} {vs : List Nat}
    (small : ∀ l ∈ ls, l.length = 4)
    (away : ∀ c o, Soft.PeerByte o → ∀ l ∈ ls, sm c o ∉ l)
    (more : Checks H t (base x y) q) :
    Checks H t (base x y) (Tree.store 4 ls vs q) := by
  refine record (by simp) ?_ ?_ (fun _ => trivial) more
  · intro _
    refine ⟨?_,?_,by simp [Quiet,Named.Mark],by simp [Bell]⟩
    · rintro ⟨fp,v,h,len,_⟩
      have hm := (show Ev.acc ⟨fp,.write .weak v⟩ ∈
          ((ls.zip vs).map fun (l,u) => (Ev.acc ⟨l,.write .weak (u%2^(8*4))⟩ : Ev Loc)) by
        rw [Option.some.inj h]; simp)
      obtain ⟨⟨_,_⟩,hz,eq⟩ := List.mem_map.mp hm
      cases eq
      have := small _ (List.of_mem_zip hz).1
      omega
    · cases ls <;> cases vs <;> simp [Bulk]
  · rintro _ a' ⟨ys,h,mem⟩ _ c o peer hit
    cases h
    obtain ⟨⟨_,_⟩,hz,eq⟩ := List.mem_map.mp mem
    cases eq
    exact (away c o peer _ (List.of_mem_zip hz).1 hit).elim

private theorem publish (hw : wp t < 4) (more : Checks H t (base x y) q) :
    Checks H t (base x y) (Tree.publishP t f q) := by
  refine fence (batchLoop ?_ more)
  intro j hj _ tail
  refine store (by simp [smBytesAt]) ?_ tail
  intro c o peer xs hx hit
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
  have hu := List.mem_range.mp hu
  have hv := List.mem_range.mp hv
  have pos := (Loc.byte.inj eq).2.2
  unfold Soft.PeerByte at peer
  unfold Soft.prob Layout.p at pos
  omega

private theorem rescale (more : Checks H t s q) : Checks H t s (Tree.rescale t a q) := by
  refine fence (batchLoop ?_ (fence more))
  intro u _ _ rest
  exact load fun _ _ => complete (remember fun _ => write (complete rest))

private theorem handoff (hw : wp t < 4) (more : Checks H t (base x y) q) :
    Checks H t (base x y) (Tree.handoff t i j a b f q) := by
  have out := fence (f := .proxy (.sp .shared))
    (arrive (c := t.1.val) (o := 229552) (i := i) (j := t.2.val) (x := 0) rfl rfl (.inl rfl) more)
  have cont : Checks H t (base x y) (Tree.continuePV t j a b
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale out
    · exact out
  unfold Tree.handoff Tree.previousPV
  split
  · exact publish hw cont
  · exact wait rfl (publish hw cont)

private theorem center {g : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ a b c d, Checks H t (base (2*i+2) (i+5*p+1)) (g a b c d)) :
    Checks H t (base (2*i+2) (i+5*p)) (Tree.softCenter t x y z g) := by
  refine full (scalarRead (.inl rfl) (by simp; omega) (fun _ _ =>
    remember fun _ => vote fun _ => ?_))
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

theorem tile {g : Nat → Nat → Nat → Tree} (hw : wp t < 4)
    (more : ∀ a b c, Checks H t (base (2*i+2) (i+5*p+1)) (g a b c)) :
    Checks H t (base (2*i) (i+5*p)) (Tree.softTile t r i j x y z g) :=
  exchange hw fun _ => param (remember fun _ =>
    scratch (a := .scalar 229664) (fun _ h => .scalar (.inl rfl) h) (by omega)
      (by change ((2*i+2)/2+4)%5=(i+5*p)%5; omega)
      (center fun _ _ _ _ => remember fun _ => handoff hw (more _ _ _)))

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.tile
