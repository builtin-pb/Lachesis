import Kernels.FA4SplitContext.Stream
import Kernels.FA4SplitContext.TileCounter

/-! # Prepare's store and forward's counter are the same four bytes -/

namespace Lachesis.FA4SplitContext.History
open Front Flow Exec

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

include H in
theorem heap_names {i : Nat} (hi : i < S.launches.length)
    {ls : List Loc} (heap : ∀ l ∈ ls, ∃ m o, l = .heap m o) :
    (ls.map (some i, ·)).map (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte =
      ls.map (none, ·) := by
  have mem : S.launches[i].memory = id := by
    have inS : S.launches[i] ∈ [p,f,a] := by rw [← H.launches]; exact List.getElem_mem hi
    exact (H.contract.device _ inS).2.2.2.2.1
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  obtain ⟨m,o,rfl⟩ := heap l hl
  simp [Function.comp_apply, Ids.byte, ids, Launches.host, List.getElem?_eq_getElem hi, mem]

variable {A : Finset H.E} {z : H.E} {u : S.Thread}

set_option maxHeartbeats 900000 in
/-- Count only the F642 increments, ordering the P69 store before each
of them by the inserted start wait. No stream order between the F CTAs. -/
theorem counter {ls : List Loc} (len : ls.length = 4)
    (heap : ∀ l ∈ ls, ∃ m o, l = .heap m o)
    {q k} (prep : H.X.ev z = .own u q k (.acc ⟨ls.map (some 0,·), .write .weak 0⟩))
    (hu : u.1.val = 0)
    (only : ∀ w l, H.X.Writes w → l ∈ ls.map (none,·) → H.X.In w l →
      H.X.IsInit w ∨ w = z ∨ w ∈ A)
    (events : ∀ e ∈ A, ∃ t : S.Thread, ∃ r j v, H.X.ev e = .own t r j (.acc ⟨ls.map (some 1,·),
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩) ∧
      t.1.val = 1 ∧ t.2.1.val < c.tickets c.batch)
    (stop : ∀ e ∈ A,
      (∀ u ∈ A, H.X.co u e → ∃ j < c.tickets c.batch, H.X.rv u = .num j) →
      ∀ j < c.tickets c.batch, H.X.rv e = .num j →
      c.tickets c.batch ≤ AluOp.apply (.add 32) [j,c.grid] →
      j + c.grid + 1 ≤ 296 → ∀ y ∈ A, H.X.co e y → (H.X.ctaOf e).2 ≠ (H.X.ctaOf y).2) :
    A.card ≤ c.tickets c.batch ∧ Set.InjOn (fun e => (H.X.ctaOf e).2) (↑A) ∧
    ∀ e ∈ A, H.X.rv e = .num (H.X.rank A e) ∧ H.X.rank A e < c.tickets c.batch := by
  have n : S.launches.length = 3 := by rw [H.launches]; rfl
  have dev (e : H.E) (he : e ∈ A) : H.X.launchAt e = 1 := by
    obtain ⟨t,r,j,v,ev,idx,_⟩ := events _ he
    rw [← idx, ← H.launch t]
    unfold Exec.launchAt Exec.cluOf Exec.launchOf Exec.ctaOf
    rw [ev, show H.X.thOf e = some t by simp [Exec.thOf,ev]]
  have reset : H.X.fp z = ls.map (none,·) := by
    rw [fp_own prep]
    exact H.heap_names (i := 0) (by omega) heap
  refine H.contract.counter (G := H.X) H.ok (fp := ls.map (none,·)) (z := z)
    (by simpa using len) ?_ (H.heap_names (i := 1) (by omega) heap)
    ⟨by simp [Writes,acc?,prep,Op.writes],not_init_own prep,
      reset,
      by simp [wv,acc?,prep]⟩ ?_ only ?_ ?_ _ ?_ stop
  · intro l hl
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
    rw [sp]
    rfl
  · intro e he
    obtain ⟨t,r,j,v,ev,idx,_⟩ := events _ he
    have lt : u.1.val < t.1.val := by omega
    have prev : H.X.thOf z = some u := by simp [thOf,prep]
    have diff : z ≠ e := by
      intro eq
      rw [eq, thOf, ev] at prev
      have rel : t = u := (Option.some.inj prev)
      exact lt.ne (congrArg (fun v : S.Thread => v.1.val) rel.symm)
    exact ⟨diff,H.stream lt prev ev (by simp) (.inl rfl)
      (by simp [Plain,tcgen05,issueOf,ev]) (by simp [proxy,ev]) diff⟩
  · intro e he
    obtain ⟨t,r,j,v,ev,_⟩ := events _ he
    exact ⟨t,r,j,v,ev⟩
  · intro e he y hy
    rw [deviceOf,deviceOf,dev e he,dev y hy]
  · intro e he
    obtain ⟨t,r,j,v,ev,_,active⟩ := events _ he
    obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
    simp only [Exec.ctaOf,Exec.thOf,ev,cta]
    exact active

end Lachesis.FA4SplitContext.History

#print axioms Lachesis.FA4SplitContext.History.counter
