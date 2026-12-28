import Kernels.FA4SplitContext.Stream
import Proofs.Kit.Commit
import Proofs.Kit.Value.Observe

/-! # A published word in a stream

The count and partial arrays have one ordinary store per live byte. The
read can be a thread load or a unit's source read. For either, the launch
start and single writer force reads-from, even in an unfinished execution.
-/

namespace Lachesis.FA4SplitContext
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

theorem Once.writer {E I} {X : Exec (ids I (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {k : KLaunch} {who addr n v j l}
    (once : Once k X who addr n v) (hj : j < n) (at_ : AtByte k (addr+j) l) :
    ∃ w, X.Writes w ∧ ¬X.IsInit w ∧ X.In w l ∧ X.ctaOf w = who ∧
      ∀ w', X.Writes w' → ¬X.IsInit w' → X.In w' l → w' = w := by
  obtain ⟨ls,bs,_,writes⟩ := once
  obtain ⟨l,ha,rfl⟩ := at_
  apply writes
  obtain ⟨length,pos⟩ := mapM_getElem? bs
  specialize pos j
  rw [List.getElem?_range hj] at pos
  have eq : ls[j]? = some l := by simpa using pos.symm.trans ha
  exact List.mem_of_getElem? eq

theorem Once.unique {E I} {X : Exec (ids I (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {k : KLaunch} {who who' addr n v v'}
    (h : Once k X who addr n v) (h' : Once k X who' addr n v') : v = v' := by
  obtain ⟨ls,e,one,_⟩ := h
  obtain ⟨_,e',two,_⟩ := h'
  cases e.symm.trans e'
  exact (two v).mp ((one v).mpr rfl)

theorem History.handoff {x y w : H.E} {l} {u t : S.Thread} {q k v}
    (prev : H.X.thOf x = some u) (lt : u.1.val < t.1.val)
    (ev : H.X.ev w = .own t q k v) (ne : v ≠ .asyncWait .start)
    (edge : y = w ∨ H.X.issueOf y = some w) (plain : H.X.Plain y)
    (nt : H.X.proxy y ≠ .tensormap)
    (reads : H.X.Reads y) (atY : H.X.In y l)
    (writes : H.X.Writes x) (atX : H.X.In x l) (noninitial : ¬H.X.IsInit x)
    (sole : ∀ b, H.X.Writes b → ¬H.X.IsInit b → H.X.In b l → b = x) :
    H.X.rf x l y := by
  have ty : H.X.thOf y = some t := by
    rcases edge with rfl|e
    · simp [thOf,ev]
    obtain ⟨_,h⟩ := unitOf_some e
    simp [thOf,h,ev]
  have diff : x ≠ y := by
    rintro rfl
    cases Option.some.inj (prev.symm.trans ty)
    exact (Nat.lt_irrefl _) lt
  have active : ¬H.X.IsInit y := by rintro ⟨_,_,he⟩; simp [thOf,he] at ty
  exact rf_between H.ok reads atY active writes atX noninitial diff
    (H.stream lt prev ev ne edge plain nt diff)
    fun b hb hl hi d => (d (sole b hb hi hl)).elim

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.History.handoff
