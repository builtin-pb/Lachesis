import Kernels.FA4Causal.Tile

/-! # A walk among many registers

The warps that work on the numbers of the matrix hold some hundred of them at a time. `Go.slim` forgets which numbers they are: it keeps the registers `ks` with whatever they hold (`fr`), and, before them, those whose numbers matter.
-/

namespace Lachesis.FA4Causal
open Front Flow

/-- The registers `ks`, each with the number that `f` gives it. -/
def fr (ks : List Nat) (f : Nat → Nat) : Regs := ks.map fun r => (r, f r)

section
variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m : Nat} {b b' : Regs} {F : List Entry}

theorem fr_lookup {ks : List Nat} {f : Nat → Nat} {r v : Nat} (h : (fr ks f).lookup r = some v) : r ∈ ks ∧ v = f r := by
  induction ks with
  | nil => cases h
  | cons x ks ih =>
    change List.lookup r ((x, f x) :: fr ks f) = _ at h
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact ⟨.head _, rfl⟩
    · exact ⟨.tail _ (ih h).1, (ih h).2⟩

/-- Keep the numbers `b'`, each by its proof, and the registers `ks` with whatever they hold. -/
theorem Go.slim (all ks : List Nat) (hk : b.map Prod.fst = all) (hs : ks.all all.contains = true) (hb : Keeps b b') (cont : ∀ f, Go k d q t n pc m (b' ++ fr ks f) F) : Go k d q t n pc m b F := fun s hs' => by
  subst hk
  refine cont (fun r => (b.lookup r).getD 0) s ⟨hs'.pc, hs'.mt, fun r v hr => ?_, hs'.rest⟩
  rw [List.lookup_append] at hr
  cases e : b'.lookup r with
  | some u => rw [e] at hr; cases hr; exact hs'.kn (hb.lookup e)
  | none =>
    rw [e] at hr
    obtain ⟨hm, rfl⟩ := fr_lookup hr
    have := List.all_eq_true.1 hs r hm
    obtain ⟨v, hv⟩ := lookup_mem.2 (List.contains_iff_mem.1 this)
    rw [hv]; exact hs'.kn hv

theorem Keeps.app {a c : Regs} (h : Keeps b a) (h' : Keeps b c) : Keeps b (a ++ c) := by
  induction a with
  | nil => exact h'
  | cons x a ih => exact ⟨h.1, ih h.2⟩
end

theorem flip_ (i : Nat) : AluOp.apply (.xor 32) [i % 2, 1] = (i + 1) % 2 := by rw [a_flip (Nat.mod_lt _ (by decide)) (by decide)]; omega

/-! ## What a warp of 32 lanes reckons from its number -/

section
variable {w x r a b c e o n : Nat}
theorem hi_ (hw : w < 16) (e1 : r = AluOp.apply (.setp .gt 32 true) [w, 3]) : r = ind (3 < w) := by
  subst e1; revert w; decide +kernel
/-- The words of a half: eight bytes further for warps 4 to 7. -/
theorem word_ (hw : w < 8) (hr : r = ind (3 < w)) (e1 : a = AluOp.apply .selp [1, 0, r]) (e2 : c = AluOp.apply (.mulWide 16 false) [a, 8]) (e3 : o = AluOp.apply (.add 32) [adr 0, c]) : o = adr (8 * (w / 4)) := by
  subst hr e1 e2 e3; unfold adr; revert w; decide +kernel
theorem plus_ (ho : a = adr x) (e1 : o = AluOp.apply (.add 32) [a, n]) (h : x + n < 2 ^ 31) (e : c = x + n) : o = adr c := by
  subst ho e1 e; exact adr_add32 h
/-- The lane's row in Tensor Memory, from column `128 * (w / 4)` on. -/
theorem tmem_ (hx : x < 256) (hr : r = ind (3 < x / 32)) {r1 r2 r3 r4 r5 : Nat} (e1 : r1 = AluOp.apply .selp [128, 0, r]) (e2 : r2 = AluOp.apply .mov [x]) (e3 : r3 = AluOp.apply (.shl 32) [r2, 16]) (e4 : r4 = AluOp.apply (.and 32) [r3, 6291456])
    (e5 : r5 = AluOp.apply (.or 32) [r1, r4]) : r5 = Act.tcAdr (x / 32) (128 * (x / 32 / 4)) := by
  subst hr e1 e2 e3 e4 e5; revert r2; decide +kernel
theorem col_ (hx : w < 8) (ha : a = Act.tcAdr w (128 * (w / 4))) (hn : n ∈ [32, 64, 80, 96, 112]) (e1 : o = AluOp.apply (.or 32) [a, n]) : o = Act.tcAdr w (128 * (w / 4) + n) := by
  subst ha e1; exact (by decide +kernel : ∀ w < 8, ∀ n ∈ [32, 64, 80, 96, 112], AluOp.apply (.or 32) [Act.tcAdr w (128 * (w / 4)), n] = Act.tcAdr w (128 * (w / 4) + n)) w hx n hn
/-- The lane's word among the 256 rows'. -/
theorem slot_ (hx : x < 256) (hr : r = ind (3 < x / 32)) {r1 r2 r3 r4 r5 r6 : Nat} (e1 : r1 = AluOp.apply .selp [128, 0, r]) (e2 : r2 = AluOp.apply .mov [x]) (e3 : r3 = AluOp.apply (.and 32) [r2, 127]) (e4 : r4 = AluOp.apply (.or 32) [r1, r3])
    (e5 : r5 = AluOp.apply (.shl 32) [r4, 2]) (e6 : r6 = AluOp.apply (.add 32) [adr 0, r5]) : r6 = adr (4 * (128 * (x / 32 / 4) + rowOf (x / 32) (x % 32))) := by
  subst hr e1 e2 e3 e4 e5 e6; unfold adr rowOf; revert r2; decide +kernel
/-- The number of the barrier that a warp of the scores uses. -/
theorem bar_no (hw : w < 8) (hr : r = ind (3 < w)) {r1 r2 r3 r4 r5 r6 r7 r8 : Nat} (e1 : r1 = AluOp.apply (.shr 32 true) [w, 31]) (e2 : r2 = AluOp.apply (.shr 32 false) [r1, 30]) (e3 : r3 = AluOp.apply (.add 32) [w, r2]) (e4 : r4 = AluOp.apply (.and 32) [r3, 4294967292])
    (e5 : r5 = AluOp.apply (.sub 32) [w, r4]) (e6 : r6 = AluOp.apply .selp [4, 0, r]) (e7 : r7 = AluOp.apply (.add 32) [r5, r6]) (e8 : r8 = AluOp.apply (.add 32) [r7, 3]) : r8 = (bar_ w).val := by
  subst hr e1 e2 e3 e4 e5 e6 e7 e8; revert w; decide +kernel
end
end Lachesis.FA4Causal
