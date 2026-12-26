import Kernels.TopkMask.RadixScan

/-! # Executing the in-place scan

The proof factors at the first barrier of a stage. The same pair of
rendezvous surrounds a write of the sum, a write of the unmodified bin,
or no write for a lane beyond the histogram. -/

namespace Lachesis.TopkMask.Radix.Scan
open Front Flow
set_option Elab.async false

variable {S : Launches} {t : S.Thread} {a n m : Nat}
    {b B : Regs} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

/-- Only registers below 381 survive across all stages. -/
structure Inputs (t : S.Thread) (b : Regs) : Prop where
  lane : b.lookup 16 = some t.2.2.val
  base : b.lookup 43 = some (1040 + 4 * t.2.2.val)
  pred : b.lookup 306 = some (ind (255 < t.2.2.val))
  keep : ∀ x v, b.lookup x = some v → x < 381

def Preserves (b B : Regs) : Prop := ∀ r < 381, B.lookup r = b.lookup r

theorem away {r j v : Nat} (ne : j ≠ r) :
    ((j,v)::b).lookup r = b.lookup r := by
  rw [List.lookup_cons]
  split
  · rename_i h
    have := beq_iff_eq.mp h
    omega
  · rfl

theorem Preserves.put (p : Preserves b B) {r : Nat} (high : 381 ≤ r) (v : Nat) :
    Preserves b ((r,v)::B) := by
  intro x hx
  rw [away (by omega), p x hx]

theorem Preserves.go (p : Preserves b B) (hb : Inputs t b) {k pc m : Nat}
    (more : Walk k pc m b tail) : Walk k pc m B tail := by
  intro s hs
  refine more s ⟨hs.pc, hs.mt, ?_, hs.rest⟩
  intro x v hv
  exact hs.kn ((p _ (hb.keep x v hv)).trans hv)

private theorem live (ha : a < 8) {i : Nat} (hi : i ≤ 10) :
    Nat.blt (pc a + i) Site.length = true := by
  rw [Nat.blt_eq]
  unfold pc Site.length
  omega

theorem address {u i : Nat} (base : b.lookup 43 = some (1040 + 4*u))
    (bound : u+i < 256) :
    opd 0 b (.disp 43 32 (1024 + 4*i : Nat)) = some (1040 + (1024 + 4*(u+i))) := by
  rw [opd, base]
  change some (ofInt 32 (↑(1040 + 4*u : Nat) + ↑(1024 + 4*i : Nat))) = _
  exact congrArg some (ofInt_add (by omega) (by omega))

private theorem finish_go (H : History S) (ha : a < 8) (hb : Inputs t b)
    (keep : Preserves b B) {v : Nat} (value : B.lookup (dest a) = some v)
    (more : Walk (n+1) (pc a + 11) (m+2) b tail) :
    Walk (n+5) (readEnd a) m B (finish t a v tail) := by
  have hc := lines ha
  have h := H.ofText t
  have pred := (keep 306 (by decide)).trans hb.pred
  have base := (keep 43 (by decide)).trans hb.base
  have next := Bar.go (pc := writeEnd a) (m := m+1) (n := n) H
    (live ha (by decide)) hc.after (keep.go hb more)
  dsimp only [finish]
  refine Bar.go (pc := readEnd a) H (live ha (by decide)) hc.before ?_
  split
  · rename_i hu
    refine Go.past h (live ha (i := 8) (by decide)) hc.skip pred (ind_zero (by omega)) ?_
    exact Action.store h (live ha (i := 9) (by decide)) hc.save (address (i := 0) base hu)
      (by simp [vals, opd, value]) (elems t H hu) Script.puts next
  · rename_i hu
    exact Go.taken h (live ha (i := 8) (by decide)) hc.skip pred (ind_ne.mpr (by omega)) (next.mono (by omega))

private theorem pair_vals (x v w : Nat) (r : Regs) :
    vals 0 ((x+2,w)::(x,v)::r) [.reg (x+2), .reg x] = some [w,v] := by
  rw [vals, opd, List.lookup_cons_self, vals, opd, away (by omega), List.lookup_cons_self]
  rfl

/-- PC 469+11a through PC 479+11a. A stage costs at most eleven
instructions and adds exactly two to meets on its successful path. -/
theorem stage_go (H : History S) (ha : a < 8) (hb : Inputs t b)
    (more : Walk (n+1) (pc a + 11) (m+2) b tail) :
    Walk (n+12) (pc a) m b (stage t a tail) := by
  have hc := lines ha
  have h := H.ofText t
  have high : 381 ≤ dest a := by unfold dest; omega
  have high1 : 381 ≤ dest a + 1 := by omega
  have high2 : 381 ≤ dest a + 2 := by omega
  have k0 : Preserves b b := fun _ _ => rfl
  have k1 := k0.put high 0
  have pred := (k1 306 (by decide)).trans hb.pred
  have lane := (k1 16 (by decide)).trans hb.lane
  refine Go.alu (ns := [0]) (w := 0) h (live ha (i := 0) (by decide)) hc.start rfl rfl rfl rfl ?_
  dsimp only [stage]
  split
  · rename_i hu
    refine Go.past h (live ha (by decide)) hc.left pred (ind_zero (by omega)) ?_
    let u := t.2.2.val
    let test := ind (256 ≤ u + 2^a)
    have k2 := k1.put high1 test
    refine Go.alu (ns := [u,limit a]) (w := test) h (live ha (by decide)) hc.test
      (by simp only [vals, opd, lane]; rfl) rfl rfl (neighbor ha hu) ?_
    have base := (k2 43 (by decide)).trans hb.base
    refine Action.load h (live ha (by decide)) hc.self (address (i := 0) base hu) (elems t H hu) ?_
    intro x p
    refine ⟨some (pc a + 3), _, Script.asked x p rfl, ?_⟩
    let v := (x.own 0).loaded 4 (p.num 0)
    have k3 := k2.put high v
    have edge : ((dest a,v)::(dest a+1,test)::(dest a,0)::b).lookup (dest a+1) =
        some test := by rw [away (by omega), List.lookup_cons_self]
    split
    · rename_i near
      refine Go.past h (live ha (by decide)) hc.edge edge (ind_zero (by unfold u; omega)) ?_
      have nextBase := (k3 43 (by decide)).trans hb.base
      refine Action.load h (live ha (by decide)) hc.other (address nextBase near) (elems t H near) ?_
      intro y r
      refine ⟨some (pc a + 5), _, Script.asked y r rfl, ?_⟩
      let w := (y.own 0).loaded 4 (r.num 0)
      let sum := AluOp.apply (.add 32) [w,v]
      refine Go.alu (ns := [w,v]) (w := sum) h (live ha (by decide)) hc.add
        (pair_vals _ _ _ _) rfl rfl rfl ?_
      exact finish_go H ha hb ((k3.put high2 w).put high sum) List.lookup_cons_self more
    · rename_i far
      refine Go.taken h (live ha (by decide)) hc.edge edge (ind_ne.mpr (by unfold u; omega)) ?_
      exact (finish_go H ha hb k3 List.lookup_cons_self more).mono (by omega)
  · rename_i inactive
    refine Go.taken h (live ha (by decide)) hc.left pred (ind_ne.mpr (by omega)) ?_
    exact (finish_go H ha hb k1 List.lookup_cons_self more).mono (by omega)

/-- The unrolled loop can be entered at any stage. -/
theorem go (H : History S) (hb : Inputs t b) (count : Nat) (fit : a + count ≤ 8)
    (more : Walk (n+1) (pc (a+count)) (m+2*count) b tail) :
    Walk (n+11*count+1) (pc a) m b (script t tail a count) := by
  induction count generalizing a m with
  | zero => simpa [script] using more
  | succ count ih =>
    have next := ih (a := a+1) (m := m+2) (by omega)
      (by rw [show a+1+count = a+(count+1) by omega,
              show m+2+2*count = m+2*(count+1) by omega]; exact more)
    rw [show pc (a+1) = pc a + 11 by unfold pc; omega] at next
    rw [script, show n+11*(count+1)+1 = n+11*count+12 by omega]
    exact stage_go H (by omega) hb next

end Lachesis.TopkMask.Radix.Scan
#print axioms Lachesis.TopkMask.Radix.Scan.go
