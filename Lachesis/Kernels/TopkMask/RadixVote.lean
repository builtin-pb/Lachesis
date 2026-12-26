import Kernels.TopkMask.RadixScanGo
import Kernels.TopkMask.RadixCount

/-! # Reading the completed scan and voting at K705

The script records the two weak loads except at lane 255, where only
the first load is issued. Its predicate is the same one used to prove
uniqueness of the winning lane. -/

namespace Lachesis.TopkMask.Radix.Election
open Front Flow
set_option Elab.async false

variable {S : Launches} (t : S.Thread)

/-- The pair at 2048 is the current prefix and residual. The pair at
2056 receives a default and then the winning lane's two words. -/
def pair (o : Nat) : List (List (Option Nat × Loc)) :=
  (List.range 2).map fun e =>
    (List.range 4).map fun b =>
      (some t.1.val, Loc.byte smem (some (t.2.1.val, none)) (o + e*4 + b))

theorem pair_elems (H : History S) {o : Nat} (off : o = 2048 ∨ o = 2056) :
    (S.prog.env t).elems (.sp .shared) 4 2 (1040 + o) = some (pair t o) := by
  obtain ⟨_, h⟩ := H.call t.1
  exact h.shared_elems (H.program _) t.2 (by decide) (by rw [h.shared]; omega)
    (by omega) (by decide)

local instance (rank v w : Nat) : Decidable (fired rank v w) := by
  unfold fired
  infer_instance

def offer (rank v w : Nat) (tail : Route) : Route :=
  if fired rank v w then
    Script.put 572 (Action.writes .weak (pair t 2056)
      [t.2.2.val, AluOp.apply (.sub 32) [rank, w]]) tail
  else tail

def vote (rank : Nat) (tail : Route) : Route :=
  let u := t.2.2.val
  if u < 256 then
    Script.ask 563 fun m x p =>
      let v := (x.own 0).loaded 4 (p.num 0)
      (Action.reads [Scan.word t u] x, m,
        if u = 255 then offer t rank v 0 tail
        else Script.ask 566 fun m y r =>
          (Action.reads [Scan.word t (u+1)] y, m,
           offer t rank v ((y.own 0).loaded 4 (r.num 0)) tail))
  else tail

variable {t} {n m rank : Nat} {b B : Regs} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem offer_go (H : History S) (hb : Scan.Inputs t b) (keep : Scan.Preserves b B)
    (value : b.lookup 312 = some rank) {v w : Nat}
    (left : B.lookup 407 = some v) (right : B.lookup 408 = some w)
    (more : Walk n Site.voted m b tail) :
    Walk (n+6) 567 m B (offer t rank v w tail) := by
  let lo := AluOp.apply (.setp .lt 32 false) [v, rank]
  let hi := AluOp.apply (.setp .le 32 false) [rank, w]
  let no := AluOp.apply (.or 1) [lo, hi]
  let rem := AluOp.apply (.sub 32) [rank, w]
  have h := H.ofText t
  have rank' := (keep 312 (by decide)).trans value
  have lane := (keep 16 (by decide)).trans hb.lane
  have saved := ((keep.put (r := 409) (by decide) lo).put (r := 410) (by decide) hi).put
    (r := 411) (by decide) no
  refine Go.alu (pc := 567) (ns := [v,rank]) (w := lo) h rfl rfl
    (by simp [vals, opd, left, rank']) rfl rfl rfl ?_
  refine Go.alu (pc := 568) (ns := [rank,w]) (w := hi) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, rank', right]) rfl rfl rfl ?_
  refine Go.alu (pc := 569) (ns := [lo,hi]) (w := no) h rfl rfl rfl rfl rfl rfl ?_
  unfold offer
  split
  · rename_i yes
    refine Go.past (pc := 570) h rfl rfl List.lookup_cons_self (show no = 0 from yes) ?_
    refine Go.alu (pc := 571) (ns := [rank,w]) (w := rem) h rfl rfl
      (by simp [vals, opd, List.lookup_cons, rank', right]) rfl rfl rfl ?_
    exact Action.store (pc := 572) (vs := [t.2.2.val,rem]) h rfl rfl rfl
      (by simp [vals, opd, List.lookup_cons, lane])
      (pair_elems t H (.inr rfl)) Script.puts ((saved.put (r := 412) (by decide) rem).go hb more)
  · rename_i reject
    exact Go.taken (pc := 570) h rfl rfl List.lookup_cons_self (show no ≠ 0 from reject)
      ((saved.go hb more).mono (by omega))

theorem vote_go (H : History S) (hb : Scan.Inputs t b) (value : b.lookup 312 = some rank)
    (more : Walk n Site.voted m b tail) :
    Walk (n+12) 561 m b (vote t rank tail) := by
  have h := H.ofText t
  have keep : Scan.Preserves b b := fun _ _ => rfl
  dsimp only [vote]
  split
  · rename_i hu
    let pred := ind (t.2.2.val = 255)
    have cmp : AluOp.apply (.setp .eq 32 true) [t.2.2.val,255] = pred := by
      rw [setp_s32 (by omega) (by decide)]
      simp [Cmp.test, pred, ind]
      split_ifs <;> omega
    refine Go.past (pc := 561) h rfl rfl hb.pred (ind_zero (by omega)) ?_
    refine Go.alu (pc := 562) (ns := [t.2.2.val,255]) (w := pred) h rfl rfl
      (by simp [vals, opd, hb.lane]) rfl rfl cmp ?_
    have p := keep.put (r := 406) (by decide) pred
    have base := (p 43 (by decide)).trans hb.base
    refine Action.load (pc := 563) h rfl rfl (Scan.address (i := 0) base hu)
      (Scan.elems t H hu) ?_
    intro x r
    refine ⟨some 563, _, Script.asked x r rfl, ?_⟩
    let v := (x.own 0).loaded 4 (r.num 0)
    have q := (p.put (r := 407) (by decide) v).put (r := 408) (by decide) 0
    refine Go.alu (pc := 564) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    split
    · rename_i last
      refine Go.taken (pc := 565) h rfl rfl (w := pred) rfl (ind_ne.mpr last) ?_
      exact (offer_go H hb q value (v := v) (w := 0) rfl rfl more).mono (by omega)
    · rename_i inside
      refine Go.past (pc := 565) h rfl rfl (w := pred) rfl (ind_zero inside) ?_
      have hi : t.2.2.val + 1 < 256 := by omega
      have base' := (q 43 (by decide)).trans hb.base
      refine Action.load (pc := 566) h rfl rfl (Scan.address base' hi) (Scan.elems t H hi) ?_
      intro y s
      refine ⟨some 566, _, Script.asked y s rfl, ?_⟩
      let w := (y.own 0).loaded 4 (s.num 0)
      exact offer_go H hb (q.put (r := 408) (by decide) w) value (v := v) (w := w) rfl rfl more
  · rename_i inactive
    exact Go.taken (pc := 561) h rfl rfl hb.pred (ind_ne.mpr (by omega)) (more.mono (by omega))

end Lachesis.TopkMask.Radix.Election
#print axioms Lachesis.TopkMask.Radix.Election.vote_go
