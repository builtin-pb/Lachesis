import Kernels.FA4SplitContext.CorrHandoff
import Kernels.FA4SplitContext.CorrLoop
import Kernels.FA4SplitContext.TileParam

/-! # The correction warp from dispatch to the first final statistics
The ticket selects the split locally. The PC 3564 loop goes from one
below the highest visited key block down to the low endpoint. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m b : Nat} {tail : List (Entry (Option Nat × Loc))}
  (H : History c S p f a) (ht : t.1.val = 1)

noncomputable def lead (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :=
  scan (S.prog.env t) c t.2.2.val (some 1,.wg t.2.1.val (t.2.2.val/128))
    (words c p.ℓ) (params t) (Tile.shared t.2.1.val)

noncomputable def cue (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) (b : Nat) :=
  lead c p t ++ choices (S.prog.env t) c (params t) b ++
    read 3510 (params t 12) 0x3e47c895 ::
      (sizes (words c p.ℓ) c b ++ beginBars (S.prog.env t) t.2.2.val (Tile.shared t.2.1.val))

include H ht

private theorem param12 :
    (S.prog.env t).bytes (.sp .param) 4 4 (2^18*13) = some (params t 12) := by
  have mem := at_field H ht (j:=12) (off:=0) (width:=4) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl
  rw [field,second H ht,kernel H] at mem
  exact mem

private theorem keys (i : Nat) (hi : i ≤ c.batch) :
    (S.prog.env t).bytes (.sp .global) 4 4 (c.base .cuK+4*i) =
    some (words c p.ℓ .cuK i) ∧ c.base .cuK+4*i < 2^64 := by
  have al : 4 ∣ c.base .cuK := (H.contract.arrays .cuK).1
  rw [Nat.dvd_iff_mod_eq_zero] at al
  have mem := H.array_bytes .cuK t (off:=4*i) (.inr rfl)
    (by decide : 0 < 4) (by omega) (by change _ ≤ 4*(c.batch+1); omega)
  rw [ht] at mem
  exact mem

theorem lead_walk (next : Walk (S.prog.env t) n 3381 (m+9)
    (endsAt c (S.prog.env t).lane t.2.1.val (.correction t.2.2.val)) tail) :
    Walk (S.prog.env t) (n+60) 3321 m (dispatched c t.2.2.val t.2.1.val (t.2.2.val/32))
      (lead c p t ++ tail) := by
  have w := units H ht
  exact initial (Tile.text H ht) H.contract (layout H ht) (lane t) w.2.2 w.1
    (array H ht (k:=8) (n:=8) (off:=112) (by decide) (by decide) (by decide) (by decide))
    (array H ht (k:=8) (n:=8) (off:=120) (by decide) (by decide) (by decide) (by decide)) next

theorem unused (stop : c.tickets c.batch ≤ t.2.1.val) :
    Walk (S.prog.env t) (n+89) 3321 m (dispatched c t.2.2.val t.2.1.val (t.2.2.val/32))
      (lead c p t ++ closing (S.prog.env t)) :=
  lead_walk (n:=n+29) H ht (idle (Tile.text H ht) H.contract (limits H ht).1 stop (units H ht).1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem cue_walk (F : Nat → Nat → Factors)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    {q h s : Nat}
    (hq : q = (t.2.1.val-c.tickets b)%c.pairs b)
    (hh : h = (t.2.1.val-c.tickets b)/c.pairs b/c.count b)
    (hs : s = (t.2.1.val-c.tickets b)/c.pairs b%c.count b)
    (next : Walk (S.prog.env t) n 4031
      (post F (turns c b s) (m+10+(if b = 0 then 0 else 1)+4))
      (base c t.2.2.val t.2.1.val b q h s) tail) :
    Walk (S.prog.env t) (n+467*turns c b s+179) 3321 m
      (dispatched c t.2.2.val t.2.1.val (t.2.2.val/32))
      (cue c p t b ++ series t F (turns c b s) ++ tail) := by
  subst q h s
  simp only [cue,List.cons_append,List.append_assoc]
  have code := Tile.text H ht
  have valid := H.contract
  have G := layout H ht
  obtain ⟨_,_,split,_⟩ := valid.ticket_owner hb lo hi
  refine lead_walk H ht ?_
  refine select code valid G hb lo hi ?_
  refine divide code valid hb lo hi ?_
  refine configure code (param12 H ht) ?_
  refine lengths code valid G hb (keys H ht) ?_
  refine blocks code valid hb ?_
  refine has_blocks code valid hb split ?_
  refine ready code (limits H ht).2 (units H ht).1
    (array H ht (k:=8) (n:=8) (off:=208) (by decide) (by decide) (by decide) (by decide)) ?_
  refine countdown code valid hb split ?_
  exact repeat_walk H ht F (few valid hb split) next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.cue_walk
