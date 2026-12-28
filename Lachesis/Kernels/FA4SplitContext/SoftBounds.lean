import Kernels.FA4SplitContext.SoftIntro

/-! # The interval selected from a mailbox word and two adjacent K prefixes -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open Front Flow Prepare Tile Partial
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n i k : Nat} {B : Block c} {tail : List (Entry Location)}

def input (B : Block c) (tid i k : Nat) : Regs :=
  (1729,B.b)::(1829,ticket B)::enter c tid i k

def prefixes (p : Launched) (B : Block c) :=
  [read 2378 (Tile.words c p.ℓ .cuK B.b) (c.k B.b),
   read 2379 (Tile.words c p.ℓ .cuK (B.b+1)) (c.k (B.b+1))]

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

private theorem keys (i : Nat) (hi : i ≤ c.batch) :
    (S.prog.env t).bytes (.sp .global) 4 4 (c.base .cuK+4*i) =
    some (Tile.words c p.ℓ .cuK i) ∧ c.base .cuK+4*i < 2^64 := by
  have al : 4 ∣ c.base .cuK := (H.contract.arrays .cuK).1
  rw [Nat.dvd_iff_mod_eq_zero] at al
  have mem := H.array_bytes .cuK t (off:=4*i) (.inr rfl)
    (by decide : 0 < 4) (by omega) (by change _ ≤ 4*(c.batch+1); omega)
  rw [ht] at mem
  exact mem

theorem lengths
    (next : Walk (S.prog.env t) n 2391 m
      ((1871,c.n B.b)::(1861,c.nk B.b)::input B t.2.2.val i k) tail) :
    Walk (S.prog.env t) (n+15) 2376 m (input B t.2.2.val i k) (prefixes p B ++ tail) := by
  have text := Tile.text H ht
  have l := H.contract.batch_le
  have hb := B.hb
  have k₁ := keys H ht B.b hb.le
  have k₂ := keys H ht (B.b+1) hb
  have inc := H.contract.lengths.2.2 B.b hb
  have maxk := (H.contract.prefix_mono hb le_rfl).2.trans H.contract.selection.2.2.2.2
  change c.k (B.b+1) ≤ 65536 at maxk
  have len : c.nk B.b < 2^31 := (H.contract.nk_bounds hb).2.trans_lt (by decide)
  refine Go.alu (w:=4*B.b) text rfl rfl rfl rfl rfl
    ((mulWide32 _ (by omega : B.b < 2^31) (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu (w:=c.base .cuK + 4*B.b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt k₁.2)) ?_
  refine get text rfl rfl (Prepare.disp rfl k₁.2) k₁.1 (by omega) ?_
  refine get text rfl rfl (Corr.Fix.afterWord rfl k₂.2) k₂.1 (by omega) ?_
  refine Go.alu (w:=c.nk B.b) text rfl rfl rfl rfl rfl (a_sub_nat inc.2.le (by omega)) ?_
  iterate 9 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=c.n B.b) text rfl rfl rfl rfl rfl
    (GatedDelta.ceil_count (p:=6) len (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2 ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem bounds
    (next : Walk (S.prog.env t) n 2403 m (ticketBank B t.2.2.val i k) tail) :
    Walk (S.prog.env t) (n+27) 2376 m (input B t.2.2.val i k) (prefixes p B ++ tail) := by
  refine lengths H ht ?_
  have text := Tile.text H ht
  let z := 2^16*c.count B.b+B.s
  have dp := (H.contract.count_bounds B.b).1
  have dm := B.slots.trans B.cap
  have hs := B.hs
  refine Go.any (ns:=[z,16]) text rfl rfl rfl rfl (gives rfl) fun a e1 => ?_
  have active : 0 < a ∧ a < 2^31 := by
    rw [gives_apply rfl] at e1
    have fit : z < 2^31 := by unfold z; omega
    rw [GatedDelta.sar_nat fit (by decide)] at e1
    unfold z at e1
    omega
  refine Go.any (ns:=[z,65535]) text rfl rfl rfl rfl (gives rfl) fun t e2 => ?_
  refine Go.any (ns:=[a,c.n B.b]) text rfl rfl rfl rfl (gives rfl) fun u e3 => ?_
  refine Go.any (ns:=[u,4294967295]) text rfl rfl rfl rfl (gives rfl) fun v e4 => ?_
  refine Go.any (ns:=[v,a]) text rfl rfl rfl rfl (gives (div_ok (by omega))) fun y e5 => ?_
  refine Go.any (ns:=[c.n B.b,0]) text rfl rfl rfl rfl (gives rfl) fun live e6 => ?_
  refine Go.any (ns:=[y,0,live]) text rfl rfl rfl rfl (gives rfl) fun width e7 => ?_
  refine Go.any (ns:=[width,t]) text rfl rfl rfl rfl (gives rfl) fun lo e8 => ?_
  refine Go.any (ns:=[lo,width]) text rfl rfl rfl rfl (gives rfl) fun bound e9 => ?_
  refine Go.any (ns:=[bound,c.n B.b]) text rfl rfl rfl rfl (gives rfl) fun hi e10 => ?_
  refine Go.any (ns:=[lo,hi]) text rfl rfl rfl rfl (gives rfl) fun empty e11 => ?_
  rw [gives_apply (div_ok (by omega))] at e5
  rw [gives_apply] at e1 e2 e3 e4 e6 e7 e8 e9 e10 e11 <;> try rfl
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := H.contract.block_interval B.hb hs (z:=z) rfl
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
