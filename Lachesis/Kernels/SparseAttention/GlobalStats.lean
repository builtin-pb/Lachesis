import Kernels.SparseAttention.GlobalLoad

/-! # A store index is the head number in a valid row

The branch after the head-count load suffices for the low six bits.
No hypothesis on the values to be written is needed. -/

namespace Lachesis.SparseAttention.Outward.Advance
open Front Flow Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {s z : State} {r : Rec} {i p x y : Nat} (a : Advance H t i r s z)

include a

private theorem mov {u : Nat} (hp : s.pc + 1 = p + 1)
    (hl : line p = (none,.alu .mov x [.reg y])) (hv : s.regs y = some u) :
    z.regs x = some u := by
  have eq := Nat.succ.inj hp
  have hline : line s.pc = (none,.alu .mov x [.reg y]) := by rw [eq]; exact hl
  rw [a.hn.alu H.setup (ns := [u]) hline (by simp [List.mapM_cons,TState.val,hv]) rfl rfl]
  simp [TState.adv,TState.set,AluOp.apply]

private theorem small (lo : 1135 ≤ z.pc) (hi : z.pc < 1165) : Head t < 64 := by
  rcases a.hc.gate lo hi with ⟨l,u⟩|⟨hp,hv⟩
  · exact a.old.small l u
  · have hz := hv _ (a.old.large (by omega) (by omega))
    by_contra! hn
    exact ind_ne.mpr (show 63 < Head t by omega) hz

private theorem index (hp : s.pc + 1 = 1165) : Indexed k id (z.regs 1527) := by
  have hl : line s.pc = (none,.alu (.madLo 32) 1527 [.reg 1498,.reg 85,.reg 1482]) := by
    rw [show s.pc = 1164 by omega]; rfl
  obtain ⟨m,hm,hr⟩ := a.old.row (by omega) (by omega)
  have hh := a.old.head (by omega) (by omega)
  have hw := a.old.width (by omega) (by omega)
  have hs := a.old.small (by omega) (by omega)
  have limit := H.setup.rows_lt
  refine ⟨64*m+Head t,by omega,?_⟩
  rw [a.hn.alu H.setup (ns := [64,m,Head t]) hl
    (by simp [List.mapM_cons,TState.val,hr,hh,hw]) rfl rfl, a_mad,
    Nat.mod_eq_of_lt (show 64*m+Head t < 2^32 by omega)]
  rfl

private theorem offset (hp : s.pc + 1 = 1169) : Indexed k (4*·) (z.regs 1531) := by
  have hl : line s.pc = (none,.alu (.mulWide 32 true) 1531 [.reg 1527,.imm 4]) := by
    rw [show s.pc = 1168 by omega]; rfl
  obtain ⟨j,hj,hv⟩ := a.old.index (by omega) (by omega)
  change s.regs 1527 = some j at hv
  have limit := H.setup.rows_lt
  refine ⟨j,hj,?_⟩
  rw [a.hn.alu H.setup (ns := [j,4]) hl (by simp [List.mapM_cons,TState.val,hv]) rfl rfl,
    wide32 (by omega) (by decide),Nat.mul_comm j 4]
  rfl

private theorem base (b : Arr) (size : b.size k = SparseAttention.rows k * 256)
    (hp : s.pc + 1 = p + 1) (live : 1169 ≤ p ∧ p < 1174)
    (hl : line p = (none,.alu (.add 64) x [.reg y,.reg 1531]))
    (hv : s.regs y = some (b.addr k)) :
    Indexed k (fun j => b.addr k+4*j) (z.regs x) := by
  obtain ⟨j,hj,hoff⟩ := a.old.off (by omega) (by omega)
  have limit := H.setup.area b
  have hline : line s.pc = (none,.alu (.add 64) x [.reg y,.reg 1531]) := by
    rw [Nat.succ.inj hp]; exact hl
  refine ⟨j,hj,?_⟩
  rw [a.hn.alu H.setup (ns := [b.addr k,4*j]) hline
    (by simp [List.mapM_cons,TState.val,hv,hoff]) rfl rfl, a_add,
    Nat.mod_eq_of_lt (show b.addr k + 4*j < 2^64 by omega)]
  simp [TState.adv,TState.set]

set_option maxHeartbeats 1000000 in
theorem track : Track t z := by
  have lo := a.safe.pc
  refine ⟨a.hc.keep (by decide +kernel) (by decide) a.old.cta (by omega),
    a.hc.keep (by decide +kernel) (by decide) a.old.arg (by omega),a.row,
    a.hc.keep (by decide +kernel) (by decide) a.old.raw (fun hp => a.reply (by omega)),
    a.predicate,
    a.hc.keep (by decide +kernel) (by decide) a.old.lane ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.head ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.large ?_,a.small,
    a.hc.keep (by decide +kernel) (by decide) a.old.width ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.index a.index,
    a.hc.keep (by decide +kernel) (by decide) a.old.maxPar ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.maxBase ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.off a.offset,
    a.hc.keep (by decide +kernel) (by decide) a.old.maxStore ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.sumPar ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.sumBase ?_,
    a.hc.keep (by decide +kernel) (by decide) a.old.sumStore ?_⟩
  · intro hp
    exact a.mov (p := 208) (y := 0) hp rfl (a.safe.known.valAt (key := 0) (lane := true)
      (by rw [show s.pc = 208 by omega]; rfl))
  · intro hp
    have hl : line s.pc = (none,.alu (.and 32) 1482 [.reg 210,.imm 127]) := by
      rw [show s.pc = 1115 by omega]; rfl
    have hv := a.old.lane (by omega) (by omega)
    rw [a.hn.alu H.setup (ns := [t.2.val,127]) hl (by simp [List.mapM_cons,TState.val,hv])
      rfl rfl,a_low (k := 7) (w := 32) (y := 127) rfl (by decide)]
    rfl
  · intro hp
    have hl : line s.pc = (none,.alu (.setp .gt 32 false) 1483 [.reg 1482,.imm 63]) := by
      rw [show s.pc = 1116 by omega]; rfl
    have hv := a.old.head (by omega) (by omega)
    rw [a.hn.alu H.setup (ns := [Head t,63]) hl (by simp [List.mapM_cons,TState.val,hv])
      rfl rfl,a_gtu,Nat.mod_eq_of_lt (show Head t < 2^32 by unfold Head; omega)]
    rfl
  · intro hp
    rw [a.param (p := 1133) (x := 1498) (o := 8) (w := 4)
      (by omega) rfl (by decide) (by decide),H.setup.host.heads]
  · intro hp
    exact a.param (p := 1166) (o := 112) (w := 8) (by omega) rfl (by decide) (by decide)
  · intro hp
    exact a.mov (p := 1167) (y := 1529) hp rfl (a.old.maxPar (by omega) (by omega))
  · intro hp
    exact a.base .mx (p := 1169) (y := 1530) rfl hp (by decide) rfl
      (a.old.maxBase (by omega) (by omega))
  · intro hp
    exact a.param (p := 1171) (o := 120) (w := 8) (by omega) rfl (by decide) (by decide)
  · intro hp
    exact a.mov (p := 1172) (y := 1533) hp rfl (a.old.sumPar (by omega) (by omega))
  · intro hp
    exact a.base .lse (p := 1173) (y := 1534) rfl hp (by decide) rfl
      (a.old.sumBase (by omega) (by omega))

end Lachesis.SparseAttention.Outward.Advance
