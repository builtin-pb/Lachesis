import Kernels.FA4SplitContext.SoftFeedWord
import Kernels.FA4SplitContext.CorrLowRoute

/-! # Asynchronous contributors in bytes 96 to 143

The copy engine can post only outside these six words. Commit
operands can select one of the two score words. No asynchronous
arrival can select a probability word. -/
namespace Lachesis.FA4SplitContext.Soft.Feed.Origin
open Front Flow Tile
open Dispatch (Location Record)
open Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record}
  {pc addr : Nat} {u : Told} {v : Pick} {dst src sig : Src Reg}
  {bs : List (List (Src Reg))}

def outside (floor addr : Nat) := Nat.blt addr floor || Nat.ble 1168 addr

noncomputable def check (pc : Nat) (op : Instr Reg) : Bool :=
  match op with
  | .commit d none => Nat.beq (Matrix.Gate.region pc) 3 && Overlay.separated (outside 1136) pc d
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some mb) none false =>
    Overlay.separated (outside 1120) pc mb
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem checked : (List.range 5309).all (fun pc => check pc (lineAt pc).2) = true := by
  decide +kernel

def Site (pc : Nat) (r : Record) : Prop :=
  ∀ x o n tx raw, 96≤o → o≤136 →
    Access.signal (shared x o 8) (.mb n tx) raw ∈ r.unit.flatten →
    Matrix.Gate.region pc=3 ∧ o<112 ∧ n=1 ∧ tx=0 ∧
      r.unit=[[.signal (shared x o 8) (.mb n tx) raw]]

theorem Site.high (h : Only Low.keep r) : Site pc r := by
  intro x o n tx raw lo hi hit
  obtain ⟨us,hu,mem⟩ := List.mem_flatten.mp hit
  have first : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o) ∈ shared x o 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  exact (h.unit _ hu _ mem _ first x o
    (by apply Bool.eq_false_iff.mpr; intro h; have := Nat.ble_eq.mp h; omega) rfl).elim

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem form {fp : List Location} {w : Win} (win : w=.sp .shared ∨ w=.cluster)
    (valid : Low.valid false addr) (ref : (S.prog.env t).mbar w addr = some fp) :
    fp=shared t.2.1.val (addr-1024) 8 := by
  simp only [Low.valid,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at valid
  have eq : addr=1024+(addr-1024) := by omega
  rcases win with rfl|rfl
  · have raw := (Matrix.device H ht).wait (addr-1024) (by omega) (by omega)
    rw [← eq] at raw
    exact Option.some.inj (ref.symm.trans raw)
  have raw := (Matrix.device H ht).commit (addr-1024) (by omega) (by omega)
  rw [← eq] at raw
  exact Option.some.inj (ref.symm.trans raw)

set_option maxHeartbeats 1400000 in
theorem bulk (valid : Low.valid false addr)
    (hm : s.val (S.prog.env t) sig = some addr) (sep : outside 1120 addr)
    (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Site pc r := by
  intro x o n tx raw lo hi hit
  obtain ⟨us,hu,hx⟩ := List.mem_flatten.mp hit
  obtain ⟨i,hidx⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,a,b,cm,lm,_,_,hb,hcm,hlm,_,step⟩ := bulk_unit h hidx
  have at_ : b = some addr := by simpa [hm] using hb.symm
  subst b
  cases hcm
  rcases step with ⟨fp,rfl,rfl⟩|⟨w,ad,lb,ps,ls,ld,lf,hw,hp,hls,hld,hlf,_,bar,rfl⟩
  · cases List.mem_singleton.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|hx|hx)|hx)|⟨_,hx⟩
  · simp only [List.mem_map,Option.mem_toList] at hx
    obtain ⟨_,_,bad⟩ := hx
    cases bad
  · cases hx
  · cases hx
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,hfp,eq⟩ := hx
    obtain ⟨_,_,which,read,he⟩ := bar fp hfp
    cases which
    simp at he
    subst_vars
    have eq' := congrArg Access.fp eq
    have := shared_offset ((form H ht (.inl rfl) valid read).symm.trans eq')
    simp only [outside,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at sep
    omega
  cases hx

end Lachesis.FA4SplitContext.Soft.Feed.Origin
#print axioms Lachesis.FA4SplitContext.Soft.Feed.Origin.bulk
