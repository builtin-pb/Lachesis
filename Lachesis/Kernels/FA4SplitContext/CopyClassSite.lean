import Kernels.FA4SplitContext.SoftFeedOrigin
import Kernels.FA4SplitContext.CorrQueryOrigin

/-! # Key and value words, and the two Q return words
Only loader operations can increment a full barrier. Only a matrix
commit can increment an empty barrier. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Bank
open Front Flow
open Dispatch (Location Record)
open Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record}
  {pc addr : Nat} {u : Told} {v : Pick} {dst src sig : Src Reg}
  {bs : List (List (Src Reg))}

def possible (pc addr : Nat) :=
  Nat.blt addr 1040 || Nat.ble 1120 addr || (Overlay.Query.loader pc && (Nat.ble 1056 addr && Nat.blt addr 1088))

def other (addr : Nat) := Nat.blt addr 1056 || Nat.ble 1088 addr

noncomputable def check (pc : Nat) (op : Instr Reg) : Bool :=
  match op with
  | .commit d none => Nat.beq (Matrix.Gate.region pc) 3 && Overlay.separated other pc d
  | .arrive _ (.sp .shared) _ d .. => Overlay.separated (possible pc) pc d
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some mb) none false =>
    Overlay.separated (possible pc) pc mb
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem checked : (List.range 5309).all (fun pc => check pc (lineAt pc).2) = true := by
  decide +kernel

def Site (pc : Nat) (r : Record) : Prop :=
  (∀ x o n tx raw, 16≤o → o<96 →
    Ev.acc ⟨shared x o 8,.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) raw⟩
      ∈ r.own.flatten → Overlay.Query.loader pc ∧ 32≤o ∧ o<64) ∧
  ∀ x o n tx raw, 16≤o → o<96 →
    Access.signal (shared x o 8) (.mb n tx) raw ∈ r.unit.flatten →
    (Overlay.Query.loader pc ∧ 32≤o ∧ o<64) ∨
    (Matrix.Gate.region pc=3 ∧ (o<32 ∨ 64≤o) ∧ n=1 ∧ tx=0 ∧
      r.unit=[[.signal (shared x o 8) (.mb n tx) raw]])

theorem Site.fail (ok : Site pc r) : Site pc r.fail := by
  refine ⟨?_,ok.2⟩
  intro x o n tx v lo hi h
  simp only [StepOut.fail,List.flatten_append,List.mem_append] at h
  exact ok.1 x o n tx v lo hi (h.resolve_right (by simp))

theorem Site.high (h : Only Low.keep r) : Site pc r := by
  constructor <;> intro x o n tx raw lo hi hit
  all_goals
    have first : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o) ∈ shared x o 8 :=
      List.mem_map.mpr ⟨0,by simp,rfl⟩
    have low : Low.keep (1024+o)=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have := Nat.ble_eq.mp yes
      omega
    obtain ⟨us,hu,mem⟩ := List.mem_flatten.mp hit
  · exact (h.own _ hu _ mem _ first x o low rfl).elim
  exact (h.unit _ hu _ mem _ first x o low rfl).elim

theorem loader_only {o} (lo : 16≤o) (hi : o<96)
    (sep : possible pc addr) (eq : addr-1024=o) : Overlay.Query.loader pc ∧ 32≤o ∧ o<64 := by
  simp only [possible,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at sep
  exact ⟨(sep.resolve_left (by omega)).1,by omega,by omega⟩

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 1400000 in
theorem bulk (valid : Low.valid false addr)
    (hm : s.val (S.prog.env t) sig = some addr) (sep : possible pc addr)
    (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Site pc r := by
  constructor
  · obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    intro x o n tx raw lo hi hit
    obtain ⟨st,hs,mem⟩ := List.mem_flatten.mp hit
    rw [own] at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
      cases bad
    rw [hf st hs,List.mem_singleton] at mem
    cases mem
  intro x o n tx raw lo hi hit
  left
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
    have := shared_offset ((Soft.Feed.Origin.form H ht (.inl rfl) valid read).symm.trans eq')
    exact loader_only lo hi sep this
  cases hx

end Lachesis.FA4SplitContext.Tile.Loader.Bank
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Bank.bulk
