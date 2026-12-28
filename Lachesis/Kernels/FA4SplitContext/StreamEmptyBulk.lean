import Kernels.FA4SplitContext.StreamEmptyBasis
import Proofs.Kit.Kit

/-! # Copy units, signals and the tensor-core issue -/
namespace Lachesis.FA4SplitContext.Verification.Foot
open Front Flow Tile
open Dispatch (Location Record)
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {x i n k : Nat} {r : Record} {s z : State} {env : Env Reg Location}
  {op : Instr Reg} {u : Told} {v : Pick}

private theorem reads {ls : List (Access Location Nat .unit)} {o : AsyncOperand} {a : Val}
    {fp : List Location} :
    (Marked (Op.read (R:=Nat) .weak (.feed o) a) → ∃ j, atByte x j ∈ fp) ∧
    (fp = [] → Clipped ls (.read .weak (.feed o) a)) :=
  ⟨False.elim,fun _ => .read _ _⟩

private theorem writes {ls : List (Access Location Nat .unit)} {b : Nat} {fp : List Location} :
    (Marked (Op.write (R:=Nat) (p:=.unit) .weak b) → ∃ j, atByte x j ∈ fp) ∧
    (fp = [] → Clipped ls (.write .weak b)) :=
  ⟨False.elim,fun _ => .write _⟩

private theorem signal {ls : List (Access Location Nat .unit)} {fp : List Location}
    {w : Win} {n : Nat} {value : Val} {m : Nat} {tx : Int}
    (H : History c S p f a) (ht : t.1.val=1) (hw : w = .sp .shared ∨ w = .cluster)
    (h : (S.prog.env t).mbar w n = some fp) :
    let b : Access Location Nat .unit := .signal fp (.mb m tx) value
    (Marked b.op → ∃ j, atByte t.2.1.val j ∈ b.fp) ∧ (b.fp = [] → Clipped ls b.op) :=
  ⟨fun _ => word H ht hw h,fun he => (width (k:=8) (by decide) h he).elim⟩

set_option maxHeartbeats 900000 in
theorem copy {dw sw : Win} {dst src : Src Reg} {sz : Span Reg} {mb cm : Option (Src Reg)}
    {g : Bool} (H : History c S p f a) (ht : t.1.val=1)
    (hd : dw = .sp .shared) (hc : cm = none)
    (h : Instr.step (S.prog.env t) s u v (.cpBulk dw sw dst src sz mb cm g) = some (r,z)) :
    Shape t.2.1.val r := by
  subst dw cm
  constructor
  · obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    intro st hs y mem
    rw [own] at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact True.intro
    rw [hf st hs,List.mem_singleton] at mem
    subst y
    exact True.intro
  intro us hu y hx
  obtain ⟨i,hidx⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,b,send,cm,lm,_,_,_,hcm,_,_,step⟩ := bulk_unit h hidx
  cases hcm
  rcases step with ⟨fp,rfl,rfl⟩|⟨w,ad,lb,ps,ls,ld,lf,hw,_,hls,hld,_,_,bar,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact reads
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|rfl|rfl)|hx)|⟨_,rfl⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact reads
  · exact reads
  · refine ⟨False.elim,?_⟩
    change ld = [] → _
    intro he
    have hl := Warp.mapM_length hld
    rw [he,List.length_nil] at hl
    have nil := List.length_eq_zero_iff.mp hl.symm
    rw [nil] at hls
    have src : ls=[] := by simpa using hls.symm
    subst ls
    apply Clipped.copy (v:=u.unit i 1)
    cases lm <;> rfl
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,hfp,rfl⟩ := hx
    obtain ⟨_,_,_,read,_⟩ := bar fp hfp
    exact signal H ht (.inl rfl) read
  exact writes

theorem commit {d : Src Reg} (H : History c S p f a) (ht : t.1.val=1)
    (h : Instr.step (S.prog.env t) s u v (.commit d none) = some (r,z)) :
    Shape t.2.1.val r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,hcm,_,_,ls,units,rfl,_⟩ := h
  cases hcm
  refine ⟨by simp [Own],?_⟩
  intro us hu y hx
  obtain ⟨⟨⟨w,ad⟩,j⟩,hw,hq⟩ := mapM_mem units _ hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.fst_mem_of_mem_zipIdx hw))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hq
  obtain ⟨_,_,_,read,rfl⟩ := hq
  obtain rfl := List.mem_singleton.mp hx
  exact signal H ht (.inr rfl) read

theorem mma {kind d o left tr right input ms sc enable}
    (h : Instr.step env s u v (.mma kind d o left tr right input ms sc enable) = some (r,z)) :
    Shape x r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,us,hu,rfl,_⟩ := h
  refine ⟨by simp [Own],?_⟩
  intro bs hb y he
  obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,_,_,_,_,_,rfl⟩ := eq
  rcases List.mem_append.mp he with he|he
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact reads
  split at he
  · contradiction
  obtain rfl := List.mem_singleton.mp he
  exact writes

end Lachesis.FA4SplitContext.Verification.Foot
