import Kernels.FA4SplitContext.FPlain

/-! # Instructions without tensor memory operands -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

open Warp
variable {i : Instr Reg}

def Away (l : Location) := ∀ x i j, l.2 ≠ .cell x i j

structure Absent (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Away l
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, ∀ l ∈ a.fp, Away l

def restrict (e : Env Reg Location) : Env Reg Location :=
  {e with locate := fun w k n => match w with
    | .sp .param | .sp .global | .sp .shared | .cluster => e.locate w k n
    | _ => none}

def independent : Instr Reg → Bool
  | .ld _ (.sp .param) .. | .ld _ (.sp .global) .. | .ldNc .. | .st _ (.sp .global) ..
  | .atom _ (.sp .global) .. | .alu .. | .approx .. | .unpack .. | .bra .. | .elect ..
  | .fence .. | .shfl .. | .policy .. | .tcWait .. | .mapa ..
  | .setmaxnreg | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit
  | .relinquish | .bar .. | .trap | .tmapReplace (.sp .global) ..
  | .prefetchMap .. | .tmapAcquire .. | .ld _ (.sp .shared) .. | .st _ (.sp .shared) ..
  | .mbInit .. | .arrive _ (.sp .shared) .. | .commit _ none
  | .waitLoop _ .cta _ _ .parity .. => true
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
private theorem preserves {e : Env Reg Location} (ok : independent i) :
    Instr.step (restrict e) s u v i = Instr.step e s u v i := by
  cases i
  case ld sem w k ds a | st sem w k a vs | atom sem w k o d a srcs
     | tmapReplace w a f v | arrive sem w a b c d =>
    cases w with
    | sp a => cases a <;> first | contradiction | rfl
    | _ => contradiction
  case commit d m => cases m <;> first | contradiction | rfl
  all_goals first | contradiction | rfl

theorem global_outside (H : History c S p f a) {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .global) al n = some l) : Away l := by
  rw [History.locate] at hl
  obtain ⟨l,loc,rfl⟩ := Option.map_eq_some_iff.mp hl
  simp only [KLaunch.locate,Vars.locateIn,H.global_none] at loc
  obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
  intro x i j
  nofun

private theorem param_outside {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .param) al n = some l) : Away l := by
  rw [History.locate] at hl
  obtain ⟨l,loc,rfl⟩ := Option.map_eq_some_iff.mp hl
  simp only [KLaunch.locate,Vars.locateIn,Vars.locate] at loc
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some loc
  have sp : v.space = .param := by simpa using (List.mem_filter.mp hv).2
  split at h <;> cases h
  simp [Away,sp]

private theorem remote (H : History c S p f a) (ht : t.1.val = 1) {l : Location} {wr : Bool}
    (pl : Placed (restrict (S.prog.env t)) i wr l) : Away l := by
  rcases pl with ⟨w,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|alloc|wg
  · simp only [restrict] at loc
    split at loc
    · exact param_outside loc
    · exact global_outside H loc
    · obtain ⟨j,eq,rfl⟩ := window H ht (.inl rfl) loc
      simp [Away]
    · obtain ⟨j,eq,rfl⟩ := window H ht (.inr rfl) loc
      simp [Away]
    · contradiction
  · simp [Away,restrict,History.bar]
  · intro x i j
    change ((S.prog.env t).round _).2 ≠ _
    rw [Launches.env_own,Launches.late]
    split <;> nofun
  · have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    simp only [restrict,eq] at alloc
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp alloc
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hl
    simp [Away]
  · change (S.prog.env t).wg = _ at wg
    rw [Launches.env_own,Launches.late] at wg
    split at wg <;> cases wg <;> simp [Away]

theorem restrict_step (H : History c S p f a) (ht : t.1.val = 1)
    (step : Instr.step (restrict (S.prog.env t)) s u v i = some (r,z)) :
    Absent r := by
  obtain ⟨hp,hm⟩ := plain H ht
  obtain ⟨units,pre,sync,post,own,mid,before,after⟩ := instr_fp
    (env:=restrict (S.prog.env t)) hp step hm
  have bes {μ} {x : Access Location Empty .thread} {sy la}
      (b : Beside (Placed (restrict (S.prog.env t)) i) (restrict (S.prog.env t)) s μ sy la (.acc x)) :
      ∀ l ∈ x.fp, Away l := by
    intro l hl
    rcases b with b|⟨_,_,eq,_⟩
    · exact remote H ht (b l hl)
    rw [eq] at hl
    obtain rfl := List.mem_singleton.mp hl
    simp [Away,restrict,History.meet]
  refine ⟨?_,fun us hu b hb l hl => remote H ht (units us hu b hb l hl)⟩
  intro st hst a ha l hl
  rw [own] at hst
  rcases List.mem_append.mp hst with first|last
  · rcases List.mem_append.mp first with first|middle
    · exact bes (before st first _ ha) l hl
    rcases mid with rfl|⟨_,_,_,rfl⟩
    · contradiction
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at middle
    rcases middle with rfl|rfl <;> simp [meetEv] at ha <;> subst a <;>
      simp [restrict,History.meet] at hl <;> subst l <;> simp [Away]
  exact bes (after st last _ ha) l hl

theorem independent_step (H : History c S p f a) (ht : t.1.val = 1)
    (h : independent i) (step : Instr.step (S.prog.env t) s u v i = some (r,z)) :
    Absent r := restrict_step H ht (by rwa [preserves h])

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.independent_step
