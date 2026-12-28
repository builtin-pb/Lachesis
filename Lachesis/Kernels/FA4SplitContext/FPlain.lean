import Kernels.FA4SplitContext.FBarClear
import Kernels.FA4SplitContext.FWindow
import Proofs.Kit.Host

/-! # Forward records with no access to either mailbox word or its payload -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {i : Instr Reg} {u : Told} {v : Pick}

def Away (l : Location) :=
  ∀ x j, 2368 ≤ j → j < 2400 →
    l.2 ≠ .byte "__dynamic_shmem__0" (some (x,none)) j

structure Far (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Away l
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, ∀ l ∈ a.fp, Away l

theorem Far.fail (far : Far r) : Far r.fail := by
  refine ⟨?_,far.unit⟩
  intro st hst a ha
  rcases List.mem_append.mp hst with hst|hst
  · exact far.own st hst a ha
  obtain rfl := List.mem_singleton.mp hst
  simp at ha

def Outside (keep : Nat → Bool) (l : Location) :=
  ∀ x j, keep (1024+j) = false →
    l.2 ≠ .byte "__dynamic_shmem__0" (some (x,none)) j

structure Only (keep : Nat → Bool) (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Outside keep l
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, ∀ l ∈ a.fp, Outside keep l

def restrict (keep : Nat → Bool) (e : Env Reg Location) : Env Reg Location :=
  {e with locate := fun w k n => match w with
    | .sp .tmem | .sp .param | .sp .global => e.locate w k n
    | .sp .shared | .cluster => if keep n then e.locate w k n else none
    | _ => none}

def independent : Instr Reg → Bool
  | .ld _ (.sp .param) .. | .ld _ (.sp .global) .. | .ldNc .. | .st _ (.sp .global) ..
  | .atom _ (.sp .global) .. | .alu .. | .approx .. | .unpack .. | .bra .. | .elect ..
  | .fence .. | .tcLd .. | .tcSt .. | .shfl .. | .policy .. | .tcWait .. | .mapa ..
  | .setmaxnreg | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit
  | .relinquish | .dealloc .. | .bar .. | .trap | .tmapReplace (.sp .global) ..
  | .prefetchMap .. | .tmapAcquire .. => true
  | _ => false

variable {keep : Nat → Bool}
set_option maxHeartbeats 1500000 in
private theorem preserves {e : Env Reg Location} (ok : independent i) :
    Instr.step (restrict keep e) s u v i = Instr.step e s u v i := by
  cases i
  case ld sem w k ds a | st sem w k a vs | atom sem w k o d a srcs | tmapReplace w a f v =>
    cases w with
    | sp a => cases a <;> first | contradiction | rfl
    | _ => contradiction
  all_goals first | contradiction | rfl

theorem global_outside (H : History c S p f a) {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .global) al n = some l) : Outside keep l := by
  rw [History.locate] at hl
  obtain ⟨l,loc,rfl⟩ := Option.map_eq_some_iff.mp hl
  simp only [KLaunch.locate,Vars.locateIn,H.global_none] at loc
  obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
  intro x j _
  nofun

theorem tensor_outside {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .tmem) al n = some l) : Outside keep l := by
  rw [History.locate] at hl
  obtain ⟨l,loc,rfl⟩ := Option.map_eq_some_iff.mp hl
  simp only [KLaunch.locate,Vars.locateIn] at loc
  split at loc <;> cases loc
  intro x j _
  nofun

private theorem param_outside {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .param) al n = some l) : Outside keep l := by
  rw [History.locate] at hl
  obtain ⟨l,loc,rfl⟩ := Option.map_eq_some_iff.mp hl
  simp only [KLaunch.locate,Vars.locateIn,Vars.locate] at loc
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some loc
  have sp : v.space = .param := by simpa using (List.mem_filter.mp hv).2
  split at h <;> cases h
  simp [Outside,sp]

private theorem remote (H : History c S p f a) (ht : t.1.val = 1) {l : Location} {wr : Bool}
    (pl : Placed (restrict keep (S.prog.env t)) i wr l) : Outside keep l := by
  rcases pl with ⟨w,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|alloc|wg
  · simp only [restrict] at loc
    split at loc
    · exact tensor_outside loc
    · exact param_outside loc
    · exact global_outside H loc
    · split at loc
      · rename_i h
        obtain ⟨j,eq,rfl⟩ := window H ht (.inl rfl) loc
        intro x i h1 bad
        simp at bad
        rw [eq,bad.2,h1] at h
        contradiction
      contradiction
    · split at loc
      · rename_i h
        obtain ⟨j,eq,rfl⟩ := window H ht (.inr rfl) loc
        intro x i h1 bad
        simp at bad
        rw [eq,bad.2,h1] at h
        contradiction
      contradiction
    · contradiction
  · simp [Outside,restrict,History.bar]
  · intro x j _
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
    simp [Outside]
  · change (S.prog.env t).wg = _ at wg
    rw [Launches.env_own,Launches.late] at wg
    split at wg <;> cases wg <;> simp [Outside]

theorem restrict_step (H : History c S p f a) (ht : t.1.val = 1)
    (step : Instr.step (restrict keep (S.prog.env t)) s u v i = some (r,z)) :
    Only keep r := by
  obtain ⟨hp,hm⟩ := plain H ht
  obtain ⟨units,pre,sync,post,own,mid,before,after⟩ := instr_fp
    (env:=restrict keep (S.prog.env t)) hp step hm
  have bes {μ} {x : Access Location Empty .thread} {sy la}
      (b : Beside (Placed (restrict keep (S.prog.env t)) i) (restrict keep (S.prog.env t)) s μ sy la (.acc x)) :
      ∀ l ∈ x.fp, Outside keep l := by
    intro l hl
    rcases b with b|⟨_,_,eq,_⟩
    · exact remote H ht (b l hl)
    rw [eq] at hl
    obtain rfl := List.mem_singleton.mp hl
    simp [Outside,restrict,History.meet]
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
      simp [restrict,History.meet] at hl <;> subst l <;> simp [Outside]
  exact bes (after st last _ ha) l hl

theorem independent_step (keep : Nat → Bool) (H : History c S p f a) (ht : t.1.val = 1)
    (ok : independent i) (step : Instr.step (S.prog.env t) s u v i = some (r,z)) :
    Only keep r := by
  rw [← preserves (keep:=keep) ok] at step
  exact restrict_step H ht step

def nonmail (n : Nat) := Nat.blt n 3392 || Nat.ble 3424 n

theorem Outside.away {l : Location} (h : Outside nonmail l) : Away l := by
  intro x j h1 h2
  apply h x j
  have low : ¬1024+j < 3392 := by omega
  have high : ¬3424 ≤ 1024+j := by omega
  simp [nonmail,show Nat.blt (1024+j) 3392 = false from Bool.eq_false_iff.mpr (fun he => low (Nat.blt_eq.mp he)),show Nat.ble 3424 (1024+j) = false from Bool.eq_false_iff.mpr (fun he => high (Nat.ble_eq.mp he))]

theorem Only.far (h : Only nonmail r) : Far r :=
  ⟨fun st hs a ha l hl => (h.own st hs a ha l hl).away,
    fun us hu a ha l hl => (h.unit us hu a ha l hl).away⟩

theorem global_away (H : History c S p f a) {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .global) al n = some l) : Away l :=
  (global_outside H hl).away

theorem tensor_away {al n : Nat} {l : Location}
    (hl : (S.prog.env t).locate (.sp .tmem) al n = some l) : Away l :=
  (tensor_outside hl).away

theorem plain_step (H : History c S p f a) (ht : t.1.val = 1)
    (ok : independent i) (step : Instr.step (S.prog.env t) s u v i = some (r,z)) :
    Far r := (independent_step nonmail H ht ok step).far

end Lachesis.FA4SplitContext.Tile
