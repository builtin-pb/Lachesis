import Kernels.DeepSeekRouter.Origin
import Kernels.DeepSeekRouter.Threads
import Proofs.Kit.Launches

/-! # A local byte identifies its launching thread

The producer uses explicit address spaces. In the cluster kernel a
generic address may be chosen, but there are no local variables. In
particular every footprint touching a local byte uses the local window
for all of its elements. -/

namespace Lachesis.Router.PrivatePlace
open Front Realizable.Layout

variable {S : Launches} {t u : S.Thread} {name : String} {b : Nat}

def allowed (d : KDecoded) : Win → Bool
  | .sp .tmem => false
  | .generic => (d.V.vars.filter (·.space == .local)).isEmpty
  | _ => true

def check (d : KDecoded) : Instr Reg → Bool
  | .ld sem w .. => sem == .weak && allowed d w
  | .st sem w .. => sem == .weak && allowed d w
  | .atom _ w .. => w == .sp .shared
  | .spin .. => false
  | _ => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
private theorem body (g : Gate) : ∀ d ∈ programs g, d.body.all (fun p => check d p.2) = true := by
  cases g <;> decide +kernel

theorem line {gate : Gate} {A B : Launched} (H : History gate S A B) {n : Nat} {g i}
    (hl : (S.prog.env t).code[n]? = some (g,i)) : check S.launches[t.1].d i = true := by
  have mem : (g,i) ∈ S.launches[t.1].d.body ∨ i = .asyncWait .start ∨ i = .bra 0 := by
    have h := List.mem_of_getElem? hl
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog] at h
    split at h
    · exact .inl h
    simp only [startAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    tauto
  rcases mem with hm|rfl|rfl
  · exact List.all_eq_true.mp (body gate _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1) (g,i) hm
  · rfl
  · rfl

private theorem slot {V : Vars} {c i a n c' i' : Nat} {sp : Space}
    (h : V.locate c i sp a n = some (.byte name (some (c',some i')) b)) :
    sp = .local ∧ c = c' ∧ i = i' := by
  obtain ⟨v,_,hv,_,_,_,_,he⟩ := varInfo h
  rw [hv] at he
  cases sp <;> simp_all

private theorem window {d : KDecoded} {ℓ : KLaunch} {c i a n c' i' : Nat} {w : Win}
    (hw : allowed d w)
    (h : (d.vars ℓ.dyn).locateIn ℓ.clusters c i w a n = some (.byte name (some (c',some i')) b)) :
    w = .sp .local ∧ c = c' ∧ i = i' := by
  have no {c n sp} (h : (d.vars ℓ.dyn).locate c i sp a n = some (.byte name (some (c',some i')) b))
      (hne : sp ≠ .local) : False := hne (slot h).1
  cases w with
  | generic =>
    rw [Vars.locateIn_generic] at h
    split at h
    · exact (no h nofun).elim
    split at h
    · rw [KDecoded.vars_locate _ _ (by decide)] at h
      have empty : (d.V.vars.filter (·.space == .local)) = [] := List.isEmpty_iff.mp hw
      simp [Vars.locate,empty] at h
    · exact (no h nofun).elim
  | cluster =>
    simp only [Vars.locateIn] at h
    split at h
    · exact (no h nofun).elim
    · contradiction
  | sp sp =>
    cases sp <;> simp only [Vars.locateIn] at h
    case tmem => split at h <;> cases h
    all_goals first
      | exact ⟨rfl,(slot h).2⟩
      | exact (no h nofun).elim
      | split at h <;> first | contradiction | exact (no h nofun).elim

theorem lookup {w : Win} {a n : Nat}
    (hw : allowed S.launches[u.1].d w)
    (h : (S.prog.env u).locate w a n = some (some t.1.val,.byte name (some (t.2.1.val,some t.2.2.val)) b)) :
    u = t ∧ w = .sp .local := by
  rw [History.locate] at h
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hk,rfl⟩ := Prod.mk.inj he
  have win (h : (S.launches[u.1].d.vars S.launches[u.1].ℓ.dyn).locateIn S.launches[u.1].ℓ.clusters
      u.2.1 u.2.2 w a n = some (.byte name (some (t.2.1.val,some t.2.2.val)) b)) :
      u = t ∧ w = .sp .local := by
    obtain ⟨hs,hc,hi⟩ := window (ℓ:=S.launches[u.1].ℓ) hw h
    exact ⟨thread_ext (Option.some.inj hk) hc hi,hs⟩
  simp only [KLaunch.locate] at hl
  split at hl
  all_goals first
    | exact win hl
    | (split at hl
       · cases hl; exact win ‹_›
       · obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte hl; contradiction)

def Placed (u : S.Thread) (fp : List Location) : Prop :=
  ∃ w, allowed S.launches[u.1].d w ∧ ∀ l ∈ fp, ∃ a n, (S.prog.env u).locate w a n = some l

theorem Placed.owner {fp : List Location} (h : Placed (S:=S) u fp)
    (hit : (some t.1.val,Loc.byte name (some (t.2.1.val,some t.2.2.val)) b) ∈ fp) :
    u = t ∧ S.host.address fp = some 0 := by
  obtain ⟨w,hw,at_⟩ := h
  obtain ⟨_,_,hl⟩ := at_ _ hit
  obtain ⟨he,rfl⟩ := lookup (S:=S) (t:=t) (u:=u) hw hl
  refine ⟨he,?_⟩
  cases fp with
  | nil => contradiction
  | cons l ls =>
    obtain ⟨a,n,hh⟩ := at_ l (.head _)
    rw [History.locate] at hh
    obtain ⟨l',hl',rfl⟩ := Option.map_eq_some_iff.mp hh
    change (S.launches[u.1].d.vars S.launches[u.1].ℓ.dyn).locate u.2.1 u.2.2 .local a n = some l' at hl'
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := varInfo hl'
    rfl

end Lachesis.Router.PrivatePlace
