import Proofs.Kit.Barriers.Visits.Allocator
import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Matrix.Unit
import Proofs.Kit.Matrix.Data

/-!
# Which instructions touch a Tensor Memory cell?

For an unpaired launch, a located cell belongs to the issuing CTA.
An allocator instruction acts on the thread. A multiply or a lane
transfer acts on a unit, where its accesses are ordinary data.
-/

namespace Lachesis.Flow.Barriers.Cells

open Front Warp Prog

/-- Scalar and vector loads and stores use byte windows. -/
def byteWindows : Instr Nat → Bool
  | .ld _ (.sp .tmem) .. | .st _ (.sp .tmem) .. => false
  | _ => true

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {s s' : State} {z : Instr Nat} {r : StepOut Loc} {c row col : Nat}

private theorem cell_window {w : Win} {al n : Nat}
    (hit : ((ℓ.prog d).env t).locate w al n = some (.cell c row col)) :
    w = .sp .tmem ∧ t.1.val = c ∧ row < 128 ∧ col < 512 := by
  have width := (Realizable.Layout.locate (ℓ := ℓ) (d := d) (c := t.1) (t := t.2) hit).width d
  change 32 = if w = .sp .tmem then 32 else 8 at width
  split at width
  · rename_i hw
    subst w
    change ℓ.locate d t.1 t.2 (.sp .tmem) al n = _ at hit
    simp only [KLaunch.locate,Vars.locateIn] at hit
    split at hit
    · rename_i bounds
      cases hit
      exact ⟨rfl,rfl,bounds⟩
    cases hit
  contradiction

private def hide (e : Env Nat Loc) := { e with locate := fun w =>
  match w with
  | .sp .tmem => fun _ _ => none
  | _ => e.locate w }

private def Plain (x : Access Loc Nat .unit) : Prop :=
  (∃ fp o y, x = ⟨fp,.read .weak (.feed o) y⟩ ∧ ∀ a ok, o ≠ .map a ok) ∨ ∃ fp n, x = ⟨fp,.write .weak n⟩

private def Record (z : Instr Nat) (r : StepOut Loc) (c row col : Nat) : Prop :=
  (∀ {k j : Nat} {x : Access Loc Empty .thread},
    (r.own[k]?).bind (·[j]?) = some (.acc x) → Loc.cell c row col ∈ x.fp →
    (z matches .alloc .. | .dealloc ..)) ∧
  ∀ u ∈ r.unit, ∀ x ∈ u, Loc.cell c row col ∈ x.fp →
    Plain x ∧ (z matches .mma .. | .tcLd .. | .tcSt ..)

private theorem away (hp : d.paired = false) (step : Took ((ℓ.prog d).env t) s z r s')
    (same : ∀ (e : Env Nat Loc) x, Instr.step (hide e) s z x = Instr.step e s z x) :
    Record z r c row col := by
  obtain ⟨x,h⟩ := step
  have facts := instr_fp (env := hide ((ℓ.prog d).env t)) ((same _ x).trans h)
  have miss : ∀ wr, ¬Placed (hide ((ℓ.prog d).env t)) z wr (.cell c row col) := by
    rintro wr (⟨w,k,n,loc,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨_,peer,_⟩)
    rotate_right
    · cases peer.symm.trans (env_pair hp t)
    · by_cases h : w = .sp .tmem
      · subst w; cases loc
      apply h
      have same : (hide ((ℓ.prog d).env t)).locate w = ((ℓ.prog d).env t).locate w := by
        cases w with
        | sp w => cases w <;> first | contradiction | rfl
        | _ => rfl
      rw [same] at loc
      exact (cell_window (ℓ := ℓ) (d := d) (t := t) loc).1
    all_goals cases he
  constructor
  · intro k j b stage hit
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := facts.meetAt miss stage hit
    cases eq
  intro u hu b hb hit
  exact (miss _ (facts.1 u hu b hb _ hit)).elim

private theorem issue {x : Nat} {mt : Meet} {op : AsyncOp} {u : List (Access Loc Nat .unit)} {after : State}
    (kind : z matches .mma .. | .tcLd .. | .tcSt ..)
    (h : tcIssue ((ℓ.prog d).env t) s z x mt op u after = some (r,s'))
    (data : ∀ a ∈ u, Plain a) : Record z r c row col := by
  rcases tcIssue_cases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
  all_goals
    constructor
    · intro k j a stage hit
      rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at stage
      all_goals subst a; simp [env_meet] at hit
    intro xs mem a ha _
    cases List.mem_singleton.mp mem
    exact ⟨data a ha,kind⟩

private theorem load {sh pk ds a o h}
    (ht : Took ((ℓ.prog d).env t) s (.tcLd sh pk ds a o h) r s') :
    Record (.tcLd sh pk ds a o h) r c row col := by
  obtain ⟨_,ht⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
  obtain ⟨_,_,_,_,_,_,ht⟩ := ht
  refine issue rfl ht ?_
  intro a ha
  obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp ha
  exact .inl ⟨_,_,_,rfl,fun _ _ => nofun⟩

private theorem store {sh pk a o h xs}
    (ht : Took ((ℓ.prog d).env t) s (.tcSt sh pk a o h xs) r s') :
    Record (.tcSt sh pk a o h xs) r c row col := by
  obtain ⟨_,ht⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
  obtain ⟨_,_,_,_,_,_,ht⟩ := ht
  refine issue rfl ht ?_
  intro a ha
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp ha
  exact .inr ⟨_,_,rfl⟩

private theorem multiply {k dst o a aT b j ms sc en}
    (ht : Took ((ℓ.prog d).env t) s (.mma k dst o a aT b j ms sc en) r s') :
    Record (.mma k dst o a aT b j ms sc en) r c row col := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,hus,rfl,_⟩ := h
  refine ⟨?_,?_⟩
  · intro k j a hit
    obtain ⟨u,hu,hj⟩ := bind_getElem_mem hit
    have := List.mem_of_getElem? hu
    simp at this
    subst u
    have := List.mem_of_getElem? hj
    simp at this
  intro xs hx a ha _
  refine ⟨?_,rfl⟩
  obtain ⟨⟨_,_,_⟩,_,he⟩ := Front.mapM_mem hus xs hx
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,hrs,_,_,_,_,_,_,rfl⟩ := he
  rcases List.mem_append.mp ha with before | after
  · obtain ⟨⟨⟨_,_⟩,_⟩,hz,rfl⟩ := List.mem_map.mp before
    exact .inl ⟨_,_,_,rfl,Warp.mmaReads_not_map hrs _ (List.of_mem_zip hz).1⟩
  split at after <;> simp at after
  subst a
  exact .inr ⟨_,_,rfl⟩

/-- A cancellation request writes the cluster's shared windows (`Env.dests`), which hiding Tensor Memory leaves. -/
private theorem cancel_same (e : Env Nat Loc) {a mb : Src Nat} (x) :
    Instr.step (hide e) s (.tryCancel a mb true) x = Instr.step e s (.tryCancel a mb true) x := by
  obtain ⟨r, ws⟩ := x
  have each : ∀ p ∈ (e.dests (.sp .shared) (some e.everyCta)).zip ws, p.1.1 = .cluster := by
    intro p hp
    obtain ⟨_,_,h⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    rw [← h]
  simp only [Instr.step, ite_true]
  rw [show (hide e).dests (.sp .shared) (some (hide e).everyCta) = e.dests (.sp .shared) (some e.everyCta) from rfl]
  generalize e.dests (.sp .shared) (some e.everyCta) = ds at *
  congr 1; funext; congr 1; funext; congr 1; funext; congr 1
  exact mapM_congr' fun ⟨⟨w,_⟩,_⟩ hp => by cases each _ hp; rfl

set_option maxHeartbeats 1400000 in
/-- A tile copy locates only shared and global memory, which hiding Tensor Memory leaves. -/
private theorem tile_same (e : Env Nat Loc) {dw sw : Space} {dst src : Src Nat} {cs mb}
    (h : dw = .shared ∧ sw = .global ∨ dw = .global ∧ sw = .shared) (x) :
    Instr.step (hide e) s (.cpBulk (.sp dw) (.sp sw) dst src (.tile [cs]) mb none false) x =
      Instr.step e s (.cpBulk (.sp dw) (.sp sw) dst src (.tile [cs]) mb none false) x := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> rcases x with ⟨_, _ | _⟩ <;> rfl

private theorem free {x y}
    (ht : Took ((ℓ.prog d).env t) s (.dealloc x y) r s') :
    Record (.dealloc x y) r c row col := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  exact ⟨fun _ _ => rfl,by simp [(taken h).1]⟩

private theorem scalar_load {w k ds a}
    (hp : d.paired = false)
    (ht : Took ((ℓ.prog d).env t) s (.ld .weak w k ds a) r s')
    (byte : byteWindows (.ld .weak w k ds a)) :
    Record (.ld .weak w k ds a) r c row col := by
  cases w with
  | sp sp => cases sp <;> first | contradiction | exact away hp ht (fun _ _ => rfl)
  | _ => exact away hp ht (fun _ _ => rfl)

private theorem scalar_store {w k a xs}
    (hp : d.paired = false)
    (ht : Took ((ℓ.prog d).env t) s (.st .weak (.sp w) k a xs) r s')
    (byte : byteWindows (.st .weak (.sp w) k a xs)) :
    Record (.st .weak (.sp w) k a xs) r c row col := by
  cases w <;> first | contradiction | exact away hp ht (fun _ _ => rfl)

set_option maxHeartbeats 1400000 in
private theorem classify {u} (hp : d.paired = false)
    (ht : Took ((ℓ.prog d).env t) s z r s') (hz : uses z = some u) (byte : byteWindows z) :
    Record z r c row col := by
  unfold uses at hz
  split at hz
  case' h_10 =>
    obtain ⟨p,he,_⟩ := Option.bind_eq_some_iff.mp hz
    fun_cases port z <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
  case' h_4 fld => cases fld
  case h_8 => exact away hp ht fun e _ => cancel_same e _
  all_goals first
    | exact scalar_load hp ht byte
    | exact scalar_store hp ht byte
    | exact load ht
    | exact store ht
    | exact multiply ht
    | exact free ht
    | exact ⟨fun _ _ => rfl,by simp [(grant_of hp ht).1]⟩
    | exact away hp ht fun e => tile_same e (by simp)
    | exact away hp ht (fun _ _ => rfl)
    | exact away hp ht (by intro _ vs; cases vs <;> rfl)

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e i : E} {n k j : Nat} {x : Access Loc Empty .thread}
  (unpaired : d.paired = false)
  (supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u)
  (windows : d.body.all fun l => byteWindows l.2)

include unpaired supports windows

theorem own (atN : (runs t)[n]? = some r)
    (stage : (r.own[k]?).bind (·[j]?) = some (.acc x)) (hit : Loc.cell c row col ∈ x.fp) :
    ∃ g z, d.body[((tape t).st n).pc]? = some (g,z) ∧
      Guard.eval ((ℓ.prog d).env t) ((tape t).st n) g = some true ∧
      (z matches .alloc .. | .dealloc ..) := by
  have hv := (tape t).step atN
  obtain ⟨_,g,z,line,_⟩ := stepFacts hv
  have mem : (g,z) ∈ d.body := List.mem_of_getElem? line
  obtain ⟨_,hu⟩ := supports mem
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨active,ht⟩|⟨_,rfl,_⟩
  · exact ⟨g,z,line,active,(classify unpaired ht hu (List.all_eq_true.mp windows _ mem)).1 stage hit⟩
  simp at stage

theorem instruction {xs : List (Access Loc Nat .unit)} {x : Access Loc Nat .unit}
    (atN : (runs t)[n]? = some r) (ux : xs ∈ r.unit) (hx : x ∈ xs)
    (hit : Loc.cell c row col ∈ x.fp) :
    ∃ g z, d.body[((tape t).st n).pc]? = some (g,z) ∧
      Guard.eval ((ℓ.prog d).env t) ((tape t).st n) g = some true ∧
      (z matches .mma .. | .tcLd .. | .tcSt ..) := by
  have hv := (tape t).step atN
  obtain ⟨_,g,z,line,_⟩ := stepFacts hv
  have mem : (g,z) ∈ d.body := List.mem_of_getElem? line
  obtain ⟨_,hu⟩ := supports mem
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨active,ht⟩|⟨_,rfl,_⟩
  · exact ⟨g,z,line,active,((classify unpaired ht hu (List.all_eq_true.mp windows _ mem)).2 xs ux x hx hit).2⟩
  simp at ux

theorem unit (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (he : (ℓ.prog d).Executes runs G) (iss : G.issueOf e = some i) (hit : G.In e (.cell c row col)) :
    G.originCta e = c ∧ row < 128 ∧ col < 512 ∧ G.obj e = false ∧ G.Data e ∧
      (G.Writes e → ∃ n, G.wv e = .num n) ∧ ∀ a ok, G.operand? e ≠ some (.map a ok) := by
  cases ev : G.ev e with
  | init | own => simp [Exec.issueOf,ev] at iss
  | unit _ y =>
    obtain ⟨_,_,_,hn,_⟩ := he.upTo
    obtain ⟨t,n,u,j,r,b,_,atN,h,tag,eq⟩ := unit_name hn ev
    obtain ⟨xs,hu,hj⟩ := bind_getElem_mem h
    have ux := List.mem_of_getElem? hu
    have bx := List.mem_of_getElem? hj
    have hl : Loc.cell c row col ∈ b.fp := by
      rw [←(Access.mk.inj eq).1]
      exact (show Loc.cell c row col ∈ y.fp by simpa [Exec.In,Exec.fp,ev] using hit)
    have hv := (tape t).step atN
    obtain ⟨g,z,line,fp⟩ := step_fp hv
    have place := fp.1 xs ux b bx _ hl
    have layout : t.1.val = c ∧ row < 128 ∧ col < 512 := by
      rcases place with ⟨_,_,_,h,_⟩|⟨_,h⟩|⟨_,h⟩|h|h|⟨_,peer,_⟩
      rotate_right
      · cases peer.symm.trans (env_pair unpaired t)
      · exact (cell_window h).2
      all_goals cases h
    refine ⟨?_,layout.2.1,layout.2.2,?_⟩
    · obtain ⟨t',_,_,_,_,_,issue⟩ := he.unit_issuer ev
      obtain ⟨_,_,_,tag',_⟩ := own_name hn issue
      cases tag.symm.trans tag'
      rw [Exec.originCta,ev]
      exact (he.own_cta issue).trans layout.1
    have mem : (g,z) ∈ d.body := List.mem_of_getElem? line
    obtain ⟨_,ok⟩ := supports mem
    unfold Valid at hv
    rw [line] at hv
    rcases post_of_step hv with ⟨_,ht⟩|⟨_,rfl,_⟩
    swap
    · simp at ux
    rcases ((classify unpaired ht ok (List.all_eq_true.mp windows _ mem)).2 xs ux b bx hl).1 with
      ⟨_,_,_,rfl,hm⟩|⟨_,_,rfl⟩
    · rw [Access.mapR_read eq] at ev
      exact ⟨Exec.obj_unit ev,.unit_read ev (hm · false),by simp [Exec.Writes,Exec.acc?,ev,Op.writes],
        fun a ok => by simpa [Exec.operand?,Exec.acc?,ev,Op.operand?] using hm a ok⟩
    rw [Access.mapR_write eq] at ev
    exact ⟨Exec.obj_unit ev,.unit_write ev,fun _ => ⟨_,by rw [Exec.wv,Exec.acc?,ev]⟩,
      by simp [Exec.operand?,Exec.acc?,ev,Op.operand?]⟩

end Lachesis.Flow.Barriers.Cells
