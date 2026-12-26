import Kernels.GemmFp4.StepPlaces

/-! # The epilogue loads from its own cells and stages the output locally -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {l : Loc} {s v : Flow.State} {b : Access Loc E .unit}
open Flow (Took)
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

include hx in
theorem local_data (remote : X.Remote e l) : ¬Outside l := by
  have where_ := remote.2.2.1
  rw [hx.space] at where_
  intro outer
  cases l with
  | byte n p o =>
    cases p with
    | some _ => exact outer.elim
    | none =>
      change text.program.V.spaceOf (.byte n none o) = _ ∨ text.program.V.spaceOf (.byte n none o) = _ at where_
      unfold Vars.spaceOf at where_
      split at where_ <;> rcases where_ with h|h <;> cases h
  | heap => rcases where_ with h|h <;> cases h
  | _ => exact outer.elim

include hx named in
theorem origin_unit (ev : X.ev e = .unit g b) (ng : name g = .own t m 0 i) :
    X.originCta e = t.1.val := by
  have key := named g
  rw [ng,Prog.evAt] at key
  obtain ⟨x,hx',_⟩ := Option.map_eq_some_iff.mp key
  rw [originCta,ev]
  exact hx.own_cta (Prog.ev_own named ng hx')

theorem store_local (h : Contract ℓ text.program) {i x y : Nat} (hi : i < 4) (run : Took Eₜ s (.cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (place (rank t) (stagedAt i)))
      (.tile [[.imm x,.imm y]]) none none false) r v) : ∀ u ∈ r.unit, ∀ b ∈ u, l ∈ b.fp → (∃ k o, l = .heap k o ∧ b.op.writes) ∨
        ∃ o, l = octet t.1 o ∧ 1024 ≤ o ∧ o < 33792 ∧ b.op.writes = false := by
  have look := h.maps'.2.2.2.2
  have st : stagedAt i % 512 = 0 ∧ 104 ≤ stagedAt i ∧ stagedAt i + 8192 ≤ 228352 := by unfold stagedAt; omega
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨m,ps,ls,ld,v,hm,hps,hs,hd,rfl,_⟩ := step_cpTileStore (by change (ℓ.maps.lookup 4398049394688).isSome; rw [look]; rfl) step
  obtain rfl := Option.some.inj (look.symm.trans hm)
  intro u hu a ha hl
  obtain rfl := List.mem_singleton.mp hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · right
    obtain ⟨q,hq,e⟩ := mapM_mem hs _ hl
    obtain ⟨x,hx,e'⟩ := List.mem_filterMap.mp hq
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e'
    obtain ⟨j,hj,rfl⟩ := ((output_lays (by change place (rank t) (stagedAt i) % 512 = 0; unfold place; omega)).mem hps).mp hx
    change (Eₜ).locate (.sp .shared) 1 (place (rank t) (stagedAt i) + j) = _ at e
    rw [place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)] at e
    cases e
    exact ⟨_,rfl,by unfold stagedAt;omega,by unfold stagedAt;omega,rfl⟩
  obtain ⟨_,_,e⟩ := mapM_mem hd _ hl
  rw [output_loc] at e
  obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap e
  exact .inl ⟨_,_,rfl,rfl⟩

theorem lane_local {sh : TcShape} {pk : Bool} {ds : List Nat} {u : Src Nat} {o m : Nat}
    (run : Took Eₜ s (.tcLd sh pk ds u o m) r v) :
    ∀ us ∈ r.unit, ∀ a ∈ us, l ∈ a.fp → l.home = t.1.val ∧ Cell l := by
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨_,_,ls,found,issue⟩ := tcLdStep_cases step
  have unit : r.unit = [ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩] := by
    rcases tcIssue_cases issue with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
  rw [unit]
  intro us hu a ha
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨⟨l',c⟩,mem,rfl⟩ := List.mem_map.mp ha
  intro hl
  obtain rfl := List.mem_singleton.mp hl
  unfold Env.tcCells at found
  obtain ⟨n,_,e⟩ := mapM_mem found _ (List.fst_mem_of_mem_zipIdx mem)
  split at e
  · change (text.program.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 (.sp .tmem) 1 n = _ at e
    simp only [Vars.locateIn] at e
    split at e <;> cases e
    exact ⟨rfl,_,_,_,rfl⟩
  cases e



end Lachesis.GemmFp4
