import Kernels.FA4SplitContext.W15Known

/-! # Every consumed data byte in warp 15 has been written -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Prepare
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w r : H.E} {l : Location}

set_option maxHeartbeats 1200000 in
theorem initialized (F : Frame H) (D : Domains H) (G : Setup H) (Q : Queries H)
    {κ : Fin S.launches.length} (idx : κ.val=1) (B : H.Barriers κ)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t)
    (who : H.X.thOf r = some t) (rf : H.X.rf w l r) (plain : H.X.obj r = false) :
    H.X.wv w ≠ .leftover := by
  obtain ⟨wr,rd,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨i,k,y,ev,_,role⟩ := observe F D G ht warp pres who
  cases role with
  | quiet fp _ => simp [In,fp_own ev,fp] at hr
  | @arg j o n v fit =>
    have decl : S.launches[t.1].d.params[j]? = some (argVar S.launches[t.1].d j) := by
      have le : j < S.launches[t.1].d.params.length := by
        rw [Tile.second H ht,Tile.kernel H]
        exact fit
      simp only [argVar,List.getElem?_eq_getElem le,Option.getD_some]

    rw [In,fp_own ev] at hr
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    have sp := H.param_space _ (List.mem_of_getElem? decl) (o+q)
    obtain ⟨z,y,hwv⟩ := H.param_only sp wr hw
    rw [In,Exec.fp,hwv,List.mem_singleton] at hw
    subst z
    rw [wv,hwv,H.graph.initial_value hwv]
    change S.prog.init (some t.1.val,.byte (argVar S.launches[t.1].d j).name none (o+q)) ≠ .leftover
    rw [H.param_init _ decl]
    simp
  | input kind fit => exact known_input F D ht fit kind ev rf
  | inc => exact known_update F D G ht ev rf
  | store => simp [Reads,acc?,ev,Op.reads] at rd
  | receive =>
    have hit : l ∈ Tile.shared t.2.1.val 2392 4 := by rwa [In,shared_fp ev] at hr
    have bound : 2 < 4 := by decide
    exact known_mail F D G ht (b:=2) ev bound (touching F D G ht warp ev rfl (inside bound hit) hr) rf
  | warp m fp =>
    have hw : H.X.In r (some 1,.meet t.2.1.val (t.2.2.val/32) full m) := by
      rw [In,fp_own ev,fp,History.meet,ht]
      exact .head _
    have obj := ((W15.counted H _ _ _ _).reads (.inl rd) (not_init_own ev) hw).2
    cases plain.symm.trans obj

  | bar fp =>
    have hb : H.X.In r ((S.prog.env t).bar 0) := by
      rw [In,fp_own ev,fp,History.bar]
      exact .head _
    obtain ⟨_,_,_,_,⟨_,he⟩|⟨_,_,he⟩⟩ :=
      H.bar_events t B (ht.trans idx.symm) hb (not_init_own ev)
    all_goals
      rw [obj,acc?,he] at plain
      exact ((by decide : true ≠ false) plain).elim
  | adj | arrive =>
    rw [obj,acc?,ev] at plain
    exact ((by decide : true ≠ false) plain).elim
  | @wait s q v empty =>
    have event : Sampled H t.2.1.val empty r := ⟨_,_,_,_,_,_,ht,rfl,ev⟩
    obtain ⟨a,ha,query⟩ := Q _ (Tile.limits H ht).1 empty r event
    simp only [Option.mem_def,acc?,ev,Option.some.injEq] at ha
    subst a
    rw [obj,acc?,ev] at plain
    cases q with
    | ret => contradiction
    | test d | wait d => cases d <;> contradiction

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.initialized
