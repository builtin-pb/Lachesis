import Proofs.Exist.Cluster.Cells
import Proofs.Kit.Realizable.SingleWrites

/-!
# Work issued on one CTA or a pair

The issuer may belong to either side. The unit on each side copies
to distinct cells, and each of its reads uses just one width. A
shared matrix descriptor can revisit a byte on a read.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Single

variable {ℓ : KLaunch} {d : KDecoded} {c t u : Nat} {b : Side Loc} {ls : List Loc}

private theorem sharedRead (side : SideAt c u b) {xs : List Nat}
    (h : (xs.mapM fun a => do
      let (w,n) ← b.sh a
      (ℓ.env d c t).locate w 1 n) = some ls) :
    ∀ l ∈ ls, Layout.Data .cluster l := by
  intro l hl
  obtain ⟨_,_,h⟩ := mapM_mem h _ hl
  obtain ⟨⟨w,n⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
  simpa [Layout.Data,side.shared _ w n hs] using Layout.locate h

private theorem tensorRead (side : SideAt c u b) {xs : List Nat} {cs : List Loc}
    (h : xs.mapM ((ℓ.env d c t).locate (.sp .tmem) 1) = some cs) (e : cs.mapM b.tm = some ls) :
    ∀ l ∈ ls, Layout.Data (.sp .tmem) l := by
  intro l hl
  obtain ⟨x,hx,he⟩ := mapM_mem e _ hl
  obtain ⟨j,_,hj⟩ := mapM_mem h x hx
  change ℓ.locate d c t (.sp .tmem) 1 j = some x at hj
  simp only [KLaunch.locate,Vars.locateIn] at hj
  split at hj
  · cases hj
    exact CellAt.data (c := u) ⟨_,_,Option.some.inj (he.symm.trans (side.cells _ _))⟩
  · cases hj

private theorem mmaReads (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    {x : Mma} {ss : List (Side Loc)} {k rs}
    (sides : ∀ b ∈ ss, ∃ u, SideAt c u b)
    (ho : x.ok ss.length) (h : (ℓ.env d c t).mmaReads x ss k = some rs) :
    ∀ p ∈ rs, DataFp p.1 := by
  simp only [Env.mmaReads,Option.bind_eq_bind,Option.pure_def] at h
  obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,side⟩ := sides b (List.mem_of_getElem? hb)
  split_ifs at rest
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨a,ha,bs,hbs,cs,hcs,rest⟩ := rest
    obtain ⟨fs,hfs,rfl⟩ : ∃ fs, (∀ p ∈ fs, DataFp p.1) ∧ a :: bs ++ cs ++ fs = rs := by
      split at rest
      · exact ⟨[], by simp, Option.some.inj rest⟩
      · obtain ⟨fa,hfa,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨fb,hfb,rest⟩ := Option.bind_eq_some_iff.mp rest
        refine ⟨_, ?_, Option.some.inj rest⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro p (rfl | rfl)
        · obtain ⟨_,h,e⟩ := Option.bind_eq_some_iff.mp hfa
          exact ⟨_,tensorRead side h e⟩
        · obtain ⟨_,h,e⟩ := Option.bind_eq_some_iff.mp hfb
          exact ⟨_,tensorRead side h e⟩
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    swap
    · exact hfs p hp
    rcases List.mem_append.mp hp with hp|hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨ls,hls,rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨_,h,e⟩ := Option.bind_eq_some_iff.mp hls
        first | exact ⟨_,tensorRead side h e⟩ | exact ⟨_,sharedRead side e⟩
      · obtain ⟨b,hb,hp⟩ := mapM_mem hbs p hp
        obtain ⟨_,side⟩ := sides b hb
        obtain ⟨ls,hls,rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp hls
        exact ⟨_,sharedRead side e⟩
    · first
      | subst cs; cases hp
      | obtain ⟨_,hm,he⟩ := Option.map_eq_some_iff.mp hcs
        split at he
        · subst cs; cases hp
        · subst cs
          obtain rfl := List.mem_singleton.mp hp
          exact ⟨_,(geo.mmaCells valid side ho hm).2⟩

variable (geo : Frame ℓ d)
    (valid : c < ℓ.nctas) {s z : TState Reg} {r : StepOut Loc}

include geo valid in
theorem mma {k dst o a aT b i ms sc en choices}
    (h : Instr.step (ℓ.env d c t) s (.mma k dst o a aT b i ms sc en) choices = some (r,z)) :
    Writes Action r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨x,_,ss,hss,_,⟨ho,_⟩,_,_,_,hu,rfl,_⟩ := h
  have sides := geo.members valid hss
  apply unitOf
  intro bs hb
  obtain ⟨⟨_,_,_⟩,_,he⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.guard_eq_some',Option.some.injEq] at he
  obtain ⟨_,hr,b,which,_,hd,_,_,rfl⟩ := he
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp he
    exact ⟨mmaReads geo valid sides ho hr (l,o) (List.of_mem_zip hz).1,fun hw => by cases hw⟩
  · split at he
    · simp at he
    · obtain rfl := List.mem_singleton.mp he
      obtain ⟨_,side⟩ := sides b (List.mem_of_getElem? which)
      obtain ⟨nd,data⟩ := geo.mmaCells valid side ho hd
      exact ⟨⟨_,data⟩,fun _ => nd⟩

include geo valid in
theorem tcCp {sh dd o sd vs}
    (h : Instr.step (ℓ.env d c t) s (.tcCp sh dd o sd) vs = some (r,z)) :
    Writes Action r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,hss,_,_,_,hu,rfl,_⟩ := h
  have sides := geo.members valid hss
  apply unitOf
  intro bs hb
  obtain ⟨⟨⟨b,_⟩,_⟩,hz,he⟩ := mapM_mem hu bs hb
  obtain ⟨_,hb',hq⟩ := List.mem_flatMap.mp (List.of_mem_zip hz).1
  obtain ⟨_,hq,⟨⟩⟩ := List.mem_map.mp hq
  obtain ⟨_,side⟩ := sides _ hb'
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,hs,_,hd,_,hm,rfl⟩ := he
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · refine ⟨⟨.cluster,fun l hl => ?_⟩,fun hw => by cases hw⟩
    obtain ⟨_,hs',rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨_,hx,hy⟩ := List.mem_flatten.mp hl
    obtain ⟨⟨_,_⟩,_,he⟩ := mapM_mem hs' _ hx
    obtain ⟨⟨w,n⟩,hs,he⟩ := Option.bind_eq_some_iff.mp he
    simpa [Layout.Data,side.shared _ w n hs] using (geo.bytes valid he).2.2 _ hy
  · obtain rfl := List.mem_singleton.mp he
    obtain ⟨nd,data⟩ := side.unique hm (geo.cpCells valid hq hd)
    exact ⟨⟨_,fun l hl => (data l hl).data⟩,fun _ => nd⟩

end Lachesis.Exist.Cluster
