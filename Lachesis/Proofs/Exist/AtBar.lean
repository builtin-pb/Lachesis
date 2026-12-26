import Proofs.Exist.Frontier
import Proofs.Exist.CtaTail

/-!
# Choosing full warps at one CTA barrier

Use each warp's representative only for the count. The actual arrival
list contains every lane with its own weight. The decision depends
solely on the initial value at this word, so the caller can synchronize
the selected warps before running the resulting tail.
-/

namespace Lachesis.Exist.Frontier

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} (F : Frontier a)

def count (t : Th) := match F.duty t with
  | .cta _ k _ => k
  | _ => 0

def AtBar (c : Th) (b : Fin 16) (wait : Bool) (t : Th) :=
  t ∈ F.crew ∧ F.Full t ∧ ∃ j, (P.env t).bar j = (P.env c).bar b ∧ F.duty t = .cta j (F.count t) wait

theorem distinct {qs : List Th} (nd : (qs.map a.slot).Nodup) :
    (qs.flatMap F.lanes).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => F.nodup t,?_⟩
  rw [List.Nodup,List.pairwise_map] at nd
  apply nd.imp
  intro t u ne
  exact List.disjoint_left.mpr fun x hx hy =>
    ne ((F.slot _ _ hx).symm.trans (F.slot _ _ hy))

theorem bar_lane (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {c b wait t u} (bar : F.AtBar c b wait t) (hu : u ∈ F.lanes t) :
    F.count u = F.count t ∧ ∃ j, (P.env u).bar j = (P.env c).bar b ∧ F.duty u = .cta j (F.count u) wait := by
  obtain ⟨ht,_,j,ct,dt⟩ := bar
  obtain ⟨mem,slot⟩ := F.mem.mp hu
  have eq := (F.uniform hc mem ht slot (good _ mem)).2.2
  have k : F.count u = F.count t := by simp only [count,eq]
  have same := (a.fit.shared u t (a.warp slot)).2.2.2
  exact ⟨k,j,by rw [same,ct],by rw [k,eq,dt]⟩

/-- The arrivals of a warp at a CTA barrier weigh 32. -/
theorem weights {c b wait t} (bar : F.AtBar c b wait t) : ((F.lanes t).map fun u => weight (P.env u)).sum = 32 := by
  obtain ⟨ht,full,_,_,duty⟩ := bar
  exact ((F.full full).2 ((F.present _ ht).whole (.inl (by rw [show Lane.duty _ _ _ _ = _ from duty]; simp)))).2

theorem arrive (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {c b t} (bar : F.AtBar c b false t) {M : Mem L} (credit : Cut.Credit P M) :
    Batch.Returned P M c b (F.lanes t) F.count false := by
  obtain ⟨s,eq,_⟩ := credit c b
  obtain ⟨j,_,duty⟩ := bar.2.2
  obtain ⟨aligned,zero⟩ := (F.present _ bar.1).bar duty
  have keys (u) (hu : u ∈ F.lanes t) := (F.bar_lane hc good bar hu).1
  refine Batch.arrive a.fit (F.nodup t) credit eq (F.weights bar)
    (fun u _ => weight_pos _) ?_ (fun u hu v hv => (keys u hu).trans (keys v hv).symm)
  intro u hu
  rw [keys u hu]
  exact ⟨Nat.pos_of_ne_zero (fun h => by cases zero h),aligned⟩

theorem word (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {c b} {qs : List Th} (nd : (qs.map a.slot).Nodup)
    (bar : ∀ t ∈ qs, F.AtBar c b true t) :
    (∃ rs : List Th, rs.Sublist qs ∧ rs ≠ [] ∧
      ∀ M : Mem L, Cut.Credit P M → M ((P.env c).bar b) = a.memory ((P.env c).bar b) →
        Batch.Returned P M c b (rs.flatMap F.lanes) F.count true) ∨
    (∀ M : Mem L, M ((P.env c).bar b) = a.memory ((P.env c).bar b) →
      ∃ xs : Timeline Th L,
        let N := (Timeline.events xs).foldl Effect.advance M
        Scan P.space M (Timeline.events xs) ∧ (∀ l, l ≠ (P.env c).bar b → N l = M l) ∧
        (∀ u ∈ qs.flatMap F.lanes, ∃ v w,
          Timeline.column xs u = (Lane.rows (Batch.rowsAt P c b F.count true u v w)).take 1 ∧
          ∀ Z : Mem L, Z ((P.env c).bar b) = N ((P.env c).bar b) →
            Stalled P.space Z ⟨Batch.rowsAt P c b F.count true u v w,[]⟩ 1) ∧
        (∀ u ∉ qs.flatMap F.lanes, Timeline.column xs u = [])) := by
  let cta := (P.env c).ctaSize
  let weights := fun t => (F.lanes t).map (Batch.weightAt P)
  obtain ⟨s,eq,aligned,openPhase⟩ := a.credit c b
  have hcta : 0 < cta := (a.fit.ctaSize c).1
  have lt : s.arrived < Realizable.Batch.target cta s.form.1 := by
    rcases openPhase with h | h
    · rw [h,Realizable.Batch.target]
      split <;> omega
    · exact h
  have raw (t) (ht : t ∈ qs) : Realizable.Batch.target cta (F.count t) % 32 = 0 := by
    obtain ⟨j,_,duty⟩ := (bar t ht).2.2
    have h := ((F.present _ (bar t ht).1).bar duty).1
    have := (a.fit.ctaSize c).2
    unfold Realizable.Batch.target cta
    split <;> omega
  have pos (t) (_ : t ∈ qs) (w) (hw : w ∈ weights t) : 0 < w := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    exact weight_pos _
  have sum (t) (ht : t ∈ qs) : (weights t).sum = 32 := F.weights (bar t ht)
  have lanes (rs : List Th) (sub : rs.Sublist qs) :
      Realizable.Batch.lanes F.count weights rs =
        (rs.flatMap F.lanes).map (fun u => (F.count u,Batch.weightAt P u)) := by
    rw [Realizable.Batch.lanes,List.map_flatMap]
    apply List.flatMap_congr
    intro t ht
    simp only [weights,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro u hu
    rw [(F.bar_lane hc good (bar t (sub.subset ht)) hu).1]
  rcases Realizable.Batch.schedule F.count weights qs hcta aligned lt raw pos sum with
    ⟨rs,sub,nonempty,same,fill⟩ | ⟨same,short⟩
  · rw [lanes rs sub] at same fill
    exact .inl ⟨rs,sub,nonempty,fun M credit he =>
      Batch.release a.fit (F.distinct (nd.sublist (sub.map a.slot))) credit
        ((congrArg Prod.snd he).trans eq) same fill⟩
  · rw [lanes qs (List.Sublist.refl _)] at same short
    exact .inr fun M he => Batch.pending (F.distinct nd)
      ((congrArg Prod.snd he).trans eq) same short

/-! ## Joining a CTA tail to its warps

The internal synchronization touches no CTA word. Use a returning tail
for the selected full warps or park all the arrivals, retaining the
CTA word and the participating warp slots. -/

private theorem untouched {us : List Th} {M N : Mem L}
    (same : ∀ l, ¬Cell P l → (∀ u ∈ us, l ≠ a.slot u) → N l = M l)
    (c b) : N ((P.env c).bar b) = M ((P.env c).bar b) :=
  same _ (fun h => (a.fit.bar c b).1 (.inl h)) (fun u _ => Ne.symm (a.fit.meet_bar u _ _ c b))

private theorem after_bar (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {c b wait} {qs : List Th} (bar : ∀ t ∈ qs, F.AtBar c b wait t)
    {u} (hu : u ∈ qs.flatMap F.lanes) {pre}
    (tail : Lane.Tail P (P.env u) (a.s u) (F.After u pre) (F.duty u))
    (v w : Val) : F.After u pre (Batch.rowsAt P c b F.count wait u v w) := by
  obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨_,j,ct,duty⟩ := F.bar_lane hc good (bar t ht) hu
  rw [duty] at tail
  have use := tail v w
  rw [ct,(a.fit.barriers u j).2 c b ct] at use
  exact use

private theorem returned (geo : Basis P) (hc : Counts P)
    (good : ∀ u ∈ F.crew, F.Good u)
    {c b wait} {qs : List Th} (ne : qs ≠ []) (bar : ∀ t ∈ qs, F.AtBar c b wait t)
    (start : F.Synced (qs.flatMap F.lanes) a.memory)
    (finish : ∀ M : Mem L, Cut.Credit P M → M ((P.env c).bar b) = a.memory ((P.env c).bar b) →
      Batch.Returned P M c b (qs.flatMap F.lanes) F.count wait) :
    Grows a ∨ Faults a := by
  obtain ⟨xs,scan,keep,tail,out⟩ := start
  have credit : Cut.Credit P ((Timeline.events xs).foldl Effect.advance a.memory) := by
    intro i j
    rw [untouched keep]
    exact a.credit i j
  obtain ⟨ys,read,final,on,off⟩ := finish _ credit (untouched keep _ _)
  apply F.finish geo hc (us := qs.flatMap F.lanes) _ _ _ _ (xs ++ ys)
  · rw [Timeline.events_append]
    exact scan.append read
  · rw [Timeline.events_append,List.foldl_append]
    exact final
  · intro u hu
    obtain ⟨v,w,he⟩ := on _ hu
    rw [Timeline.column_append,he]
    exact (F.after_bar hc good bar hu (tail u hu).2 v w).served
  · intro u hu
    rw [Timeline.column_append,out _ hu,off _ hu]
    rfl
  · obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil qs ne
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨t,ht,F.self (bar t ht).1⟩)
  · intro u hu
    obtain ⟨t,_,hu⟩ := List.mem_flatMap.mp hu
    exact (F.mem.mp hu).1
  · intro u hu v hv eq
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    exact List.mem_flatMap.mpr ⟨t,ht,F.mem.mpr ⟨hv,eq.symm.trans (F.slot _ _ hu)⟩⟩
  · intro u hu _ v warp named
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨mem,slot⟩ := F.whole (bar _ ht).2.1 u hu v warp named
    exact ⟨List.mem_flatMap.mpr ⟨t,ht,mem⟩,slot⟩

theorem arrive_now (geo : Basis P) (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {c b t} (bar : F.AtBar c b false t) (start : F.Synced (F.lanes t) a.memory) :
    Grows a ∨ Faults a := by
  refine F.returned geo hc good (qs := [t]) (c := c) (b := b) (wait := false)
    (by simp) (by simpa using bar) (by simpa using start) ?_
  intro M credit _
  simpa using F.arrive hc good bar credit

theorem at_word (geo : Basis P) (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {c b} {qs : List Th} (nd : (qs.map a.slot).Nodup)
    (bar : ∀ t ∈ qs, F.AtBar c b true t)
    (start : ∀ rs : List Th, rs.Sublist qs → ∀ M : Mem L,
      (∀ t ∈ rs, (M (a.slot t)).2 = .arrived 0) → F.Synced (rs.flatMap F.lanes) M) :
    (Grows a ∨ Faults a) ∨ Parked a F.offers {u | u ∈ qs.flatMap F.lanes}
      {l | l = (P.env c).bar b ∨ ∃ t ∈ qs, l = a.slot t} := by
  rcases F.word hc good nd bar with ⟨rs,sub,live,finish⟩ | pending
  · exact .inl (F.returned geo hc good live (fun t ht => bar t (sub.subset ht))
      (start _ sub _ (fun t ht => by rw [a.fresh_value (F.present _ (bar t (sub.subset ht)).1).named])) finish)
  right
  constructor
  · rintro l (rfl | ⟨t,_,rfl⟩)
    · exact geo.bar c b
    · exact geo.meeting t _ _
  intro M same
  have slots (t) (ht : t ∈ qs) : (M (a.slot t)).2 = .arrived 0 := by
    rw [same.keep _ (.inl (.inr ⟨t,ht,rfl⟩)),a.fresh_value (F.present _ (bar t ht).1).named]
  obtain ⟨xs,scan,keep,tail,out⟩ := start _ (List.Sublist.refl _) M slots
  obtain ⟨ys,read,away,on,off⟩ := pending _
    ((untouched keep _ _).trans (same.keep _ (.inl (.inl rfl))))
  refine ⟨xs ++ ys,?_⟩
  rw [Timeline.events_append,List.foldl_append]
  refine ⟨scan.append read,Consumes.same ?_,?_,?_,?_⟩
  · intro l hl
    rw [away _ (fun h => (geo.bar c b).1 (.inr (h ▸ hl)))]
    exact keep l (fun h => Space.noConfusion ((geo.alloc hl).symm.trans h))
      (fun u _ h => (geo.meeting u _ _).1 (.inr (h ▸ hl)))
  · intro l hl cell
    rw [away l (fun h => hl (.inl h))]
    refine keep l (fun h => cell (.inl h)) ?_
    intro u hu eq
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    exact hl (.inr ⟨t,ht,eq.trans (F.slot _ _ hu)⟩)
  · intro u hu
    obtain ⟨v,w,he,stall⟩ := on _ hu
    rw [Timeline.column_append,he]
    exact (F.after_bar hc good bar hu (tail u hu).2 v w).park
      (fun Z ret => stall Z (ret.keep _ (.inl (.inl rfl))))
  · intro u hu
    rw [Timeline.column_append,out _ hu,off _ hu]
    rfl

end Lachesis.Exist.Frontier
