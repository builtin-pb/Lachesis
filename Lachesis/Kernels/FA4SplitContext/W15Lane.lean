import Kernels.FA4SplitContext.W15Counted

/-! # Every forward warp's returned full-mask wait has all its suppliers

Choose the first thirty-two arrivals by coherence. If a second arrival
of an allocator were among them, an earlier wait of the same lane would
have had to count thirty-two arrivals already. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Warp

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {x w m i k : Nat} (H : History c S p f a)

open Classical in
theorem enough {A : Finset H.E} {e : H.E} {q sem v}
    (all : ∀ z, z ∈ A ↔ H.X.Arrival (some 1,.meet x w full m) z)
    (wait : H.X.ev e = .own t q k
      (.acc ⟨[(some 1,.meet x w full m)],.read sem (.wait (.reached 32)) v⟩)) :
    ∃ B : Finset H.E, (∀ z ∈ B, Early H x w m z) ∧ 32 ≤ B.card := by
  let l := (some 1,Loc.meet x w full m)
  have covers (y : H.E) (mem : y ∈ A) : H.X.In y l := by
    obtain ⟨u,q,k,s,v,ev⟩ := (all y).mp mem
    simp [In,fp_own ev,Ev.fp,l] <;> rfl
  have cnt := counted H x w full m
  obtain ⟨z,hz,_,hz32⟩ := cnt.source H.ok all (by decide : 0 < 32) wait
  by_cases every : ∀ a ∈ A, Early H x w m a
  · have lt : (A.filter (H.X.co · z)).card < A.card := by
      apply Finset.card_lt_card
      exact ⟨Finset.filter_subset _ _,fun h => H.ok.wf.co_irrefl _ (Finset.mem_filter.mp (h hz)).2⟩
    exact ⟨A,every,hz32.trans lt⟩
  push Not at every
  obtain ⟨y,hy,minimal⟩ := Finset.exists_min_image (A.filter (¬ Early H x w m ·))
    (fun b => (A.filter (H.X.co · b)).card)
    (let ⟨b,hb,bad⟩ := every; ⟨b,Finset.mem_filter.mpr ⟨hb,bad⟩⟩)
  obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hy
  obtain ⟨b,u,q',k',sm,y',held,before⟩ := (arrival H ((all y).mp mem)).resolve_left bad
  obtain ⟨r,hr,rf,le⟩ := cnt.source H.ok all (by decide : 0 < 32) held
  have rel : H.X.co r y := by
    obtain ⟨wr,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    obtain ⟨_,_,_,_,_,ev⟩ := (all y).mp mem
    have wy : H.X.Writes y := by simp [Writes,acc?,ev,Op.writes]
    refine (H.ok.wf.co_total r y wr wy ⟨_,hit,covers y mem⟩ ?_).resolve_right fun back => ?_
    · rintro rfl; exact H.ok.time.2 _ _ _ rf before
    · exact H.ok.time.2 _ _ _ rf
        (Relation.TransGen.trans before (arrive_before H.ok cnt all y mem r hr back))
  have below (u v : H.E) (hu : u ∈ A) (hv : v ∈ A) (lt : H.X.co u v) :
      (A.filter (H.X.co · u)).card < (A.filter (H.X.co · v)).card := by
    apply Finset.card_lt_card
    refine ⟨?_,fun h => H.ok.wf.co_irrefl _ (Finset.mem_filter.mp
      (h (Finset.mem_filter.mpr ⟨hu,lt⟩))).2⟩
    intro a ha
    obtain ⟨ha,au⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha,H.ok.wf.co_trans a u v au lt ⟨l,covers _ ha,covers _ hv⟩⟩
  refine ⟨A.filter (H.X.co · y),?_,le.trans (below r y hr mem rel)⟩
  intro b hb
  obtain ⟨mem',lt⟩ := Finset.mem_filter.mp hb
  by_contra late
  exact (below b y mem' mem lt).not_ge (minimal _ (Finset.mem_filter.mpr ⟨mem',late⟩))

open Classical in
theorem lane_joined (ht : t.1.val = 1) {q sem v} {e : H.E}
    (ev : H.X.ev e = .own t q k
      (.acc ⟨[(S.prog.env t).meet full m],.read sem (.wait (.reached 32)) v⟩))
    (z : Fin 32) :
    ∃ u : S.Thread, ∃ b i j sm y o ins,
      u.1.val=t.1.val ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧ (S.prog.env u).lane=z ∧
      H.X.ev b = .own u (u,i) j
        (.acc ⟨[(S.prog.env t).meet full m],.rmw sm .rendezvousArrive none y⟩) ∧
      ownAt H.runs u i j 0 = some (.meet ((S.prog.env t).meet full m) o ins) := by
  rw [History.meet,ht] at ev ⊢
  let l := (some 1,Loc.meet t.2.1.val (t.2.2.val/32) full m)
  let A := (Counted.finite H.graph l).toFinset
  obtain ⟨B,joined,le⟩ := enough H (A:=A) (fun _ => by simp [A,l]) ev
  have inj : Set.InjOn H.laneOf (↑B) := by
    intro e he f hf
    exact same H (joined e he) (joined f hf)
  have univ : B.image H.laneOf = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin]
    have bound := Finset.card_le_univ (B.image H.laneOf)
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
    omega
  obtain ⟨b,hb,hz⟩ := Finset.mem_image.mp (show z ∈ B.image H.laneOf by simp [univ])
  obtain ⟨u,i,j,sm,y,o,ins,he,hu,hx,hw,offer⟩ := joined b hb
  exact ⟨u,b,i,j,sm,y,o,ins,hu,hx,hw,(H.laneOf_own he).symm.trans hz,he,offer⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.lane_joined
