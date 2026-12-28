import Kernels.FA4SplitContext.W15Lane

/-! # All early arrivals precede the source of a returned full-warp wait

The allocator can contribute twice to a rendezvous, but its second
arrival already needs a completed wait. Descending through these
dependencies reaches a prefix with 32 distinct lanes. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Exec Warp W15
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x w m : Nat}
  {z e q : H.E} {t : S.Thread}

open Classical in
private theorem early_in_prefix {A : Finset H.E}
    (cover : ∀ y, y ∈ A ↔ H.X.Arrival (some 1,.meet x w full m) y)
    (first : Early H x w m e) (hz : z∈A)
    (large : 32 ≤ (A.filter (H.X.co · z)).card+1) :
    e=z ∨ H.X.co e z := by
  let l := (some 1,Loc.meet x w full m)
  let rank (a : H.E) := (A.filter (H.X.co · a)).card
  have hit (y : H.E) (hy : y∈A) : H.X.In y l := by
    obtain ⟨_,_,_,_,_,ev⟩ := (cover _).mp hy
    simp [In,fp_own ev,Ev.fp,l] <;> rfl
  have trans {a b d : H.E} (ha : a∈A) (hd : d∈A) (ab : H.X.co a b) (bd : H.X.co b d) :
      H.X.co a d :=
    H.ok.wf.co_trans a b d ab bd ⟨_,hit _ ha,hit _ hd⟩
  have cmp {a b : H.E} (ha : a∈A) (hb : b∈A) (ab : H.X.co a b) : rank a < rank b := by
    refine Finset.card_lt_card ⟨?_,fun h =>
      H.ok.wf.co_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ha,ab⟩))).2⟩
    intro d hd
    obtain ⟨hd,back⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd,trans hd hb back ab⟩
  generalize heq : rank z = n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    let B := insert z (A.filter (H.X.co · z))
    have mem (y : H.E) (hy : y∈B) : y∈A ∧ (y=z ∨ H.X.co y z) := by
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨hz,.inl rfl⟩
      exact (Finset.mem_filter.mp hy).imp_right .inr
    by_cases all : ∀ y ∈ B, Early H x w m y
    · have many : 32 ≤ B.card := by
        have ne : z∉A.filter (H.X.co · z) := fun h =>
          H.ok.wf.co_irrefl _ (Finset.mem_filter.mp h).2
        rw [show B=insert z (A.filter (H.X.co · z)) from rfl,Finset.card_insert_of_notMem ne]
        exact large
      have inj : Set.InjOn H.laneOf (↑B) := by
        intro y hy b hb
        exact W15.same H (all _ hy) (all _ hb)
      have full : B.image H.laneOf = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_iff.mpr inj,Fintype.card_fin]
        have bound := Finset.card_le_univ (B.image H.laneOf)
        rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
        omega
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (show H.laneOf e ∈ B.image H.laneOf by simp [full])
      have same := W15.same H (all y hy) first eq
      rw [← same]
      exact (mem y hy).2
    push Not at all
    obtain ⟨y,hy,late⟩ := all
    obtain ⟨ha,prior⟩ := mem _ hy
    obtain ⟨b,_,_,_,_,_,wait,before⟩ := (W15.arrival H ((cover y).mp ha)).resolve_left late
    have cnt := counted H x w full m
    obtain ⟨r,hr,rf,cap⟩ := cnt.source H.ok cover (by decide : 0<32) wait
    have ry : H.X.co r y := by
      obtain ⟨wr,_,ir,_⟩ := H.ok.wf.rf_wf _ _ _ rf
      obtain ⟨_,_,_,_,_,ev⟩ := (cover y).mp ha
      have wy : H.X.Writes y := by simp [Writes,acc?,ev,Op.writes]
      refine (H.ok.wf.co_total r y wr wy ⟨_,ir,hit _ ha⟩ ?_).resolve_right fun back => ?_
      · rintro rfl; exact H.ok.time.2 _ _ _ rf before
      exact H.ok.time.2 _ _ _ rf (Relation.TransGen.trans before (arrive_before H.ok cnt cover _ ha _ hr back))
    have rz : H.X.co r z := prior.elim (fun eq => eq ▸ ry) (trans hr hz ry)
    have he : e∈A := by
      obtain ⟨_,_,_,_,_,_,_,ev,_⟩ := first
      exact (cover e).mpr ⟨_,_,_,_,_,ev⟩
    exact .inr ((ih _ (show rank r < n by rw [← heq]; exact cmp hr hz rz) hr cap rfl).elim
      (fun eq => eq.symm ▸ rz) (fun y => trans he hz y rz))

open Classical in
theorem warp_order {r k v}
    (first : Early H x w m e)
    (wait : H.X.ev q = .own t r k
      (.acc ⟨[(some 1,.meet x w full m)],.read (.strong .acquire .cta) (.wait (.reached 32)) v⟩))
    (strong : H.X.MorallyStrong e q) (rel : H.X.rel e) :
    H.X.Sync e q := by
  let l := (some 1,Loc.meet x w full m)
  let A := (Counted.finite H.graph l).toFinset
  have cover : ∀ y, y∈A ↔ H.X.Arrival l y := by simp [A]
  have cnt := counted H x w full m
  obtain ⟨z,hz,hrf,large⟩ := cnt.source H.ok cover (by decide : 0<32) wait
  have co := early_in_prefix cover first hz large
  obtain ⟨_,_,_,_,_,_,_,ev,_⟩ := first
  have he := (cover e).mpr ⟨_,_,_,_,_,ev⟩
  have hfp : H.X.CountedFp [l] A := Exec.CountedFp.of_word H.ok
    (fun w hw hl => (cnt.writes hw hl).imp_right (cover w).mpr) fun a ha => by
      obtain ⟨_,_,_,_,u,h⟩ := (cover a).mp ha
      exact ⟨_,_,_,_,_,u,h,rfl,fun v => by cases v <;> simp [Upd.eval]⟩
  have hz' : H.X.AtomicWith z q := by
    obtain ⟨_,_,_,_,_,ev'⟩ := (cover z).mp hz
    exact Exec.AtomicWith.of_obj ev' wait rfl rfl
  have hne : e ≠ q := by rintro rfl; rw [ev] at wait; cases wait
  have hop : H.X.ReadsFrom z q ∧ H.X.AtomicWith z q :=
    ⟨.of_lone hrf fun _ => cnt.one (H.ok.wf.rf_wf _ _ _ hrf).2.2.2,hz'⟩
  have obs : Relation.TransGen (fun a b => H.X.ReadsFrom a b ∧ H.X.AtomicWith a b) e q := by
    rcases co with rfl|co
    · exact .single hop
    exact .tail (hfp.chain H.ok e he z hz co) hop
  exact Exec.Sync.of_obs (.inr ⟨obs,strong⟩) rel (Exec.heads_own wait rfl (by simp [Op.query]))
    (by rw [acq,acc?,wait] <;> rfl) strong hne

end Lachesis.FA4SplitContext.Soft.Order
