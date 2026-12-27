import Kernels.DeepSeekRouter.Increments

/-! # Counter cardinalities from the packed table -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec Classical

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {r p i : Nat} {a : H.E} {expert : Nat → Nat} (D : Watch H)

noncomputable def ticket (i : Nat) :=
  if hi : i < 2048 then
    let ex := (H.cluster_slot hi).exists
    (D.view ex.choose ex.choose_spec.1).d.ticket
  else 0

theorem own_ticket (ht : t.1.val = 1) :
    D.ticket (slot t) = (D.view t ht).d.ticket := by
  have hi : slot t < 2048 := by have := limits H ht; unfold slot; omega
  rw [ticket,dite_eq_left hi]
  let ex := (H.cluster_slot hi).exists
  have eq : ex.choose = t := (H.cluster_slot hi).unique ex.choose_spec ⟨ht,rfl⟩
  exact congrArg (fun u : {u : S.Thread // u.1.val = 1} => (D.view u.val u.property).d.ticket)
    (show (⟨ex.choose,ex.choose_spec.1⟩ : {u : S.Thread // u.1.val = 1}) = ⟨t,ht⟩ from Subtype.ext eq)

structure Tallied (expert : Nat → Nat) : Prop where
  pub : D.Published
  id : ∀ t ht, slot t < 8*rows A.ℓ → (D.view t ht).d.high.bits = expert (slot t)

namespace Tallied
variable {D : Watch H} (C : D.Tallied expert)
include C

theorem image (r : Nat) (hp : p < 256) :
    (D.adds r p).image (index H) = bucket A.ℓ expert r p := by
  ext i
  rw [Finset.mem_image,mem_bucket]
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨t,ht,live,_,rfl,rfl,ev⟩ := D.mem_adds.mp h
    have h := limits H ht
    rw [show index H a = slot t by simp [index,thOf,ev]]
    exact ⟨live,by unfold slot; omega,(C.id _ _ live).symm⟩
  rintro ⟨hi,rfl,rfl⟩
  have := H.contract.tokens
  obtain ⟨t,⟨ht,s⟩,_⟩ := H.cluster_slot (show i < 2048 by omega)
  change slot t = i at s
  subst i
  have h := limits H ht
  rw [show slot t / 256 = rank t by unfold slot; omega,← C.id t ht hi]
  exact D.add_at C.pub ht hi (by rwa [C.id t ht hi])

theorem card (r : Nat) (hp : p < 256) :
    (D.adds r p).card = (bucket A.ℓ expert r p).card := by
  rw [← C.image r hp]
  exact (Finset.card_image_iff.mpr (fun _ ha _ hb => D.distinct ha hb)).symm

theorem source (hr : r < 8) (hp : p < 256) (hi : i ∈ bucket A.ℓ expert r p) :
    ∃ a ∈ D.adds r p, index H a = i ∧
      D.ticket i = ((D.adds r p).filter (H.X.co · a)).card := by
  rw [← C.image r hp] at hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨a,ha,rfl,?_⟩
  obtain ⟨z,hz⟩ := D.reset_exists C.pub hr hp
  have rv := ((D.counter hz).value H.ok ha).1
  have lt := CountedFp.card_lt H.ok ha
  rw [C.card r hp] at lt
  have sz : (bucket A.ℓ expert r p).card ≤ 8 * rows A.ℓ := by
    unfold bucket
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have := H.contract.tokens
  have fits : ((D.adds r p).filter (H.X.co · a)).card < 2^32 := by omega
  rw [Nat.mod_eq_of_lt fits] at rv
  obtain ⟨t,ht,_,valid,_,_,ev⟩ := D.mem_adds.mp ha
  have prior : H.X.rv a = (D.view t ht).d.prior := by rw [Exec.rv,acc?,ev]; rfl
  rw [show index H a = slot t by simp [index,thOf,ev],D.own_ticket ht,Contribution.ticket,
    ite_eq_left valid,← prior,rv,Val.loaded]
  exact Nat.mod_eq_of_lt fits

theorem tickets : Tickets A.ℓ expert D.ticket := by
  constructor
  · intro i hi hp
    have := H.contract.tokens
    obtain ⟨a,ha,_,eq⟩ := C.source (r:=i/256) (by omega) hp (mem_bucket.mpr ⟨hi,rfl,rfl⟩)
    rw [eq,← C.card _ hp]
    exact CountedFp.card_lt H.ok ha
  intro r hr p hp i hi j hj eq
  obtain ⟨a,ha,rfl,ea⟩ := C.source hr hp hi
  obtain ⟨b,hb,rfl,eb⟩ := C.source hr hp hj
  obtain ⟨z,hz⟩ := D.reset_exists C.pub hr hp
  exact congrArg (index H) (CountedOver.card_inj H.ok ((D.counter hz).counted H.ok)
    ha hb (ea.symm.trans (eq.trans eb)))

end Tallied
end Lachesis.Router.Cluster.Watch
