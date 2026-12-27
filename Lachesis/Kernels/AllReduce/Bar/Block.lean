import Kernels.AllReduce.Bar.Here

/-! # A block's participants and the single arrival stage -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread)

theorem cta_location : H.X.cta t = (t.1.val,t.2.1.val) := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := H.graph
  rw [hc]
  rfl

theorem bar_weight (ht : 8 ≤ t.1.val%16) (U : Finset S.Thread)
    (hU : ∀ u, u ∈ U ↔ H.X.cta u = (t.1.val,t.2.1.val)) :
    ∑ _u ∈ U, (1 : Nat) = 896 := by
  have block := (H.contract.norming t.1 ht).2.2.2.1
  have nt : S.launches[t.1].ℓ.nthreads = 896 := by rw [KLaunch.nthreads,block]; rfl
  let into := fun v : Fin S.launches[t.1].ℓ.nthreads => (⟨t.1,t.2.1,v⟩ : S.Thread)
  have inj : Function.Injective into := fun _ _ he =>
    Fin.ext (congrArg (fun u : S.Thread => u.2.2.val) he)
  have eq : U = Finset.univ.image into := by
    ext u
    simp only [hU,Finset.mem_univ,true_and,Finset.mem_image,H.cta_location]
    constructor
    · intro he
      obtain ⟨hk,hb⟩ := Prod.mk.inj he
      let v : Fin S.launches[t.1].ℓ.nthreads :=
        ⟨_,(H.norm_dims u (hk.symm ▸ ht)).2.trans_eq nt.symm⟩
      exact ⟨v,thread_ext (t:=into v) hk.symm hb.symm rfl⟩
    · rintro ⟨u,rfl⟩
      rfl
  rw [eq,Finset.sum_const,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,nt]
  rfl

theorem bar_initial {w : H.E} {n : Fin 16} (hi : H.X.IsInit w)
    (hl : H.X.In w (some t.1.val,.bar t.2.1.val n)) :
    H.X.wv w = .bar ⟨[],0,(0,none),0⟩ := by
  obtain ⟨l,v,he⟩ := hi
  simp only [In,fp,he,List.mem_singleton] at hl
  subst l
  simp only [wv,he,H.graph.initial_value he]
  exact Launches.init_word t.1 (l := .bar t.2.1.val n) nofun

variable {H : History S C} {t : S.Thread}

theorem Prefix.same_arrival (P : H.Prefix t) (aligned : P.Aligned)
    {b : CtaBar} {i} {v : Told} {a a' : H.E} {x x'}
    (rec : P.recd i = Norm.barrier (S:=S) t b.meeting v)
    (ha : H.X.ev a = .own t (t,i) 2 x) (ha' : H.X.ev a' = .own t (t,i) 2 x') :
    a = a' := by
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have one {e y} (he : H.X.ev e = .own t (t,i) 2 y) : name e = .own t i 2 0 := by
    obtain ⟨n,j,eq,hname,h⟩ := Prog.own_name valid he
    obtain rfl : i = n := (Prod.mk.inj eq).2
    rw [ownAt,P.agree _ (P.seen aligned he),rec,Option.bind_some] at h
    rwa [b.single h] at hname
  exact inj ((one ha).trans (one ha').symm)

end Lachesis.AllReduce.History
