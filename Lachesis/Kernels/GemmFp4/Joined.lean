import Kernels.GemmFp4.PhaseLife
import Kernels.GemmFp4.Did
import Kernels.GemmFp4.RingOrders

/-! # The last paired handshake establishes both blocks are still alive

Warp 0 crosses a full release fence once the pair's allocation is behind it, and arrives, relaxed, before the free: what comes before
that fence comes before the other CTA leaves. -/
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


open Flow (Took)

theorem farewell_made (w0 : kind t = 0) {q : Nat} (hq : q = 884 ∨ q = 885) :
    Made t (wins ℓ t) (farewell t q) :=
  (made_iff (show q ∈ control by rcases hq with rfl | rfl <;> decide)).mpr (.inr (.inr ⟨rfl,by
    change (role t (wins ℓ t)).inTail q = true
    rcases hq with rfl | rfl <;> simp [Role.inTail,role,w0]⟩))

include a h hr hx ad done
theorem peer_closes (w0 : kind t = 0) :
    ∃ (m : Nat) (c : Slot), ∃ g x f, (tape t (wins ℓ t))[m]? = some c ∧ c.spot = heading 649 ∧
      X.ev g = .own t (t,m) 0 x ∧ X.tcgen05 g = false ∧ X.IsExit f ∧ X.ctaOf f = other t ∧ X.BasePath g f := by
  obtain ⟨nm,one,cover,key,_,_,clu,_⟩ := id hx
  have rl := rank_lt t
  have hu : other t < 2 * crowd ℓ := by have := h.pair_lt t; unfold other; omega
  obtain ⟨s,cta,ls⟩ := lane h hu (l := 0) (by decide)
  have k0 : kind s = 0 := by unfold kind; rw [ls]; rfl
  have real : Word.Real ℓ (.paired (other t)) := hu
  have near : pair t = other t / 2 ∧ rank t = 1 - other t % 2 := by unfold other; omega
  have tid : t.2.val < 32 := by unfold kind at w0; split_ifs at w0 <;> omega
  obtain ⟨n,d,r',s',v,past,at_,active,dp,row,_,took⟩ := complete_call a h hr hx ad done
    (farewell_made k0 (.inr rfl))
  change Took _ _ (wait .acquire .cluster 850 (place (rank s) paired) 0) _ _ at took
  obtain ⟨_,y,shape⟩ := wait_steps (h.mbar (t := s) .own (by decide) (by decide)) took
  rw [cta] at shape
  obtain ⟨q,ev⟩ := hx.own_event (t:=s) (i:=n) (k:=1) (j:=0)
    (x := .acc ⟨(Word.paired (other t)).fp,.read (.strong .acquire .cluster) (.wait (.parity false)) y⟩)
    (by rw [ownAt,row,Option.bind_some,shape];rfl)
  have wait : (ledger (fun t => (runs t).length) X nm).wait (.paired (other t)) 1 q :=
    ⟨real,s,n,d,past.le,at_,active,⟨k0,cta,rfl,dp⟩,.acquire,.cluster,y,ev⟩
  obtain ⟨m,c,r,z,_,prior,slot,act,cp,hit,_,run⟩ := complete_call a h hr hx ad done
    (farewell_made w0 (.inl rfl))
  obtain ⟨i,_,less,D⟩ := (⟨hit,⟨c,slot,act,cp⟩,_,_,run⟩ : Did runs t (farewell t 884) m r).prior a h hr hx ad
    (p' := heading 649) ((made_iff (by decide : 649 ∈ control)).mpr (.inl ⟨rfl,by simp [Role.inHead,heading,role,w0]⟩)) (by earlier)
  obtain ⟨k,hk⟩ := D.fence hx (c := .thread .release .cluster) fun _ => rfl
  change Took _ _ (.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 849
    (.imm (place (1 - rank t) paired)) (.imm 1) (.imm 0)) _ _ at run
  obtain ⟨x,rfl⟩ := arrival_record (h.mbar (t := t) (.pair _ (by omega)) (by decide) (by decide)) (by decide) run
  have own : ownAt runs t m 0 0 = some (.acc ⟨(Word.paired (other t)).fp,
      .rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 0) (some .ret) x⟩) := by rw [ownAt,hit]; rfl
  obtain ⟨g,ng⟩ := cover (.own t m 0 0) (by simp [Prog.evAt,own])
  have ea := Prog.ev_own key ng own
  have arr : (ledger (fun t => (runs t).length) X nm).arr (.paired (other t)) 0 t.2.val g :=
    ⟨real,(0,t.2.val),by simp [due,tid],rfl,t,m,c,.own 0 0,prior.le,slot,act,
      ⟨rfl,near.1,near.2,rfl,cp,rfl⟩,ng⟩
  have group : X.cluOf g = X.cluOf q := by
    rw [cluOf,cluOf,hx.own_cta ea,hx.own_cta ev,clu]
    exact h.clu_same (show pair t = pair s by rw [near.1,← cta];rfl)
  have wide : X.cluOf k = X.cluOf q := by rw [← group,cluOf,cluOf,hx.own_cta hk,hx.own_cta ea]
  have sync := arrive_passed ea ev group (saw a h hr hx ad key one arr wait Nat.one_pos).2 hk (by rw [Exec.rel,hk]; rfl)
    (hx.upTo.order hk ea (.inl less)) (by rw [ScopeIncludes,scope?,hk]; exact wide) (by rw [ScopeIncludes,scope?,acc?,ev]; exact wide.symm)
  obtain ⟨f,n',he,home,po⟩ := exits a h hr hx ad done at_ active (by rw [dp]; exact (by decide : 885 ≠ 890)) ev
  obtain ⟨c',slot',_,cp'⟩ := D.slot
  exact ⟨i,c',k,_,f,slot',cp',hk,by rw [Exec.tcgen05,hk],⟨_,_,_,he⟩,home.trans cta,
    (sync.base (by rintro ⟨_,_,_,_,no⟩; cases hk.symm.trans no) (not_restrictedFence_acc ev)).trans
      (CausalPo.ordinary po (by rw [Exec.tcgen05,ev]) (by rw [Exec.tcgen05,he])).base⟩

theorem joined (w0 : kind t = 0) {k : Nat} {x : Ev Loc}
    (slot : (tape t (wins ℓ t))[m]? = some c) (site : c.spot = grantAt)
    (ev : X.ev e = .own t (t,m) k x) (plain : X.tcgen05 e = false ∨ X.allocator e)
    (near : u / 2 = pair t) (far : X.originCta e ≠ u) : X.InLifetime u e := by
  obtain ⟨o,th,cta,path⟩ := starts_after a h hr hx ad slot (by rw [site];earlier) ev (.inl rfl) near
  refine ⟨⟨o,th,cta,.inr path⟩,?_⟩
  obtain ⟨n,d,g,y,f,at_,dp,hg,ord,exit,home,last⟩ := peer_closes a h hr hx ad done w0
  have eq : other t = u := by rw [origin_own hx ev] at far; change t.1.val ≠ u at far; have := rank_lt t; have := own_eq t; unfold other; omega
  have lt : c.spot < d.spot := by rw [site,dp]; earlier
  have po := hx.upTo.order ev hg (.inl ((sorted_index (tape_sorted _ _) slot at_).1.mp lt))
  refine ⟨f,exit,home.trans eq,.inl ?_⟩
  rcases plain with reg|tc
  · exact BasePath.reach ((CausalPo.ordinary po reg ord).base.trans last)
  · exact (BaseCause.of_allocator po tc).path last

end Lachesis.GemmFp4
