import Proofs.Snapshot.Fp4Gemm.StallRoom

/-! # The hand-over byte in a stall

What stands after a wait is done only if the wait returned: a write waited for all its record has before it
(`Halt.kept`). So the pair's byte is set only after the even CTA's grant, and emptied only after the odd CTA's lane found it set. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t t' : Thread ℓ} {i j k st m n : Nat} {e : {e // C.D e}}

/-- **In a stall a strong write waited for all its record has before it.** -/
theorem Halt.kept (H : Halt C v live wins) : Kept v := by
  intro e t i k x ev wr st k' j' y lt occ
  obtain ⟨a,ha⟩ := C.total (.own t i k' j') (by simp [Prog.evAt,occ])
  have eva := Prog.ev_own C.index.atName ha occ
  exact ⟨⟨a,C.events.before C.stuck a e.1 e.2 (C.index.part.events.order eva (C.restricted.own_iff.mp ev) (.inr ⟨rfl,lt⟩))⟩,
    by rw [H.named]; exact ha⟩

/-- A kept event follows every access its thread has before it. -/
theorem returned (H : Halt C v live wins) {fp : List Loc} {o : Op Empty .thread} {x : Access Loc Empty .thread}
    (ev : C.H.ev e = .own t (t,j) st (.acc ⟨fp,o⟩))
    (before : k < j ∨ k = j ∧ m < st) (at_ : ownAt C.runs t k m n = some (.acc x)) :
    ∃ q : {e // C.D e}, v.name q = .own t k m n ∧ C.H.ev q = .own t (t,k) m (.acc x) := by
  classical
  obtain ⟨b,hb⟩ := C.total (.own t k m n) (by simp [Prog.evAt,at_])
  have evb := Prog.ev_own C.index.atName hb at_
  exact ⟨⟨b,C.events.before C.stuck b e.1 e.2 (C.index.part.events.order evb (C.restricted.own_iff.mp ev) before)⟩,
    by rw [H.named]; exact hb,C.restricted.own evb⟩

/-- What follows a stopped wait and needs its return is not kept. -/
theorem withheld (H : Halt C v live wins) {b : C.E} {t : Thread ℓ} {m : Nat} {x : Access Loc Empty .thread} (pause : C.X.WaitsAt C.D b)
    (pos : C.name b = .own t k m n) (at_ : ownAt C.runs t k m n = some (.acc x)) {e : {e // C.D e}}
    {fp : List Loc} {o : Op Empty .thread} (ev : C.H.ev e = .own t (t,j) st (.acc ⟨fp,o⟩)) (before : k < j ∨ k = j ∧ m < st) : False := by
  obtain ⟨q,posq,_⟩ := returned H ev before at_
  rw [H.named] at posq
  exact pause.1 (C.index.inj (posq.trans pos.symm) ▸ q.2)

include v in
/-- A stopped wait on the byte does not answer on its last write. -/
theorem hand_refused {b : C.E} {rk : Thread ℓ × Nat} {c x : Nat} {op : Cmp} {y : Val} (pause : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t rk st (.acc ⟨[.hand c],.read (.strong .relaxed .cluster) (.wait (.cmp op 8 false 0 false)) y⟩))
    (wr : C.H.Writes e) (fp : C.H.fp e = [.hand c]) (val : C.H.wv e = .num x) (small : x < 256)
    (last : ∀ w, C.H.Writes w → C.H.In w (.hand c) → ¬C.H.co e w) : op.on 8 false x 0 = false := by
  have stuck := C.denied b pause
  have none : C.X.grant? b = none := by simp [Exec.grant?,ev]
  rw [Exec.Blocked,none] at stuck
  obtain ⟨_,z,ret,fail⟩ := stuck
  have fpb : C.X.fp b = [.hand c] := by rw [Exec.fp,ev]; rfl
  have inE : C.H.In e (.hand c) := by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl
  have src := (⟨by rw [Exec.In,fpb]; exact List.mem_singleton.2 rfl,wr,inE,last⟩ :
    C.X.In b (.hand c) ∧ C.H.Writes e ∧ C.H.In e (.hand c) ∧ ∀ w', C.H.Writes w' → C.H.In w' (.hand c) → ¬C.H.co e w')
  rw [fpb] at ret
  have value : z = .num x := by
    rcases ret with ⟨obj,w,l,⟨hb,hw,hl,top⟩,rfl⟩|⟨⟨n,rfl,bound⟩,parts⟩
    · rw [Exec.In,fpb,List.mem_singleton] at hb
      subst hb
      have : w = e := by
        by_contra ne
        rcases C.admitted.wf.co_total w e hw wr ⟨_,hl,inE⟩ ne with co|co
        · exact top e wr inE co
        exact last w hw hl co
      rw [this,val] at obj
      cases obj
    have part := (parts e _ src).2 0 0 (bits x 0 8) rfl (by rw [fp]; rfl) (by rw [val,v.index.part.events.space]; rfl)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,v.index.part.events.space] at bound
    have bound : n < 256 := bound
    rw [v.index.part.events.space] at part
    have : bits n 0 8 = bits x 0 8 := Option.some.inj part
    simp only [bits] at this
    congr 1
    omega
  subst value
  simpa [Exec.acc?,ev,Op.mapR,Op.withVal,Op.answers,Cond.eval_cmp] using fail

/-- Who found the byte set read the leader's 1. -/
theorem found_set (H : Halt C v live wins) (T : Tale v live wins) {rk : Thread ℓ × Nat} {z₀ : Nat} {y : Val}
    (ev : C.H.ev e = .own t rk st (.acc ⟨[.hand (2*z₀)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩)) :
    ∃ w t' m b r, C.H.rf w (.hand (2*z₀)) e ∧ t'.2.val = 0 ∧ pair t' = z₀ ∧ rank t' = 0 ∧ Row T t' grantAt m r ∧ v.name w = .own t' m 6 0 ∧
      C.H.ev w = .own t' (t',m) 6 (.acc ⟨[.hand (2*z₀)],.write (.strong .relaxed .cluster) (b+1)⟩) := by
  have reads : C.H.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fp : C.H.fp e = [.hand (2*z₀)] := by rw [Exec.fp,ev]; rfl
  obtain ⟨w,rf⟩ := C.admitted.wf.rf_total e (.hand (2*z₀)) reads (by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl)
  obtain ⟨wr,_,atW,_⟩ := C.admitted.wf.rf_wf _ _ _ rf
  have ans := C.admitted.waitsSatisfied e _ (by rw [Exec.acc?,ev]; rfl) rfl
  have val : C.H.rv e = y := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  have never (zero : C.H.wv w = .num 0) (fpw : C.H.fp w = [.hand (2*z₀)]) : False := by
    obtain rfl := val.symm.trans (hand_value v rf fp fpw zero (by decide))
    simp [Op.answers,Op.mapR,Cond.eval_cmp,Cmp.on,Cmp.test] at ans
  by_cases init : C.H.IsInit w
  · obtain ⟨fpw,_,zero⟩ := hand_init v init atW
    exact (never zero fpw).elim
  cases H.change T (.inr ⟨_,rfl⟩) wr init atW with
  | gives lane home even R name evw => exact ⟨w,_,_,_,_,rf,lane,by omega,even,R,name,evw⟩
  | takes _ _ _ _ _ evw => exact (never (by simp [Exec.wv,Exec.acc?,evw,Op.mapR]) (by rw [Exec.fp,evw]; rfl)).elim

/-- A write no other follows in coherence, from the two there are. -/
theorem hand_last {c : Nat} {w : {e // C.D e}} (inW : C.H.In w (.hand c)) (wr : C.H.Writes w)
    (rest : ∀ e, C.H.Writes e → ¬C.H.IsInit e → C.H.In e (.hand c) → e = w ∨ ¬C.H.co w e)
    (fresh : C.H.IsInit w → ∀ e, C.H.Writes e → C.H.In e (.hand c) → C.H.IsInit e) :
    ∀ e, C.H.Writes e → C.H.In e (.hand c) → ¬C.H.co w e := by
  intro e we inE co
  have irr := C.admitted.wf.co_irrefl
  by_cases init : C.H.IsInit e
  · have ne : e ≠ w := fun eq => irr _ (eq ▸ co)
    have := C.admitted.wf.co_init e w init wr ⟨_,inE,inW⟩ ne
    exact irr _ (C.admitted.wf.co_trans _ _ _ this co ⟨_,inE,inE⟩)
  rcases rest e we init inE with rfl|no
  · exact irr _ co
  exact no co

include v in
/-- What a write of the byte says to a stopped wait, when none follows it. -/
theorem hand_answer {b : C.E} {rk rk' : Thread ℓ × Nat} {c x : Nat} {op : Cmp} {y : Val} (pause : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t rk st (.acc ⟨[.hand c],.read (.strong .relaxed .cluster) (.wait (.cmp op 8 false 0 false)) y⟩))
    (set : C.H.ev e = .own t' rk' k (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) x⟩)) (small : x < 256)
    (rest : ∀ e', C.H.Writes e' → ¬C.H.IsInit e' → C.H.In e' (.hand c) → e' = e ∨ ¬C.H.co e e') : op.on 8 false x 0 = false := by
  have wr : C.H.Writes e := by rw [Exec.Writes,Exec.acc?,set]; rfl
  refine hand_refused (v := v) pause ev wr (by rw [Exec.fp,set]; rfl) (by simp [Exec.wv,Exec.acc?,set,Op.mapR]) small
    (hand_last (by rw [Exec.In,Exec.fp,set]; exact List.mem_singleton.2 rfl) wr rest fun init => ?_)
  obtain ⟨_,_,hi⟩ := init; rw [set] at hi; cases hi

/-- Events of the pair on its byte are kept in coherence by their thread's order. -/
theorem hand_order (H : Halt C v live wins) {t t' : Thread ℓ} {k j' s₁ s₂ s₃ c : Nat} {w q e : {e // C.D e}} {n n' : Nat} {y : Val} {z : Use .thread}
    (near : pair t = pair t')
    (hw : C.H.ev w = .own t' (t',j') s₁ (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) n⟩))
    (hq : C.H.ev q = .own t (t,k) s₂ (.acc ⟨[.hand c],.read (.strong .relaxed .cluster) z y⟩))
    (he : C.H.ev e = .own t (t,k) s₃ (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) n'⟩))
    (rf : C.H.rf w (.hand c) q) (lt : s₂ < s₃) : ¬C.H.co e w := by
  intro co
  have here : ℓ.clusters.clu t.1 = ℓ.clusters.clu t.1 := rfl
  have there : ℓ.clusters.clu t'.1 = ℓ.clusters.clu t.1 := H.host.same_clu.mpr near.symm
  let t₀ := t
  let S : Set {e // C.D e} := {e | ∃ t : Thread ℓ, ∃ rk k, ∃ o : Op Empty .thread, C.H.ev e = .own t rk k (.acc ⟨[.hand c],o⟩) ∧
    o.scope? = some .cluster ∧ ℓ.clusters.clu t.1 = ℓ.clusters.clu t₀.1}
  have strong {a b : {e // C.D e}} (ha : a ∈ S) (hb : b ∈ S) : C.H.AtomicWith a b := by
    obtain ⟨t₁,r₁,k₁,o₁,e₁,c₁,i₁⟩ := ha
    obtain ⟨t₂,r₂,k₂,o₂,e₂,c₂,i₂⟩ := hb
    have group : C.H.cluOf a = C.H.cluOf b := by
      have ⟨_,_,_,_,_,_,clu,_⟩ := v.index.part.events
      rw [Exec.cluOf,Exec.cluOf,v.index.part.events.own_cta e₁,v.index.part.events.own_cta e₂,clu]
      exact i₁.trans i₂.symm
    have scope {a : {e // C.D e}} {t r k} {o : Op Empty .thread} (e : C.H.ev a = .own t r k (.acc ⟨[.hand c],o⟩)) (c' : o.scope? = some .cluster) :
        C.H.scope? a = some .cluster := by
      rw [Exec.scope?,Exec.acc?,e]
      cases o with
      | read s _ _ | write s _ | rmw s _ _ _ => cases s <;> exact c'
      | nc | fresh => cases c'
    refine (Exec.MorallyStrong.of_acc e₁ e₂ (.inr ⟨?_,?_⟩)).atomic
    · simp only [Exec.ScopeIncludes,scope e₁ c₁]; exact group
    simp only [Exec.ScopeIncludes,scope e₂ c₂]; exact group.symm
  have sW : w ∈ S := ⟨_,_,_,_,hw,rfl,there⟩
  have sQ : q ∈ S := ⟨_,_,_,_,hq,rfl,here⟩
  have sE : e ∈ S := ⟨_,_,_,_,he,rfl,here⟩
  refine C.admitted.scPerLoc S (fun a b => strong a.2 b.2) ⟨q,sQ⟩ ?_
  have one : C.H.po q e := v.index.part.events.order hq he (.inr ⟨rfl,lt⟩)
  exact Relation.TransGen.trans (Relation.TransGen.trans
    (Relation.TransGen.single (a := (⟨q,sQ⟩ : S)) (b := ⟨e,sE⟩) (.inl one))
    (Relation.TransGen.single (b := ⟨w,sW⟩) (.inr (.inr (.inl co)))))
    (Relation.TransGen.single (.inr (.inl ⟨_,rf⟩)))

end Lachesis.Fp4
