import Proofs.Snapshot.Fp8Gemm.Grant.Address
import Proofs.Snapshot.Fp8Gemm.Source

/-! # The grant carried to both CTAs

The even CTA's lane takes both CTAs' columns. Its own later instructions follow the grant, and so do those of the odd
CTA's performing lane, which has read the base that the grant's step handed over. -/
namespace Lachesis.Gemm.Grant
open Front Project Flow Prog

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t s : Thread ℓ} {j k : Nat} {r : StepOut Loc} {e g : E}

variable (W : Whole v)
include W

/-- A 1 in a hand-over byte is the even CTA's, written in its allocation. -/
theorem wrote_one {u : Nat} (wr : G.Writes e) (init : ¬G.IsInit e) (at_ : G.In e (.hand u)) (one : G.wv e ≠ .num 0) :
    ∃ t k, t.1.val = u ∧ ℓ.clusters.rank t.1 % 2 = 0 ∧ t.2.val = 0 ∧ ((v.run t).st k).pc = 813 ∧ ((v.run t).st (k+1)).pc = 814 ∧
      k < (runs t).length ∧ G.ev e = .own t (t,k) 6 (.acc ⟨[.hand u],.write (.strong .relaxed .cluster) 1⟩) := by
  obtain ⟨t,k,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ init
  obtain ⟨o,site,which,run⟩ := located v (l := .hand u) rfl row hit
  have no := Tensor.handed hit run
  have pc : ((v.run t).st k).pc = 813 := by cases which <;> first | contradiction | assumption
  obtain ⟨st,x,zero,_,ev,mem,stage,next,live⟩ := allocated v W row pc pos at_ (by simp)
  cases stage with
  | give even is =>
    obtain rfl := List.mem_singleton.mp is
    simp [Ev.fp] at mem; subst mem
    exact ⟨t,k,rfl,even,zero,pc,next,live,ev⟩
  | free _ is =>
    obtain rfl := List.mem_singleton.mp is
    exact (one (by simp [Exec.wv,Exec.acc?,ev,Op.mapR])).elim
  | look _ is | ask _ is =>
    obtain rfl := List.mem_singleton.mp is; simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at wr
  | own _ is | peer _ is | take _ is | save _ is | keep _ is =>
    obtain rfl := List.mem_singleton.mp is; simp [Ev.fp,Gemm.bytes,Project.Dynamic.bytes] at mem

omit W in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem opened : Interval.check ⟨814,1081,[]⟩ program.body := by by_reduction

variable (O : Opened v)
include O

/-- **The allocation behind a performing lane**: whichever CTA a performing lane is in, once past its allocation it
follows every step of the pair's one grant. -/
theorem granter {t' : Thread ℓ} (zero' : t'.2.val = 0) (lj : j < (runs t').length) (lo : 813 < ((v.run t').st j).pc)
    (hi : ((v.run t').st j).pc ≤ 1081) : ∃ t k, t.2.val = 0 ∧ ℓ.clusters.rank t.1 % 2 = 0 ∧ (t'.1 = t.1 ∨ t'.1.val = mate ℓ t.1) ∧
      ((v.run t).st k).pc = 813 ∧ ((v.run t).st (k+1)).pc = 814 ∧ k < (runs t).length ∧
      ∀ {g e : E} {y : Val} {x : Ev Loc} {st sg : Nat} {fp : List Loc} {bl : Option (Use .thread)},
        G.ev g = .own t (t,k) sg (.acc ⟨fp,.rmw .weak (.alloc 0 16) bl y⟩) → sg < 6 → G.ev e = .own t' (t',j) st x → G.BaseCause g e := by
  obtain ⟨m,lm,at_,_,_⟩ := Interval.source (v.run t') opened (by rw [v.start]; rfl) lj.le lo hi
  have row := List.getElem?_eq_getElem (lm.trans lj)
  obtain ⟨good,fine⟩ := O t' m _ row (by rw [at_]; rfl)
  rcases clean v W row (run_grant v row at_ good) at_ with ⟨_,bad⟩|⟨mt,mid,w,given,eq,next⟩
  · have := fine (by omega)
    rw [bad] at this; cases this
  rw [zero',ite_eq_left (by rfl)] at given
  cases given with
  | even lead =>
    refine ⟨t',m,zero',lead,.inl rfl,at_,by rw [next]; change ((v.run t').st m).pc+1 = _; rw [at_],lm.trans lj,fun hg _ hs => ?_⟩
    exact .of_allocator (v.index.part.events.order hg hs (.inl lm)) (by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,hg])
  | @odd z odd =>
    have occ : ownAt runs t' m 2 0 = some (.acc ⟨[.hand (mate ℓ t'.1)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num 1)⟩) := by
      rw [ownAt,row,eq]; rfl
    obtain ⟨q,pos⟩ := W t' m at_ occ
    have hq := v.index.own pos row (by simpa [ownAt,row] using occ)
    have reads : G.Reads q := by rw [Exec.Reads,Exec.acc?,hq]; rfl
    have fp : G.fp q = [.hand (mate ℓ t'.1)] := by rw [Exec.fp,hq]; rfl
    obtain ⟨p,rf⟩ := v.admitted.wf.rf_total q (.hand (mate ℓ t'.1)) reads (by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl)
    obtain ⟨wr,_,atP,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
    have val : G.rv q = .num 1 := by simp [Exec.rv,Exec.acc?,hq,Op.mapR,Op.rv?]
    have seen : ∀ x : Nat, (G.fp p) = [.hand (mate ℓ t'.1)] → G.wv p = .num x → x % 256 = 1 := by
      intro x fpP wv
      have ret := v.admitted.wf.rv_wf q reads
      rw [fp,val] at ret
      rcases ret with ⟨bad,_⟩|⟨_,parts⟩
      · cases bad
      have part := (parts p _ rf).2 0 0 (bits x 0 8) rfl (by rw [fpP]; rfl) (by
        rw [wv,v.index.part.events.space]; rfl)
      rw [v.index.part.events.space] at part
      have : bits 1 0 8 = bits x 0 8 := Option.some.inj part
      simp only [bits] at this
      omega
    have init : ¬G.IsInit p := by
      rintro ⟨l,z,hw⟩
      obtain rfl : l = .hand (mate ℓ t'.1) := by simpa [Exec.In,Exec.fp,hw,eq_comm] using atP
      have zeroV : z = .num 0 := by
        obtain ⟨y,hy⟩ := v.index.part.initial (.hand (mate ℓ t'.1))
        obtain rfl := v.index.part.events.init_unique hw hy
        exact (Event.init.inj (hw.symm.trans hy)).2
      have := seen 0 (by rw [Exec.fp,hw]) (by rw [Exec.wv,hw,zeroV])
      omega
    have one : G.wv p ≠ .num 0 := by
      intro wv
      obtain ⟨_,_,_,_,ev,_⟩ := hand_writes v W wr init atP
      have := seen 0 (by rw [Exec.fp,ev]; rfl) wv
      omega
    obtain ⟨t'',k'',cta,_,z'',pc'',go,live'',hp⟩ := wrote_one v W wr init atP one
    refine ⟨t'',k'',z'',?_,.inr ?_,pc'',go,live'',fun hg early hs => ?_⟩
    · rw [cta,(mate_spec h t'.1.isLt).2.2.2,odd]
    · rw [cta]; exact (mate_spec h t'.1.isLt).2.2.1.symm
    refine Exec.Joins.reach ⟨by simp [Exec.upd?,Exec.acc?,hg,Op.mapR],q,
      v.index.part.events.order hq hs (.inl lm),p,⟨⟨_,rf⟩,?_⟩,_,_,_,_,_,_,hg,hp,early⟩
    have group : G.cluOf p = G.cluOf q := by
      have ⟨_,_,_,_,_,_,clu,_⟩ := v.index.part.events
      rw [Exec.cluOf,Exec.cluOf,v.index.part.events.own_cta hp,v.index.part.events.own_cta hq,clu]
      change ℓ.clusters.clu t''.1.val = ℓ.clusters.clu t'.1.val
      rw [cta]
      have hr := h.rank_lt t'.1
      exact (h.member t'.1.isLt (Nat.xor_lt_two_pow (show _ < 2^2 from hr) (by decide))).2.2
    refine Exec.MorallyStrong.of_acc hp hq (.inr ⟨?_,?_⟩)
    all_goals simp [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,hp,hq,Op.scope?,Op.mapR,group]

/-- An allocation is made once. -/
theorem grant_once {k' : Nat} (pc : ((v.run t).st k).pc = 813) (go : ((v.run t).st (k+1)).pc = 814) (live : k < (runs t).length)
    (pc' : ((v.run t).st k').pc = 813) (live' : k' < (runs t).length) : k = k' := by
  rcases Nat.lt_trichotomy k k' with lt|eq|gt
  · have := (v.run t).past_head single (by rw [go]; decide) lt live'.le; omega
  · exact eq
  have row := List.getElem?_eq_getElem live'
  obtain ⟨good,fine⟩ := O t k' _ row (by rw [pc']; rfl)
  have := fine (by omega)
  rcases clean v W row (run_grant v row pc' good) pc' with ⟨_,bad⟩|⟨_,_,_,_,_,next⟩
  · rw [bad] at this; cases this
  have := (v.run t).past_head single (k := k'+1) (j := k) (by rw [next]; change 813 < ((v.run t).st k').pc+1; omega) (by omega) live.le
  omega

/-- **The grant is carried to all that either performing lane does after its allocation.** -/
theorem joined {t t' : Thread ℓ} {y : Val} {x : Ev Loc} {st sg : Nat} {fp : List Loc} {bl : Option (Use .thread)} (zero : t.2.val = 0) (zero' : t'.2.val = 0)
    (even : ℓ.clusters.rank t.1 % 2 = 0) (pair : t'.1 = t.1 ∨ t'.1.val = mate ℓ t.1) (pc : ((v.run t).st k).pc = 813) (live : k < (runs t).length)
    (hg : G.ev g = .own t (t,k) sg (.acc ⟨fp,.rmw .weak (.alloc 0 16) bl y⟩)) (early : sg < 6)
    (hs : G.ev e = .own t' (t',j) st x) (lj : j < (runs t').length) (lo : 813 < ((v.run t').st j).pc) (hi : ((v.run t').st j).pc ≤ 1081) :
    G.BaseCause g e := by
  obtain ⟨t₂,k₂,z₂,e₂,p₂,pc₂,go₂,live₂,carry⟩ := granter v W O zero' lj lo hi
  have cta : t₂.1 = t.1 := by
    have m := mate_spec h t.1.isLt
    have m₂ := mate_spec h t₂.1.isLt
    rcases pair with p|p <;> rcases p₂ with q|q
    · rw [← q,p]
    · rw [p] at q; rw [← q] at m₂; omega
    · rw [q] at p; rw [← p] at m; omega
    exact Fin.ext (by rw [← m.2.2.1,← m₂.2.2.1,← p,← q])
  obtain rfl : t₂ = t := Prod.ext cta (Fin.ext (z₂.trans zero.symm))
  obtain rfl := grant_once v W O pc₂ go₂ live₂ pc live
  exact carry hg early hs

end Lachesis.Gemm.Grant
