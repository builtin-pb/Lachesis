import Proofs.Snapshot.Fp8Gemm.Moves.Permit

/-! # The hand-over byte in a stall

What a wait holds back is kept only if the wait returned. So the hand-over byte is written 1 only after the leader's
grant, and the follower takes the address only after that. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC Grant

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {t t' : Thread ℓ} {i j k st m n : Nat} {e : {e // C.D e}}

/-- A kept event follows every access its thread has before it. -/
theorem returned {fp : List Loc} {o : Op Empty .thread} {x : Access Loc Empty .thread} (aligned : v.name = C.label)
    (ev : C.H.ev e = .own t (t,j) st (.acc ⟨fp,o⟩))
    (before : k < j ∨ k = j ∧ m < st) (at_ : ownAt C.runs t k m n = some (.acc x)) :
    ∃ q : {e // C.D e}, v.name q = .own t k m n ∧ C.H.ev q = .own t (t,k) m (.acc x) := by
  classical
  obtain ⟨b,hb⟩ := C.total (.own t k m n) (by simp [Prog.evAt,at_])
  have evb := Prog.ev_own C.index.atName hb at_
  have done : C.D b := C.events.before C.stuck b e.1 e.2 (C.index.part.events.order evb (C.restricted.own_iff.mp ev) before)
  exact ⟨⟨b,done⟩,by rw [aligned]; exact hb,C.restricted.own evb⟩

/-- The two ways the byte is written: 1 by the leader's grant, 0 by the follower's. -/
inductive Handed (v : View h C.runs C.H) (c : Nat) (e : {e // C.D e}) : Prop
  | gives {t : Thread ℓ} {k : Nat} (cta : t.1.val = c) (even : ℓ.clusters.rank t.1 % 2 = 0) (lane : t.2.val = 0)
      (pc : ((v.run t).st k).pc = 813) (live : k < (C.runs t).length)
      (ev : C.H.ev e = .own t (t,k) 6 (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) 1⟩))
  | takes {t : Thread ℓ} {k : Nat} (cta : mate ℓ t.1 = c) (odd : ℓ.clusters.rank t.1 % 2 = 1) (lane : t.2.val = 0)
      (pc : ((v.run t).st k).pc = 813) (live : k < (C.runs t).length)
      (ev : C.H.ev e = .own t (t,k) 4 (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) 0⟩))

theorem hand_write (aligned : v.name = C.label) {c : Nat} (wr : C.H.Writes e) (real : ¬C.H.IsInit e) (at_ : C.H.In e (.hand c)) :
    Handed v c e := by
  obtain ⟨t,k,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  obtain ⟨o,site,which,run⟩ := Grant.located v (l := .hand c) rfl row hit
  have no := Tensor.handed hit run
  have pc : ((v.run t).st k).pc = 813 := by cases which <;> first | contradiction | assumption
  obtain ⟨b,cs,st,x,lane,_,ev,mem,stage,_,live,own,_⟩ := allocation v row pc pos at_ (by simp)
  have zero (lead : ℓ.clusters.rank t.1 % 2 = 0) {a : Access Loc Empty .thread} (is : x = .acc a) (late : 2 < st)
      (held : a.op.reads = true ∨ a.op.scope?.isSome = true) : b = 0 ∧ cs = cells t.1 ++ cells (mate ℓ t.1) := by
    subst is
    obtain ⟨_,first,fit,whole⟩ := own lead
    have wrs : a.op.writes = true := by simpa [Exec.Writes,Exec.acc?,ev,Warp.writes_mapR] using wr
    obtain ⟨q,_,hq⟩ := returned (k := k) (m := 2) aligned (o := a.op) (fp := a.fp) ev (.inr ⟨rfl,late⟩) first
    have ans := v.admitted.waitsSatisfied q _ (by rw [Exec.acc?,hq]; rfl) rfl
    have := fits_zero fit (by simpa [Op.answers,Op.mapR] using ans)
    exact ⟨this,whole this⟩
  cases stage with
  | take lead is =>
    obtain rfl := List.mem_singleton.mp is
    rw [(zero lead rfl (by decide) (.inl rfl)).2] at mem
    simp [Ev.fp] at mem
  | give lead is =>
    obtain rfl := List.mem_singleton.mp is
    obtain rfl := (zero lead rfl (by decide) (.inr rfl)).1
    obtain rfl : c = t.1.val := by simpa [Ev.fp] using mem
    exact .gives rfl lead lane pc live ev
  | free lead is =>
    obtain rfl := List.mem_singleton.mp is
    obtain rfl : c = mate ℓ t.1 := by simpa [Ev.fp] using mem
    exact .takes rfl lead lane pc live ev
  | look _ is | ask _ is => obtain rfl := List.mem_singleton.mp is; simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at wr
  | own _ is | peer _ is | save _ is | keep _ is =>
    obtain rfl := List.mem_singleton.mp is; simp [Ev.fp,Gemm.bytes,Project.Dynamic.bytes] at mem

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
        rcases v.admitted.wf.co_total w e hw wr ⟨_,hl,inE⟩ ne with co|co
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

include v in
/-- The byte at launch. -/
theorem hand_init {c : Nat} (init : C.H.IsInit e) (at_ : C.H.In e (.hand c)) : C.H.fp e = [.hand c] ∧ C.H.Writes e ∧ C.H.wv e = .num 0 := by
  obtain ⟨l,z,hw⟩ := init
  obtain rfl : l = .hand c := by simpa [Exec.In,Exec.fp,hw,eq_comm] using at_
  obtain ⟨y,hy⟩ := v.index.part.initial (.hand c)
  obtain rfl := v.index.part.events.init_unique hw hy
  exact ⟨by rw [Exec.fp,hw],by simp [Exec.Writes,hw],by rw [Exec.wv,hw]; exact (Event.init.inj (hw.symm.trans hy)).2⟩

/-- Who found the byte set read the leader's 1. -/
theorem found_set (aligned : v.name = C.label) {rk : Thread ℓ × Nat} {c : Nat} {y : Val}
    (ev : C.H.ev e = .own t rk st (.acc ⟨[.hand c],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩)) :
    ∃ w t' k', C.H.rf w (.hand c) e ∧ t'.1.val = c ∧ ℓ.clusters.rank t'.1 % 2 = 0 ∧ t'.2.val = 0 ∧ ((v.run t').st k').pc = 813 ∧
      k' < (C.runs t').length ∧ C.H.ev w = .own t' (t',k') 6 (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) 1⟩) := by
  have reads : C.H.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fp : C.H.fp e = [.hand c] := by rw [Exec.fp,ev]; rfl
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total e (.hand c) reads (by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl)
  obtain ⟨wr,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have ans := v.admitted.waitsSatisfied e _ (by rw [Exec.acc?,ev]; rfl) rfl
  have val : C.H.rv e = y := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  have ret := v.admitted.wf.rv_wf e reads
  rw [fp,val] at ret
  have never (zero : C.H.wv w = .num 0) (fpw : C.H.fp w = [.hand c]) : False := by
    rcases ret with ⟨obj,w',l,rf',rfl⟩|⟨⟨n,rfl,_⟩,parts⟩
    · have := (v.admitted.wf.rf_wf _ _ _ rf').2.2.2
      rw [Exec.In,fp,List.mem_singleton] at this
      subst this
      rw [v.admitted.wf.rf_unique _ _ _ _ rf' rf,zero] at obj
      cases obj
    have part := (parts w _ rf).2 0 0 (bits 0 0 8) rfl (by rw [fpw]; rfl) (by rw [zero,v.index.part.events.space]; rfl)
    rw [v.index.part.events.space] at part
    have : bits n 0 8 = bits 0 0 8 := Option.some.inj part
    simp only [bits] at this
    have : n % 256 = 0 := by omega
    simp [Op.answers,Op.mapR,Cond.eval_cmp,Cmp.on,Cmp.test,this] at ans
  by_cases init : C.H.IsInit w
  · obtain ⟨fpw,_,zero⟩ := hand_init (v := v) init atW
    exact (never zero fpw).elim
  cases hand_write aligned wr init atW with
  | gives cta even lane pc live evw => exact ⟨w,_,_,rf,cta,even,lane,pc,live,evw⟩
  | takes _ _ _ _ _ evw => exact (never (by simp [Exec.wv,Exec.acc?,evw,Op.mapR]) (by rw [Exec.fp,evw]; rfl)).elim

end Lachesis.Gemm.Moves
