import Kernels.FA4Backward.Main.HandleSafeCensus
import Kernels.FA4Backward.Ring.Induction
import Proofs.Kit.Cut
import Proofs.Kit.Launches
import Proofs.Exist.Launches

/-! # Publication at barrier five

Adapt FA4Causal.Gate to the main launch's named word. Count visits in
each local stream. A later arrival requires the previous wait, so an
arrival in a later round cannot substitute for a missing thread in
the first. This works also with only a prefix of each record present.
-/

namespace Lachesis.Backward.Main.Handle
open Front Setup Exec Exec.Ring Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {H : History S} {t : S.Thread}
  {i j c m p : Nat} {a b q z : H.E} {w : Bool}

open Classical in
private noncomputable def visits (H : History S) (t : S.Thread) : Nat → Nat
  | 0 => 0
  | i+1 => visits H t i + if ∃ w, Visit H t i w then 1 else 0

private theorem visits_lt (v : Visit H t i w) (lt : i < j) :
    visits H t i < visits H t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [visits]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
    · rw [ite_eq_left (show ∃ w, Visit H t i w from ⟨_,v⟩)]; omega
    exact lt_of_lt_of_le (ih h) (Nat.le_add_right ..)

private theorem previous (h : visits H t i = m+1) :
    ∃ j < i, (∃ w, Visit H t j w) ∧ visits H t j = m := by
  induction i with
  | zero => simp [visits] at h
  | succ i ih =>
    rw [visits] at h
    split at h
    · next v => exact ⟨i,by omega,v,by omega⟩
    obtain ⟨j,hj,hv⟩ := ih h
    exact ⟨j,by omega,hv⟩

private def arrive (c : Nat) (u : Val) : Ev Place :=
  .acc ⟨[gate c],.rmw (.strong (.relaxed,.release) .cta) (.bar (416,none) 0 416 1) none u⟩

private def waitFor (c : Nat) (u v : Val) : Ev Place :=
  .acc ⟨[gate c],.read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩

private theorem raw (h : Visit H t i w) :
    ∃ pc m u, (H.runs t)[i]? = some
      ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full 5 false u ++ counted t 5 416 w u,[]⟩ := by
  obtain ⟨pc,m,r,hr,⟨⟨u,rfl⟩,_⟩,ok⟩ := h
  have pass := (sync_pass (simple_counted u)).mp ok
  simp only [sync,pass,↓reduceIte] at hr
  exact ⟨pc,m,u,hr⟩

private theorem unitWeight (D : Setup S) (ht : t.1.val = 1) :
    Lachesis.weight (S.prog.env t) = 1 := by
  have act : Active D t := ⟨ht⟩
  have hw : (job t).ℓ.nthreads % 32 = 0 := by rw [act.threads]
  rw [Lachesis.weight,History.full_peers hw]
  split <;> rfl

private theorem stages (D : Setup S) (ht : t.1.val = 1) (h : Visit H t i true) :
    ∃ u v, ownAt H.runs t i 2 0 = some (arrive (block t) u) ∧
      ownAt H.runs t i 3 0 = some (waitFor (block t) u v) := by
  obtain ⟨pc,m,u,hr⟩ := raw h
  simp only [counted,bar_slot,ht,unitWeight D ht] at hr
  exact ⟨u.own 2,u.own 3,by rw [ownAt,hr]; rfl,by rw [ownAt,hr]; rfl⟩

private noncomputable def plan (H : History S) (c : Nat) : Plan Unit H.E where
  dom _ := True
  mode _ := .bar 416 416
  arr _ m p a := ∃ t : S.Thread, ∃ i w u, t.1.val = 1 ∧ block t = c ∧ tid t = p ∧ p < 416 ∧
    Visit H t i w ∧ visits H t i = m ∧ H.X.ev a = .own t (t,i) 2 (arrive c u)
  wait _ m q := ∃ t : S.Thread, ∃ i u v, t.1.val = 1 ∧ block t = c ∧ tid t < 416 ∧
    Visit H t i true ∧ visits H t i + 1 = m ∧ ownAt H.runs t i 2 0 = some (arrive c u) ∧
    H.X.ev q = .own t (t,i) 3 (waitFor c u v)

private theorem classify (ev : Census H) (D : Setup S) (hl : H.X.In a (gate c))
    (hi : ¬H.X.IsInit a) : (plan H c).Arr () a ∨ (plan H c).Wait () a := by
  obtain ⟨t,i,k,y,w,he,bound,site⟩ := ev.gates c a hl hi
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (gate c) := by
    unfold gate; infer_instance
  rw [In,fp_own he] at hl
  have loc := lone.mem.mp hl
  obtain ⟨n,j,eq,hy⟩ := H.own he
  have ni : n = i := congrArg Prod.snd eq.symm
  subst n
  obtain ⟨pc,m,u,hr⟩ := raw site
  rcases k with _|_|_|_|k <;> rcases j with _|_|j <;> cases w <;>
    simp [ownAt,hr,counted,syncEvs,meetEv,barEvs] at hy
  all_goals subst y
  all_goals try (simp [Ev.fp,gate,shuffle_slot] at loc; done)
  all_goals
    have eq : (S.prog.env t).bar 5 = gate c := (List.mem_singleton.mp loc).symm
    obtain ⟨hlau,hbar⟩ := Prod.mk.inj ((bar_slot t 5).symm.trans eq)
    have ht := Option.some.inj hlau
    have hc := (Loc.bar.inj hbar).1
    rw [eq] at he
    first
    | rw [unitWeight D ht] at he
      exact .inl ⟨_,_,t,i,_,u.own 2,ht,hc,rfl,bound,site,rfl,he⟩
    | simp only [counted,eq,unitWeight D ht] at hr
      exact .inr ⟨_,t,i,u.own 2,u.own 3,ht,hc,bound,site,rfl,by rw [ownAt,hr]; rfl,he⟩

private theorem unique (h : (plan H c).arr () m p a) (h' : (plan H c).arr () m p b) :
    a = b := by
  obtain ⟨t,i,w,u,ht,hc,hp,_,vi,mi,ha⟩ := h
  obtain ⟨t',j,w',u',ht',hc',hp',_,vj,mj,hb⟩ := h'
  obtain rfl : t = t' := Setup.thread_ext (ht.trans ht'.symm) (hc.trans hc'.symm)
    (hp.trans hp'.symm)
  obtain rfl : i = j := by
    rcases Nat.lt_trichotomy i j with l|l|l
    · have := visits_lt vi l; omega
    · exact l
    have := visits_lt vj l; omega
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e y} (he : H.X.ev e = .own t (t,i) 2 y) : name e = .own t i 2 0 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    have ni : n = i := congrArg Prod.snd eq.symm
    subst n
    obtain ⟨pc,m,v,hr⟩ := raw vi
    cases j with
    | zero => exact hname
    | succ j => cases w <;> simp [ownAt,hr,counted,barEvs,syncEvs] at ho
  exact inj ((one ha).trans (one hb).symm)

private theorem atInit {v v' : Val} (ha : H.X.ev a = .init (gate c) v)
    (hz : H.X.ev z = .init (gate c) v') : a = z := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have named : ∀ x val, H.X.ev x = .init (gate c) val → name x = .init (gate c) := by
    intro x val hv
    have h := hn x
    rw [hv] at h
    cases hg : name x <;>
      simp [Prog.evAt,hg,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h ⊢
    exact h.1
  exact inj ((named _ _ ha).trans (named _ _ hz).symm)

private theorem facts (h : (plan H c).Arr () a ∨ (plan H c).Wait () a) :
    H.X.Reads a ∧ H.X.obj a ∧ H.X.fp a = [gate c] := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (gate c) := by
    unfold gate; infer_instance
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,he⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,he⟩
  · simp [Exec.Reads,obj,acc?,he,arrive,Op.mapR,Op.reads,Op.obj,Upd.obj,fp_own he,Ev.fp,lone.byte]
  simp [Exec.Reads,obj,acc?,he,waitFor,Op.mapR,Op.reads,Op.obj,Cond.obj,fp_own he,Ev.fp,lone.byte]

private theorem word (ev : Census H) (D : Setup S) (h : (plan H c).Active ()) :
    ∃ z, (plan H c).Word H.X () z := by
  obtain ⟨a,ha⟩ := h
  have hz : ∃ z, H.X.IsInit z ∧ H.X.In z (gate c) := by
    refine Plan.Protocol.induct_before H.ok H.graph.finite_noninitial
      (P:=fun a => (plan H c).Arr () a ∨ (plan H c).Wait () a →
        ∃ z, H.X.IsInit z ∧ H.X.In z (gate c)) ?_ a ha
    intro x ih hx
    obtain ⟨hr,_,fp⟩ := facts hx
    obtain ⟨s,hs⟩ := H.ok.wf.rf_total x (gate c) hr (by simp [In,fp])
    obtain ⟨_,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ hs
    by_cases hi : H.X.IsInit s
    · exact ⟨s,hi,hl⟩
    exact ih s (.single (.inr (.inr ⟨_,hs⟩))) hi (classify ev D hl hi)
  obtain ⟨z,hi,hl⟩ := hz
  obtain ⟨l,v,he⟩ := id hi
  obtain rfl : gate c = l := by simpa [In,fp,he] using hl
  have same {x : H.E} (hx : (plan H c).Arr () x ∨ (plan H c).Wait () x) :
      H.X.SameFp x z := by
    intro l
    rw [In,In,(facts hx).2.2]
    simp [fp,he]
  refine ⟨z,⟨_,hl⟩,by simp [Writes,he],by simp [Exec.Reads,acc?,he],?_,?_,
    fun _ _ _ _ _ _ => .inl hi,fun _ h => same (.inl h),fun _ h => same (.inr h),?_⟩
  · have one : 1 < S.launches.length := by simp [D.ls]
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.bar c 5) nofun
  · rintro x _ hw ⟨l,h1,h2⟩
    obtain rfl : l = gate c := by simpa [In,fp,he] using h2
    by_cases ini : H.X.IsInit x
    · obtain ⟨l',v',hx⟩ := ini
      obtain rfl : gate c = l' := by simpa [In,fp,hx] using h1
      exact .inr (.inl (atInit hx he))
    rcases classify ev D h1 ini with ar | ⟨_,_,_,_,_,_,_,_,_,_,_,hq⟩
    · exact .inr (.inr ar)
    simp [Writes,acc?,hq,waitFor,Op.mapR,Op.writes] at hw
  intro x hx y _ _ _ hf ni
  exact .inr ⟨(facts (.inl hx)).2.1,(facts (classify ev D ((hf _).2 hl) ni)).2.1,
    fun l => (same (.inl hx) l).trans (hf l).symm⟩

private theorem protocol (ev : Census H) (D : Setup S) (c : Nat) :
    (plan H c).Protocol (fun _ _ => .bar 416 416) H.X := by
  refine ⟨H.graph.finite_noninitial,fun _ _ => trivial,fun _ => trivial,fun _ => trivial,
    fun _ _ => Nat.zero_lt_succ _,fun _ _ _ => rfl,fun _ => word ev D,?_,?_,?_,?_,?_,?_,
    fun _ h => by simp [plan,Mode.named] at h⟩
  · rintro ⟨⟩ m p a ⟨_,_,_,_,_,_,_,bound,_⟩
    exact bound
  · rintro ⟨⟩ m p a b ha hb
    exact unique ha hb
  · rintro ⟨⟩ m p j r a ⟨t,i,_,_,_,_,hp,_,_,hm,ha⟩ ⟨t',i',_,_,_,_,hr,_,_,hj,hb⟩
    have eq := ha.symm.trans hb
    simp only [Event.own.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,⟨_,rfl⟩,_⟩ := eq
    exact ⟨hm.symm.trans hj,hp.symm.trans hr⟩
  · rintro ⟨⟩ m p a ⟨_,_,_,u,_,_,_,_,_,_,he⟩
    exact ⟨.thread,.cta,.release,none,u,by rw [acc?,he]; rfl,trivial⟩
  · rintro ⟨⟩ m q ⟨t,i,u,v,ht,hc,bound,vi,hm,stage,hq⟩
    obtain ⟨a,ha⟩ := H.earlier hq (.inr ⟨rfl,by decide⟩) stage
    have rv : H.X.rv a = u := by simp [Exec.rv,acc?,ha,arrive,Op.mapR,Op.rv?]
    refine .inr ⟨rfl,visits H t i,tid t,a,hm.symm,
      ⟨t,i,true,u,ht,hc,rfl,bound,vi,rfl,ha⟩,?_,?_⟩
    · have po := CausalPo.ordinary (H.po ha hq (.inr ⟨rfl,by decide⟩))
        (by simp [tcgen05,ha,arrive]) (by simp [tcgen05,hq,waitFor])
      exact H.ok.base_cause po.base (proxy_own ha (by simp [arrive]))
        (proxy_own hq (by simp [waitFor])) (by rw [address_own ha,address_own hq]; rfl)
    rw [rv]
    exact ⟨_,_,_,_,_,_,hq⟩
  rintro ⟨⟩ m p a ⟨t,i,w,u,ht,hc,hp,bound,vi,hm,ha⟩ _
  obtain ⟨j,lt,⟨w',vj⟩,hj⟩ := previous hm
  cases w' with
  | false => exact (ev.last t ht j i w lt vj vi ⟨_,_,_,ha⟩).elim
  | true =>
    obtain ⟨u',v',arr,wait⟩ := stages D ht vj
    rw [hc] at arr wait
    obtain ⟨q,hq⟩ := H.earlier ha (.inl lt) wait
    refine ⟨q,⟨t,j,u',v',ht,hc,hp.symm ▸ bound,vj,congrArg (·+1) hj,arr,hq⟩,?_⟩
    exact .single (.inl (.inl ⟨.inl (by simp [blocks,acc?,hq,waitFor,Op.mapR,Op.blocks]),
      H.po hq ha (.inl lt),.inl (by simp [acq,acc?,hq,waitFor,Op.mapR,Op.acq])⟩))

private theorem cta (H : History S) (t : S.Thread) :
    H.X.cta t = (t.1.val,block t) := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := H.graph
  rw [hc]
  rfl

/-- A read following *any* sync has heard the allocating lane in its
first round. In particular it has heard that lane's local store. -/
theorem Census.published (ev : Census H) (D : Setup S) (ht : t.1.val = 1)
    {v : Val} {r : H.E}
    (read : H.X.ev r = .own t (t,i) 0 (.acc ⟨sharedBytes (block t) 288 4,.read .weak .ret v⟩))
    (lt : j < i) (site : Visit H t j true) :
    ∃ e, H.X.Writes e ∧ ¬H.X.IsInit e ∧ H.X.Cause e r ∧
      ∀ l ∈ sharedBytes (block t) 288 4, H.X.In e l := by
  obtain ⟨u,d,arr,wait⟩ := stages D ht site
  obtain ⟨q,hq⟩ := H.earlier read (.inl lt) wait
  have inq : H.X.In q (gate (block t)) := by
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (gate (block t)) := by
      unfold gate; infer_instance
    rw [In,fp_own hq]
    exact lone.mem.mpr (.head _)
  obtain ⟨_,_,_,_,_,eq,bound,_⟩ := ev.gates _ _ inq (not_init_own hq)
  have good := Event.own.inj (eq.symm.trans hq)
  rw [good.1] at bound
  have hw : (plan H (block t)).wait () (visits H t j + 1) q :=
    ⟨t,j,u,d,ht,rfl,bound,site,rfl,arr,hq⟩
  obtain ⟨a,⟨s,k,w,y,hs,hc,hp,_,vk,_,ha⟩,_,sync⟩ :=
    (((protocol ev D (block t)).good H.ok q).wait hw).reached 0
      (Nat.zero_lt_succ _) 384 (by decide)
  have same : H.X.ctaOf a = H.X.ctaOf q := by
    rw [ctaOf_own ha,ctaOf_own hq,cta,cta,ht,hs,hc]
  have ms := MorallyStrong.of_cta ha hq same rfl rfl
  have rel : H.X.rel a := by simp [rel,acc?,ha,arrive,Op.mapR,Op.rel]
  have bridge := ((sync ms).2 rel (by simp [acq,acc?,hq,waitFor,Op.acq])).base (not_restrictedFence_acc ha) (not_restrictedFence_acc hq)
  have here : H.Present s k := ⟨a,_,_,ha⟩
  obtain ⟨n,hn,m,rec,hr,grant,ok⟩ := ev.grant s hs hp k w vk here
  have lead : lane s = 0 := by rw [lane,hp]
  obtain ⟨k',z,hz⟩ : ∃ k' z : Nat, rec.own[k']? = some
      [Ev.acc ⟨sharedBytes (block s) 288 4,.write .weak z⟩] := by
    rcases Nat.mod_two_eq_zero_or_one (block s) with even|odd
    · obtain ⟨_,_,_,_,store⟩ := Alloc.even_stores lead even grant ok
      exact ⟨_,_,store⟩
    obtain ⟨_,_,store,_⟩ := Alloc.odd_stores lead odd grant ok
    exact ⟨_,_,store⟩
  rw [hc] at hz
  have complete : H.Covered s n := here.before hn
  obtain ⟨e,he⟩ := complete (k:=k') (j:=0)
    (y:=.acc ⟨sharedBytes (block t) 288 4,.write .weak z⟩) (by rw [ownAt,hr]; simp [hz])
  have left := CausalPo.ordinary (H.po he ha (.inl hn))
    (by simp [tcgen05,he]) (by simp [tcgen05,ha,arrive])
  have right := CausalPo.ordinary (H.po hq read (.inl lt))
    (by simp [tcgen05,hq,waitFor]) (by simp [tcgen05,read])
  refine ⟨e,by simp [Writes,acc?,he,Op.writes],not_init_own he,
    H.ok.base_cause (left.base.trans (bridge.trans right.base)) (proxy_own he)
      (proxy_own read) (by rw [address_own he,address_own read]; rfl),?_⟩
  intro l hl
  rw [In,fp_own he]
  obtain ⟨j,_,rfl⟩ := mem_sharedBytes.mp hl
  exact (show (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
    (some 1,FA4Causal.sm (block t) (288+j)) by
      unfold FA4Causal.sm; infer_instance).mem.mpr hl

end Lachesis.Backward.Main.Handle

#print axioms Lachesis.Backward.Main.Handle.Census.published
