import Kernels.FA4Backward.Main.ForwardTrack

/-! # A visible action behind a stalled frontier is covered at its census position

Refine Named.status for a thread whose events are not yet all
done. Keep the matched record indices for the passed prefix. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {i j k m n : Nat} {r : Record} {a : Act} {pos : Nat → Nat}

def Indexed (σ : Stall S) (D : Setup S) (t : S.Thread) (pos : Nat → Nat) (j : Nat) :=
  ∀ a, (actions D t)[j]? = some a → (∀ ⦃m r⦄, shape t a m r → ¬Hidden t r) →
    ∃ m r, (σ.H.runs t)[pos j]? = some r ∧ shape t a m r ∧ σ.H.Covered t (pos j)

/-- At the pending record we can use its own first stage in place
of full coverage. No assumption concerns the next record. -/
private theorem stop_position {rs log : List Record} {f g : List Act} {left : Nat → Nat}
    (h : Active D t)
    (emb : (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) pos)
    (path : (schedule (actions D) (finish D) t).Positions t 0 rs f log left)
    (acts : actions D t = f ++ g) (sub : List.IsPrefix rs (σ.H.runs t))
    (cov : ∀ n < rs.length, σ.H.Covered t n)
    (ha : (actions D t)[f.length]? = some a)
    (hr : (σ.H.runs t)[rs.length]? = some r) (pe : σ.H.Present t rs.length)
    (sh : shape t a m r) (vis : ¬ Hidden t r) : pos f.length = rs.length := by
  rcases emb.observed hr pe with quiet|⟨j,y,n,hy,eq,s⟩
  · exact (vis (.quiet quiet)).elim
  rcases lt_trichotomy f.length j with low|rfl|high
  · have strict := (emb.mono low).trans_eq eq
    obtain ⟨u,_,hu,su,_⟩ := emb.prior pe strict ha
    have atU : rs[pos f.length]? = some u := by
      obtain ⟨tail,seq⟩ := sub
      rwa [← seq,List.getElem?_append_left strict] at hu
    have shown : ¬ Hidden t u := fun hid => vis (Hidden.action h ha su.1 sh hid)
    rcases path.cover _ _ atU with quiet|⟨d,hd,ed⟩
    · exact (shown (.quiet quiet.1)).elim
    rw [← ed] at atU
    have same := Forward.track h emb path acts sub cov (List.getElem?_eq_getElem hd) atU shown
    exact ((emb.mono hd).ne (same.trans ed)).elim
  · exact eq
  have atJ : f[j]? = some y := by rwa [acts,List.getElem?_append_left high] at hy
  obtain ⟨u,_,hu,su,_⟩ := path.seen _ _ atJ
  have shown : ¬ Hidden t u := fun hid => vis (Hidden.action h hy su.1 s.1 hid)
  have same := Forward.track h emb path acts sub cov atJ hu shown
  exact ((List.getElem?_eq_some_iff.mp hu).1.ne (same.symm.trans eq)).elim

structure Stopped (σ : Stall S) (D : Setup S) (t : S.Thread) (pos : Nat → Nat)
    (i : Nat) : Prop where
  pending : Pending σ D t i
  seen : ∀ j < i, Visited σ D t j
  prior : ∀ j < i, Indexed σ D t pos j
  poll : ∀ fp sc odd rd, (actions D t)[i]? = some (.poll fp sc odd rd) →
    ∃ b v, σ.Waiting t b ∧ σ.X.Blocked σ.D σ.G b ∧
      σ.X.ev b = .own t (t,pos i) 1
        (.acc ⟨fp,.read (.strong rd sc) (.wait (.parity odd)) v⟩)

open private cut prior from Kernels.FA4Backward.Main.NamedPosition in
theorem stopped_at (h : Active D t) (before : σ.Earlier 1)
    (emb : (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) pos)
    (miss : ¬σ.Done t) :
    ∃ j, Stopped σ D t pos j := by
  obtain ⟨_,sim⟩ := (paths D).run h
  have U := uniform D σ.sound
  obtain ⟨z,run,_⟩ := σ.stop t
  obtain ⟨b,wait,blocked⟩ := σ.unfinished D before h.launch miss
  obtain ⟨u,q,k,y,ev⟩ := blocks_thread wait.1.2.1
  have eq : u = t := by simpa [thOf,ev] using wait.2
  subst u
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,_,atY⟩ := Prog.own_name hn ev
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp atY
  have covered (j) (lt : j < i) : σ.H.Covered t j :=
    fun _ _ _ h => σ.before_wait wait.1 ev (.inl lt) h
  have atAction {f cs rs m a}
      (path : (schedule (actions D) (finish D) t).Reads t 0 (actions D t) []
        rs m (a::f) cs) (sh : shape t a m r)
      (sub : List.IsPrefix rs (σ.runs t)) (len : rs.length = i) :
      ∃ j, Stopped σ D t pos j := by
    obtain ⟨q,hq,rfl,_,seen⟩ := prior (σ:=σ) path sub fun j lt => covered j (lt.trans_eq len)
    have ha : (actions D t)[q]? = some a := by
      have e := congrArg (fun xs => xs[0]?) hq
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using e
    obtain ⟨acts,log,left,seq,_,_,leftPath⟩ := path.positions
    have eq : q = acts.length := by
      have same := congrArg List.length hq
      rw [List.length_drop,seq,List.length_append] at same
      have hq' := (List.getElem?_eq_some_iff.mp ha).1
      rw [seq,List.length_append] at hq'
      omega
    have priorAt : ∀ d < q, Indexed σ D t pos d := by
      intro d lt x atX showX
      have small := lt.trans_eq eq
      rw [seq,List.getElem?_append_left small] at atX
      obtain ⟨u,_,atU,su,_⟩ := leftPath.seen _ _ atX
      have cov := fun j lj => covered j (lt_of_lt_of_le lj len.le)
      have num := Forward.track h emb leftPath seq sub cov atX atU (showX su.1)
      rw [num]
      have bound := (List.getElem?_eq_some_iff.mp atU).1
      refine ⟨_,_,?_,su.1,cov _ bound⟩
      obtain ⟨tail,seq'⟩ := sub
      change (σ.runs t)[left d]? = _
      rw [← seq',List.getElem?_append_left bound,atU]
    refine ⟨q,⟨⟨a,ha,b,wait,blocked,i,k,j,y,r,ev,hr,hy,sh⟩,seen,priorAt,?_⟩⟩
    intro fp sc odd rd hx
    cases Option.some.inj (ha.symm.trans hx)
    have pass := sh
    obtain ⟨⟨u,rfl⟩,_⟩ := sh
    have live : ¬ Hidden t (pollRecord fp sc odd u rd) := by
      intro hid
      rcases hid.2 _ List.mem_cons_self _ List.mem_cons_self with
        ⟨_,_,_,_,e⟩|⟨_,_,e⟩ <;> cases e
    have block := wait.1.2.1
    rcases k with _|_|k <;> cases j <;> simp [pollRecord] at hy
    · subst y; simp [blocks,acc?,ev,Op.blocks] at block
    subst y
    obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (n:=0) (j:=0)
      (y:=.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity odd)) (u.own 0)⟩)
      (.inr ⟨rfl,by decide⟩) (by rw [ownAt,hr]; rfl)
    have pe : σ.H.Present t i := ⟨e,_,_,he⟩
    have ord : pos q = i := by
      subst q i
      exact stop_position h emb leftPath seq sub covered ha hr pe pass live
    exact ⟨b,_,wait,blocked,by rw [ord]; exact ev⟩
  have nq (quiet : Quiet t r) : False := by
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have mem := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    rcases quiet with rfl|⟨_,_,head,fetch⟩
    · simp at mem
    rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch _ mem
    have bad := wait.1.2.1
    simp [blocks,acc?,ev,Fields.read,Op.blocks] at bad
  obtain ⟨pre,post,m,g,cs,seq,_,path,tail⟩ := follow sim run.issues
  change σ.runs t = _ at seq
  rcases lt_trichotomy i pre.length with lt|eq|gt
  · have hpre : pre[i]? = some r := by rwa [seq,List.getElem?_append_left lt] at hr
    obtain ⟨m',a,g',log,path',sh⟩ := (cut path hpre).resolve_left nq
    refine atAction path' sh.1 ?_ (by simp [lt.le])
    rw [seq]
    exact (List.take_prefix _ _).trans ⟨post,rfl⟩
  · have he : post[0]? = some r := by
      rwa [seq,eq,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases tail with
    | more | exited => cases he
    | field h _ => cases he; exact (nq (.inr h)).elim
    | wrong h _ => cases he; exact atAction path h.1 ⟨_,seq.symm⟩ eq.symm
  have hc := covered _ gt
  have atEnd : (σ.H.runs t)[pre.length]? = post[0]? := by
    change (σ.runs t)[pre.length]? = _
    rw [seq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases tail with
  | more | exited =>
    rw [seq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard σ.H D atEnd (fun h => hc h))).elim
  | wrong hs hn => exact (hn (U.reply D h.launch atEnd hc hs)).elim

theorem unfinished (h : Active D t) (before : σ.Earlier 1)
    (emb : (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) pos)
    (miss : ¬σ.Done t) :
    ∃ j, Pending σ D t j ∧ ∀ i < j, Indexed σ D t pos i := by
  obtain ⟨j,st⟩ := stopped_at h before emb miss
  exact ⟨j,st.pending,st.prior⟩

theorem indexed (h : Active D t) (before : σ.Earlier 1)
    (emb : (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) pos)
    (ready : ∀ j ≤ i, ¬Pending σ D t j) : Indexed σ D t pos i := by
  by_cases yes : σ.Done t
  · obtain ⟨_,sim⟩ := (paths D).run h
    obtain ⟨z,run,endOf⟩ := σ.stop t
    have fin := ((uniform D σ.sound).trace D h.launch sim run.issues (σ.present yes)).finished
      (endOf yes)
    obtain ⟨_,_,path⟩ := emb.finish fin
    intro a ha _
    obtain ⟨r,m,hr,s,_⟩ := path.lookup_action ha
    exact ⟨m,r,hr,s.1,σ.present yes _⟩
  obtain ⟨n,pending,past⟩ := unfinished h before emb yes
  exact past i (lt_of_not_ge (fun bad => ready _ bad pending))

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.indexed
