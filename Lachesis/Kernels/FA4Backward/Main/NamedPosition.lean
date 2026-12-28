import Kernels.FA4Backward.Main.Uniform
import Kernels.FA4Backward.Pre.SafePath

/-! # The position of a main-grid thread in a stall

An unfinished thread stops at an action. Keep the number of actions,
even those with no warp meeting, so that a local wait in a later role
cannot be mistaken for a wait in the common prefix. Adapt Stall.at_wait
by cutting Reads precisely at the pending record. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {f g : List Act} {bs cs rs : List Record} {p : Script Act}
  {i j k m n : Nat} {r : Record} {a : Act}

private theorem cut (path : p.Reads t m f bs rs k g cs) (hr : rs[i]? = some r) :
    Quiet t r ∨ ∃ n a u log, p.Reads t m f bs (rs.take i) n (a::u) log ∧ p.shape a n r := by
  induction path generalizing i with
  | nil => cases hr
  | quiet q heard _ ih =>
    cases i with
    | zero => cases hr; exact .inl q
    | succ i =>
      rcases ih (i:=i) hr with q'|⟨n,a,u,log,pre,sh⟩
      · exact .inl q'
      exact .inr ⟨n,a,u,log,.quiet q heard pre,sh⟩
  | act sh rep ok _ ih =>
    cases i with
    | zero => cases hr; exact .inr ⟨_,_,_,_,.nil,sh⟩
    | succ i =>
      rcases ih (i:=i) hr with q|⟨n,a,u,log,pre,sh'⟩
      · exact .inl q
      exact .inr ⟨n,a,u,log,.act sh rep ok pre,sh'⟩

def slot (D : Setup S) (t : S.Thread) (j : Nat) :=
  (((actions D t).take j).filterMap point).length

def Visited (σ : Stall S) (D : Setup S) (t : S.Thread) (j : Nat) :=
    ∀ a, (actions D t)[j]? = some a →
    ∃ i r, (σ.H.runs t)[i]? = some r ∧ σ.H.Covered t i ∧
      shape t a (slot D t j) r ∧ answer t a r ∧ r.fails = false

def Pending (σ : Stall S) (D : Setup S) (t : S.Thread) (j : Nat) :=
    ∃ a, (actions D t)[j]? = some a ∧
    ∃ b, σ.Waiting t b ∧ σ.X.Blocked σ.D σ.G b ∧
    ∃ i k j' : Nat, ∃ y : Ev Place, ∃ r : Record,
      σ.X.ev b = .own t (t,i) k y ∧ (σ.runs t)[i]? = some r ∧
      (r.own[k]?).bind (·[j']?) = some y ∧ shape t a (slot D t j) r

private theorem count (D : Setup S) (t : S.Thread) (f : List Act) :
    0 + (f.map (schedule (actions D) (finish D) t).meetings).sum =
      (f.filterMap point).length := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [Nat.zero_add] at ih
    rw [List.map_cons,List.sum_cons,Nat.zero_add,ih]
    change (point a).toList.length + _ = _
    cases hp : point a <;> simp [hp,Nat.add_comm]

private theorem prior (path :
    (schedule (actions D) (finish D) t).Reads t 0 (actions D t) [] rs m g cs)
    (sub : List.IsPrefix rs (σ.runs t))
    (cov : ∀ i < rs.length, σ.H.Covered t i) :
    ∃ j, (actions D t).drop j = g ∧ m = slot D t j ∧
      j ≤ (actions D t).length ∧ ∀ i < j, Visited σ D t i := by
  obtain ⟨f,log,pos,seq,_,eq,path'⟩ := path.positions
  refine ⟨f.length,by rw [seq,List.drop_left],?_,by rw [seq,List.length_append]; omega,?_⟩
  · rw [slot,seq,List.take_left,eq,count]
  intro j hj a ha
  rw [seq,List.getElem?_append_left hj] at ha
  obtain ⟨r,_,hr,sh,ans⟩ := path'.seen j a ha
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  have lookup : (σ.H.runs t)[pos j]? = some r := by
    obtain ⟨zs,eq⟩ := sub
    change (σ.runs t)[pos j]? = _
    rw [← eq,List.getElem?_append_left lt,hr]
  have same : 0 + ((f.take j).map (schedule (actions D) (finish D) t).meetings).sum =
      slot D t j := by
    rw [slot,seq,List.take_append_of_le_length hj.le,count]
  rw [← same]
  exact ⟨_,r,lookup,cov _ lt,sh.1,ans,path.passes r (List.mem_of_getElem? hr)⟩

theorem status (h : Active D t) (before : σ.Earlier 1) :
    ∃ j, (j = (actions D t).length ∨ Pending σ D t j) ∧ ∀ i < j, Visited σ D t i := by
  obtain ⟨_,sim⟩ := (paths D).run h
  have U := uniform D σ.sound
  obtain ⟨z,run,stop⟩ := σ.stop t
  by_cases done : σ.Done t
  · obtain ⟨k,g,bs,path,tail⟩ :=
      (U.trace D h.launch sim run.issues (σ.present done)).path
    cases tail with
    | more hv => obtain ⟨_,_,v⟩ := hv; exact (stop done _ _ v).elim
    | exited =>
      obtain ⟨j,eq,_,le,past⟩ := prior (σ:=σ) path ⟨[],List.append_nil _⟩
        (fun i _ => σ.present done i)
      have len := congrArg List.length eq
      rw [List.length_drop,List.length_nil] at len
      exact ⟨j,.inl (by omega),past⟩
  obtain ⟨b,wait,blocked⟩ := σ.unfinished D before h.launch done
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
      (sub : List.IsPrefix rs (σ.runs t)) (len : rs.length ≤ i) :
      ∃ j, (j = (actions D t).length ∨ Pending σ D t j) ∧ ∀ i < j, Visited σ D t i := by
    obtain ⟨q,hq,rfl,_,past⟩ := prior (σ:=σ) path sub fun j lt => covered j (lt.trans_le len)
    have ha : (actions D t)[q]? = some a := by
      have e := congrArg (fun xs => xs[0]?) hq
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using e
    exact ⟨q,.inr ⟨a,ha,b,wait,blocked,i,k,j,y,r,ev,hr,hy,sh⟩,past⟩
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
    refine atAction path' sh.1 ?_ (by simp)
    rw [seq]
    exact (List.take_prefix _ _).trans ⟨post,rfl⟩
  · have he : post[0]? = some r := by
      rwa [seq,eq,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases tail with
    | more | exited => cases he
    | field h _ => cases he; exact (nq (.inr h)).elim
    | wrong h _ => cases he; exact atAction path h.1 ⟨_,seq.symm⟩ eq.ge
  have hc := covered _ gt
  have atEnd : (σ.H.runs t)[pre.length]? = post[0]? := by
    change (σ.runs t)[pre.length]? = _
    rw [seq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases tail with
  | more | exited =>
    rw [seq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard σ.H D atEnd (fun h => hc h))).elim
  | wrong hs hn => exact (hn (U.reply D h.launch atEnd hc hs)).elim

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.status
