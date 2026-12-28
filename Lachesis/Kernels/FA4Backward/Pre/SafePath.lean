import Kernels.FA4Backward.Pre.SafeStall
import Kernels.FA4Backward.Closed

/-! # The last possible meeting in a stalled thread

A clean record before a pending wait has an accepted control answer.
At the pending record itself only the shape is justified. The position
of a wait therefore bounds the meetings that all peers must have passed. -/

namespace Lachesis.Backward
open Front Exec Script Lachesis.Flow

variable {S : Launches} {t : S.Thread} {i j k m n : Nat} {r : Record} {A : Type}
    {p : Script A} {f g : List A} {bs rs cs : List Record}

namespace Script

def Passed (p : Script A) (rs : List Record) (m : Nat) : Prop :=
  ∃ i : Nat, ∃ r a, rs[i]? = some r ∧ p.meetings a = 1 ∧ p.shape a m r ∧ p.reply a m r

theorem Passed.cons (h : p.Passed rs m) (q : Record) : p.Passed (q::rs) m := by
  obtain ⟨i,r,a,hi,sh⟩ := h
  exact ⟨i+1,r,a,hi,sh⟩

theorem Reads.through (path : p.Reads t m f bs rs k g cs)
    (single : ∀ a, p.meetings a ≤ 1) (lo : m ≤ n) (lt : n < k) :
    p.Passed rs n := by
  induction path with
  | nil => omega
  | quiet _ _ _ ih => exact (ih lo lt).cons _
  | @act _ m a _ _ _ _ _ _ h rep _ _ ih =>
    have := single a
    by_cases le : m + p.meetings a ≤ n
    · exact (ih le lt).cons _
    have eq : n = m := by omega
    subst n
    exact ⟨0,_,a,rfl,by omega,h,rep⟩

theorem Reads.before (path : p.Reads t m f bs rs k g cs)
    (single : ∀ a, p.meetings a ≤ 1) (hr : rs[i]? = some r) :
    Quiet t r ∨ ∃ a ∈ f, ∃ z, p.shape a z r ∧ m ≤ z ∧ ∀ n, m ≤ n → n < z → p.Passed (rs.take i) n := by
  induction path generalizing i with
  | nil => cases hr
  | quiet h _ _ ih =>
    cases i with
    | zero => cases hr; exact .inl h
    | succ i =>
      rcases ih (i:=i) hr with q|⟨a,ha,z,sh,lo,prev⟩
      · exact .inl q
      exact .inr ⟨a,ha,z,sh,lo,fun n l u => (prev n l u).cons _⟩
  | @act _ m a _ _ _ _ _ _ h rep _ _ ih =>
    cases i with
    | zero => cases hr; exact .inr ⟨a,.head _,m,h,le_rfl,by intros; omega⟩
    | succ i =>
      rcases ih (i:=i) hr with q|⟨a',ha,z,sh,lo,prev⟩
      · exact .inl q
      refine .inr ⟨a',.tail _ ha,z,sh,by omega,?_⟩
      intro n l u
      by_cases le : m + p.meetings a ≤ n
      · exact (prev n le u).cons _
      have := single a
      have eq : n = m := by omega
      subst n
      exact ⟨0,_,a,rfl,by omega,h,rep⟩

end Script

def History.Crossed (H : History S) (t : S.Thread) (p : Script A) (m : Nat) : Prop :=
  ∃ i : Nat, ∃ r a, (H.runs t)[i]? = some r ∧ H.Covered t i ∧
    p.meetings a = 1 ∧ p.shape a m r ∧ p.reply a m r

namespace Stall
variable {σ : Stall S} {program : S.Thread → Script A}
    {form : S.Thread → Nat → Record → Prop} {κ : Nat} {b : σ.E}

theorem completed (D : Setup S) (U : Slots.Uniform program form σ.H κ)
    (ht : t.1.val = κ)
    (sim : Sim (S.prog.env t) (fun _ _ => True) ((program t).plan t) n
      (S.prog.env t).start (f,[])) (done : σ.Done t)
    (single : ∀ a, (program t).meetings a ≤ 1)
    (exit : ∃ a ∈ f, ∀ m r, (program t).shape a m r → r = exitRecord) :
    σ.Finished t ∧ ∀ m < (f.map (program t).meetings).sum, σ.H.Crossed t (program t) m := by
  obtain ⟨z,run,stop⟩ := σ.stop t
  obtain ⟨k,g,bs,path,tail⟩ := (U.trace D ht sim run.issues (σ.present done)).path
  cases tail with
  | more hv => obtain ⟨_,_,v⟩ := hv; exact (stop done _ _ v).elim
  | exited =>
    obtain ⟨acts,log,pos,rfl,_,eq,loc⟩ := path.positions
    rw [List.append_nil] at exit ⊢
    obtain ⟨a,ha,hx⟩ := exit
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨r,_,hr,hs,_⟩ := loc.seen _ _ hj
    obtain rfl := hx _ _ hs
    have fin : ownAt σ.H.runs t (pos j) 0 0 = some .exit := by rw [ownAt,hr]; rfl
    obtain ⟨e,he⟩ := σ.present done _ fin
    refine ⟨⟨_,_,e,he⟩,?_⟩
    intro m lt
    obtain ⟨i,r,a,hr,h⟩ := path.through single (n:=m) (Nat.zero_le _) (by omega)
    exact ⟨i,r,a,hr,σ.present done i,h⟩


theorem at_wait (D : Setup S) (U : Slots.Uniform program form σ.H κ)
    (ht : t.1.val = κ)
    (sim : Sim (S.prog.env t) (fun _ _ => True) ((program t).plan t) n
      (S.prog.env t).start (f,[])) (wait : σ.Waiting t b)
    (single : ∀ a, (program t).meetings a ≤ 1) :
    ∃ i k j : Nat, ∃ y r, σ.X.ev b = .own t (t,i) k y ∧ (σ.runs t)[i]? = some r ∧
      (r.own[k]?).bind (·[j]?) = some y ∧
      ∃ a ∈ f, ∃ m, (program t).shape a m r ∧ ∀ n < m, σ.H.Crossed t (program t) n := by
  obtain ⟨pending,th⟩ := wait
  obtain ⟨u,q,k,y,ev⟩ := blocks_thread pending.2.1
  have eq : u = t := by simpa [thOf,ev] using th
  subst u
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,_,at_⟩ := Prog.own_name hn ev
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp at_
  refine ⟨i,k,j,y,r,ev,hr,hy,?_⟩
  have prior (j) (lt : j < i) : σ.H.Covered t j :=
    fun _ _ _ h => σ.before_wait pending ev (.inl lt) h
  have nq (quiet : Quiet t r) : False := by
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have mem := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    rcases quiet with rfl|⟨_,_,head,fetch⟩
    · simp at mem
    rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch _ mem
    have bad := pending.2.1
    simp [blocks,acc?,ev,Fields.read,Op.blocks] at bad
  obtain ⟨_,run⟩ := σ.H.issued.1 t
  obtain ⟨pre,post,m,g,cs,seq,_,path,tail⟩ := follow sim run
  change σ.runs t = _ at seq
  have pass {w : Nat} {xs : List Record} (px : (program t).Passed xs w)
      (lt : xs.length ≤ i) (sub : List.IsPrefix xs (σ.runs t)) : σ.H.Crossed t (program t) w := by
    obtain ⟨n,q,a,hr,hs⟩ := px
    have small := (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨ys,hy⟩ := sub
    exact ⟨n,q,a,by change (σ.runs t)[n]? = _; rw [← hy,List.getElem?_append_left small,hr],
      prior n (small.trans_le lt),hs⟩
  rcases lt_trichotomy i pre.length with lt|eq|gt
  · rw [seq,List.getElem?_append_left lt] at hr
    obtain ⟨a,mem,z,sh,_,prev⟩ := (path.before single hr).resolve_left nq
    refine ⟨a,mem,z,sh,fun n hn => pass (prev n (Nat.zero_le _) hn) ?_ ?_⟩
    · simp
    rw [seq]
    exact (List.take_prefix _ _).trans ⟨post,rfl⟩
  · rw [seq,eq,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases tail with
    | more | exited => cases hr
    | field h _ => cases hr; exact (nq (.inr h)).elim
    | wrong h _ =>
      cases hr
      obtain ⟨acts,_,_,seq',_,_,_⟩ := path.positions
      refine ⟨_,by rw [seq']; exact List.mem_append_right _ (.head _),m,h,?_⟩
      intro n hn
      exact pass (path.through single (Nat.zero_le _) hn) eq.ge ⟨_,seq.symm⟩
  have hc := prior _ gt
  have atEnd : (σ.H.runs t)[pre.length]? = post[0]? := by
    change (σ.runs t)[pre.length]? = _
    rw [seq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases tail with
  | more | exited =>
    rw [seq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard σ.H D atEnd (fun h => hc h))).elim
  | wrong hs hn => exact (hn (U.reply D ht atEnd hc hs)).elim

end Stall
end Lachesis.Backward
#print axioms Lachesis.Backward.Stall.completed
#print axioms Lachesis.Backward.Stall.at_wait
