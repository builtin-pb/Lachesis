import Kernels.SparseAttention.NamedMatch
import Kernels.FA4Causal.Ring.Last

/-! # Performed and outstanding waits on the named barriers

A performed passage implies a preceding release from every participant
on its turn. At a stall the releases already performed suffice to
answer the outstanding passage, even if no wait on that turn completed. -/

namespace Lachesis.SparseAttention.Named
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {s t : Thread k} {H : History k d}
  {i j m p : Nat} {b : Bar} {a q : H.E} {u v : Val}

theorem prior (wait : H.X.ev q = .own t (t,i) 3 (passage t.1 b u v))
    (hc : s.1 = t.1) (member : Member s b) :
    ∃ a j w, turn (H.runs s) t.1 b j = turn (H.runs t) t.1 b i ∧
      H.X.ev a = .own s (s,j) 2 (arrival t.1 b w) ∧ H.X.Before a q ∧ H.X.Sync a q := by
  have h := rules (covered H t.1 b)
  have hq := waits (H := H) (c := t.1) (b := b) wait (by simp [In,fp,wait,passage,Ev.fp])
  obtain ⟨a,⟨z,j,w,_,at_,eq,seatEq,ev⟩,earlier,seen⟩ :=
    ((h.good H.ok q).wait hq).reached _ (Nat.lt_succ_self _) (seat s b) member.lt
  obtain rfl : z = s := at_.member.inj member (at_.block.trans (congrArg Fin.val hc.symm)) seatEq
  exact ⟨a,j,w,eq,ev,earlier,(seen (.of_cta ev wait (by
    rw [H.graph.own_cta ev,H.graph.own_cta wait]
    exact congrArg Fin.val hc) rfl rfl)).2⟩

def Posted (H : History k d) (t : Thread k) (b : Bar) (m : Nat) : Prop :=
  ∃ i a u, turn (H.runs t) t.1 b i = m ∧ H.X.ev a = .own t (t,i) 2 (arrival t.1 b u)

theorem Posted.of_past (past : H.Past t i) (less : m < turn (H.runs t) t.1 b i) :
    Posted H t b m := by
  induction i with
  | zero => simp [turn] at less
  | succ i ih =>
    by_cases lt : m < turn (H.runs t) t.1 b i
    · exact ih (past.mono (Nat.le_succ i)) lt
    have upper : turn (H.runs t) t.1 b (i+1) ≤ turn (H.runs t) t.1 b i + 1 := by
      rw [turn,turn,List.take_add_one,List.countP_append]
      cases (H.runs t)[i]? with
      | none => simp
      | some r => cases hx : marked t.1 b r <;> simp [hx]
    obtain ⟨j,le,eq,r,u,v,hr,mark⟩ := previous (rs := H.runs t) (i := i+1)
      (b := b) (c := t.1) (n := m) (by omega)
    obtain ⟨a,ha⟩ := past _ le _ le_rfl (p := 2) (q := 0)
      (z := arrival t.1 b u) (by rw [own_at hr,mark.1]; rfl)
    exact ⟨j,a,u,eq,ha⟩

private theorem seat_onto (h : Setup k d) (c : Fin k.nctas) (hp : p < b.size) :
    ∃ t : Thread k, t.1 = c ∧ Member t b ∧ seat t b = p := by
  have atID (z : Nat) (hz : z < 384) :
      ∃ t : Thread k, t.1 = c ∧ t.2.val = z :=
    ⟨(c,⟨z,by rw [h.nthreads]; exact hz⟩),rfl,rfl⟩
  cases b <;> simp [Bar.size,Bar.count] at hp
  · obtain ⟨t,e,ht⟩ := atID p hp
    exact ⟨t,e,by rw [Member,ht]; exact hp,ht⟩
  · obtain ⟨t,e,ht⟩ := atID p (by omega)
    exact ⟨t,e,by rw [Member,ht]; exact hp,ht⟩
  · obtain ⟨t,e,ht⟩ := atID (64*(p/32)+p%32) (by omega)
    exact ⟨t,e,by simp only [Member,wp,ht]; omega,by simp only [seat,wp,ln,ht]; omega⟩
  · obtain ⟨t,e,ht⟩ := atID (64*(p/32)+32+p%32) (by omega)
    exact ⟨t,e,by simp only [Member,wp,ht]; omega,by simp only [seat,wp,ln,ht]; omega⟩

theorem filled (all : ∀ s : Thread k, s.1 = t.1 → Member s b → Posted H s b m) :
    (plan H t.1 b).Filled () m := by
  intro p hp
  obtain ⟨s,hc,member,seatEq⟩ := seat_onto H.setup t.1 (b := b) hp
  obtain ⟨i,a,u,eq,ev⟩ := all s hc member
  have h := arrives (H := H) (c := s.1) (b := b) ev (by simp [In,fp,ev,arrival,Ev.fp])
  rw [eq,seatEq,hc] at h
  exact ⟨_,h⟩

theorem answer {runs : Thread k → List Rec} {E : Type}
    {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {R : Nat → Prop}
    {X : Exec (ids (Thread k) Nat Nat Loc) {e // D e}}
    (setup : Setup k d) (run : (k.prog d).Runs runs) (exe : (k.prog d).Executes runs G)
    (hang : G.HangAt D R) (clean : ∀ e t q p, D e → G.ev e ≠ .own t q p .fail)
    (sub : G.RestrictsTo D X) (ok : X.Admitted)
    {e : E} {z : {e // D e}}
    (posted : X.ev z = .own t (t,i) 2 (arrival t.1 b u))
    (wait : G.ev e = .own t (t,i) 3 (passage t.1 b u v))
    (all : ∀ s : Thread k, s.1 = t.1 → Member s b →
      Posted (History.done setup run exe hang clean sub ok) s b (turn (runs t) t.1 b i)) :
    G.AnswersLast X e := by
  let H := History.done setup run exe hang clean sub ok
  have h := rules (covered H t.1 b)
  have ha := arrives (H := H) (c := t.1) (b := b) (a := z) posted
    (by change X.In z _; simp [In,fp,posted,arrival,Ev.fp])
  obtain ⟨w,hw⟩ := h.word () ⟨z,.inl ⟨_,_,ha⟩⟩
  have acq : Acquire G e (.past (X.rv z).phase) := by
    rw [show X.rv z = u by simp [rv,acc?,posted,arrival,Op.rv?]]
    exact ⟨t,_,3,_,.cta,v,wait⟩
  refine Plan.Rules.bar_answer (fun _ => trivial) h ok hw rfl (fun l => ?_) ha acq
    (filled (H := H) (t := t) all)
  exact Iff.trans (show G.In e l ↔ X.In z l by simp [In,fp,wait,posted,arrival,passage,Ev.fp])
    (hw.arr z ⟨_,_,ha⟩ l)

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.prior
#print axioms Lachesis.SparseAttention.Named.answer
