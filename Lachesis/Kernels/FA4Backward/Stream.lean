import Kernels.FA4Backward.Heap
import Kernels.MegaMoeEightGpus.OrderCause
import Proofs.Kit.Safety

/-! # The stream, including prefixes and the completed part of a stall

The host gives a direct prerequisite for each earlier launch. Even when
a reduction's local read has no explicit wait, the start of the converter
carries its update to the converter's global load. This also carries the
preprocessing clear to a reduction issued later on the async proxy. -/

namespace Lachesis.Backward
open Front Exec

/-- Keep events already issued, with their thread predecessors. As in
Router.History, a hang contributes its admitted restriction. -/
structure History (S : Launches) where
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  issued : S.prog.Issued runs
  graph : S.prog.ExecutesUpTo runs X
  ok : X.Admitted
  earlier : ∀ {e t i k y}, X.ev e = .own t (t, i) k y → ∀ {m n j z},
    m < i ∨ m = i ∧ n < k → ownAt runs t m n j = some z →
      ∃ a, X.ev a = .own t (t, m) n z

namespace History
variable {S : Launches}

def of {runs} {E : Type} {X : Exec _ E} (hi : S.prog.Issued runs)
    (he : S.prog.Executes runs X) (hx : X.Admitted) : History S :=
  ⟨runs,E,X,hi,he.upTo,hx,fun _ _ _ _ _ _ hm => he.own_event hm⟩

def done {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hi : S.prog.Runs runs) (he : S.prog.Executes runs G) (hang : G.HangAt D R)
    (hp : G.RestrictsTo D X) (hx : X.Admitted) : History S := by
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  refine ⟨runs,_,X,hi.issued,he.performs bef hp,hx,?_⟩
  intro e t i k y hy m n j z hlt hz
  obtain ⟨a,ha⟩ := he.own_event hz
  obtain ⟨_,_,_,_,ro,_⟩ := he
  have hd := bef a e.val e.property (Prog.po_own ro ha (hp.own_iff.mp hy) hlt)
  exact ⟨⟨a, hd⟩, hp.own_iff.mpr ha⟩

variable (H : History S) {a b w : H.E} {t u : S.Thread}

theorem own {e : H.E} {q k x} (he : H.X.ev e = .own t q k x) :
    ∃ i j, q = (t,i) ∧ ownAt H.runs t i k j = some x := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨i,j,rfl,_,hm⟩ := Prog.own_name hn he
  exact ⟨i,j,rfl,hm⟩

theorem po {i m k n x y}
    (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own t (t,m) n y)
    (lt : i < m ∨ i = m ∧ k < n) : H.X.po a b := by
  obtain ⟨_,_,_,_,ro,_⟩ := H.graph
  exact Prog.po_own ro ha hb lt

theorem launch (u : S.Thread) : H.X.launchOf u = u.1.val := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := H.graph
  unfold launchOf
  rw [hc,hl]
  rfl

private theorem entry {t : S.Thread} (h : S.launches[t.1].prereqs ≠ []) :
    (S.prog.env t).code[(S.prog.env t).start.pc]? = some (none,.asyncWait .start) := by
  rcases t with ⟨κ,c,d⟩
  simp only [Launches.prog]
  split
  · next e => exact absurd (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp e).1) h
  · simp only [startAfter,Env.start]
    simp

/-- Even a thread that later fails or stops has the host wait at index 0. -/
theorem first (hn : S.launches[t.1].prereqs ≠ []) {r} (hr : (H.runs t)[0]? = some r) :
    r = ⟨[[.asyncWait .start]],[]⟩ := by
  obtain ⟨_,run⟩ := H.issued.1 t
  cases eq : H.runs t with
  | nil => simp [eq] at hr
  | cons x xs =>
    rw [eq] at run hr
    cases hr
    obtain ⟨z,step,_⟩ := run
    have line := entry hn
    have v : Valid (S.prog.env t) (S.prog.env t).start ⟨[[.asyncWait .start]],[]⟩
        (S.prog.env t).start.adv := by
      unfold Valid; rw [line]
      exact ⟨⟨fun _ => .leftover,fun _ _ => .leftover,fun _ => none⟩,⟨fun _ => 0,fun _ _ _ => none⟩,rfl⟩
    rcases step with h|fail
    · unfold Valid at h
      rw [line] at h
      obtain ⟨_,_,he⟩ := h
      cases he; rfl
    cases fail with
    | error _ _ stuck | unset _ stuck => exact (stuck _ _ v).elim

private theorem start_own {r k x} (hn : S.launches[t.1].prereqs ≠ [])
    (hb : H.X.ev b = .own t r k x) (ns : ¬ H.X.IsStart b) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.po w b := by
  obtain ⟨i,j,rfl,hj⟩ := H.own hb
  simp only [ownAt,Option.bind_eq_some_iff] at hj
  obtain ⟨rec,hr,st,hs,hx⟩ := hj
  cases i with
  | zero =>
    obtain rfl := H.first hn hr
    rcases k with _|k <;> simp at hs
    subst hs
    rcases j with _|j <;> simp at hx
    subst hx
    exact (ns ⟨_,_,_,hb⟩).elim
  | succ i =>
    have h0 : 0 < (H.runs t).length := lt_trans (Nat.succ_pos _) (List.getElem?_eq_some_iff.mp hr).choose
    have start : ownAt H.runs t 0 0 0 = some (.asyncWait .start) := by
      have first := H.first hn (List.getElem?_eq_getElem h0)
      rw [ownAt,List.getElem?_eq_getElem h0,first]; rfl
    obtain ⟨w,hw⟩ := H.earlier hb (.inl (Nat.succ_pos _)) start
    exact ⟨w,hw,H.po hw hb (.inl (Nat.succ_pos _))⟩

theorem starts {r k x} (hn : S.launches[t.1].prereqs ≠ [])
    (hb : H.X.ev b = .own t r k x) (ns : ¬ H.X.IsStart b) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.Later w b := by
  obtain ⟨w,hw,hp⟩ := H.start_own hn hb ns
  exact ⟨w,hw,.inl hp⟩

theorem unit_start {r k i op acc} (hn : S.launches[t.1].prereqs ≠ [])
    (hi : H.X.ev i = .own t r k (.issue op)) (hb : H.X.ev b = .unit i acc) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.Later w b := by
  have ns : ¬H.X.IsStart i := by
    rintro ⟨_,_,_,he⟩
    exact nomatch hi.symm.trans he
  obtain ⟨w,hw,hp⟩ := H.start_own hn hi ns
  exact ⟨w,hw,.inr ⟨i,by rw [Exec.issueOf,hb],hp⟩⟩

theorem prerequisites {c : Call} {A M Q K V : Launched}
    (inv : Invocation c A M Q K V) (hs : S.launches = [A,M,Q,K,V])
    (j : Fin S.launches.length) : S.launches[j].prereqs = List.range j.val := by
  obtain ⟨ha,hm,hq,hk,hv⟩ := inv.stream
  have all (n : Nat) (g : Launched) (hx : S.launches[n]? = some g) :
      g.prereqs = List.range n := by
    rw [hs] at hx
    have hn := (List.getElem?_eq_some_iff.mp hx).choose
    change n < 5 at hn
    interval_cases n <;> simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hx <;>
      rw [← hx] <;> assumption
  exact all j.val _ (List.getElem?_eq_getElem j.isLt)

theorem waits {j : Nat} {c : Call} {A M Q K V : Launched}
    (inv : Invocation c A M Q K V) (hs : S.launches = [A,M,Q,K,V])
    (hw : H.X.ev w = .own t (t,0) 0 (.asyncWait .start))
    (hu : u.1.val = j) (lt : j < t.1.val) : H.X.WaitsFor w u := by
  refine ⟨t,by simp [Exec.thOf,hw],.inl ⟨⟨_,_,_,hw⟩,?_⟩⟩
  rw [Exec.Prereq,H.launch,H.launch]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs)
  rw [List.getElem?_eq_getElem t.1.isLt]
  change u.1.val ∈ S.launches[t.1].prereqs
  rw [prerequisites inv hs,hu]
  exact List.mem_range.mpr lt

/-- A direct edge from any earlier thread or unit to the later data
access. In particular the earlier update need not be in a committed group. -/
theorem visible {c : Call} {A M Q K V : Launched}
    (inv : Invocation c A M Q K V) (hs : S.launches = [A,M,Q,K,V])
    (lt : u.1.val < t.1.val) (ha : H.X.thOf a = some u)
    (hsb : S.launches[t.1].prereqs ≠ [] →
      ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ H.X.Later w b)
    (cta : (H.X.ctaOf b).1 = t.1.val) (plain : H.X.Plain b)
    (np : H.X.proxy b ≠ .tensormap ∧ H.X.proxy b ≠ .texture) : H.X.Cause a b := by
  have hn : S.launches[t.1].prereqs ≠ [] := by
    have he : u.1.val ∈ S.launches[t.1].prereqs := by
      rw [prerequisites inv hs]; exact List.mem_range.mpr lt
    exact List.ne_nil_of_mem he
  obtain ⟨w,hw,l⟩ := hsb hn
  have start : H.X.IsStart w := ⟨_,_,_,hw⟩
  have after : H.X.AfterGrid a w := ⟨_,ha,H.waits inv hs hw rfl lt⟩
  apply after.visible (l.path start.awaits.plain plain).to_reflTransGen _ np
  have ht : H.X.launchAt w = t.1.val := by
    rw [← H.launch t,launchAt,cluOf,ctaOf_own hw]
    rfl
  obtain ⟨_,_,_,_,_,_,clu,_⟩ := H.graph
  rw [ht,launchAt,cluOf,clu]
  exact cta.symm

end History
end Lachesis.Backward

#print axioms Lachesis.Backward.History.visible
