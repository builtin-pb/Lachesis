import Kernels.SparseAttention.MemoryOrdinal
import Kernels.SparseAttention.BankStartBound

/-! # A performed Tensor Core after-fence inside one marked interval -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {q last : Tree} {s : Cursor} {m n i j : Nat} {a : MbOp}
    {e : Env Nat Loc} {rs : List Rec} {ts : List (Option Tree.Item)}

private def After (rs : List Rec) (i : Nat) :=
  ∃ l ≥ i, ∃ r, rs[l]? = some r ∧ r.own = [[.fence .tcAfter]]

private theorem After.cons {r : Rec} (h : After rs i) : After (r::rs) (i+1) := by
  obtain ⟨l,le,y,hy,eq⟩ := h
  exact ⟨l+1,by omega,y,hy,eq⟩

private theorem After.tail {r : Rec} (h : After rs 0) : After (r::rs) 0 := by
  obtain ⟨l,_,y,hy,eq⟩ := h
  exact ⟨l+1,by omega,y,hy,eq⟩

private theorem Cursor.seen_first {r : Rec}
    (h : (s.step none r).seen = true) : s.seen = true ∨ r.own = [[.fence .tcAfter]] := by
  simp only [step,Bool.or_eq_true] at h
  rcases h with h|h
  · right
    unfold isAfter at h
    split at h
    · assumption
    · contradiction
  · exact .inl h

private theorem Cursor.span (path : (Tree.plan e).Path m q rs ts n last)
    (mark : (s.scan ts).mark = some a) (seen : (s.scan ts).seen = true) :
    (s.mark = some a ∧ (s.seen = true ∨ After rs 0)) ∨
    ∃ j, ∃ x : Tree.Item, ts[j]? = some (some x) ∧ x.act.tick = some a ∧ After rs (j+1) := by
  induction path generalizing s with
  | nil => exact .inl ⟨mark,.inl seen⟩
  | skip h _ _ => cases h
  | @does m q r tag _ _ rs ts _ _ h _ ih =>
    let z := match tag with | none => s | some x => s.step x.act.tick x.recd
    change (z.scan ts).mark = some a at mark
    change (z.scan ts).seen = true at seen
    rcases ih mark seen with ⟨hm,found⟩|⟨j,x,hx,ht,f⟩
    · cases tag with
      | none => exact .inl ⟨hm,found.imp_right After.tail⟩
      | some x =>
        obtain ⟨_,_,_,node,_⟩ := h
        obtain rfl := node.2.2.1
        simp only [z] at hm found
        cases e : x.act.tick with
        | none =>
          rw [e] at hm found
          refine .inl ⟨hm,?_⟩
          rcases found with fs|fs
          · rcases seen_first fs with good|at0
            · exact .inl good
            · exact .inr ⟨0,le_rfl,_,rfl,at0⟩
          · exact .inr fs.tail
        | some b =>
          rw [e] at hm found
          have hba : b = a := Option.some.inj hm
          subst b
          exact .inr ⟨0,x,rfl,e,(found.resolve_left (by simp [step,reset])).cons⟩
    · exact .inr ⟨j+1,x,hx,ht,f.cons⟩

def Entered (H : History k d) (t : Thread k) (i : Nat) (s : Cursor) : Prop :=
  ∀ a, s.mark = some a → s.seen = true →
    ∃ j l r, H.AtTick t j a ∧ j < l ∧ l < i ∧
      (H.runs t)[l]? = some r ∧ r.own = [[.fence .tcAfter]]

theorem entered (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
    ((H.runs t).take i) ts m last) : Entered H t i (Cursor.scan ⟨none,0,0,false⟩ ts) := by
  intro a mark seen
  obtain ⟨j,x,hx,ht,l,lo,r,hr,eq⟩ := (Cursor.span path mark seen).resolve_left (by simp)
  obtain ⟨hx,he,_,next,pre,_⟩ := Tree.position path hx
  rw [List.getElem?_take] at hr hx
  split at hr
  · rename_i low
    rw [ite_eq_left (by omega)] at hx
    rw [List.take_take,min_eq_left (by omega)] at pre
    exact ⟨j,l,r,⟨_,_,_,_,_,pre,hx,⟨rfl,rfl,rfl,he⟩,ht⟩,lo,low,hr,eq⟩
  · contradiction

theorem Entered.event {p : Nat} {x : Ev Loc} {u : H.E}
    (ent : Entered H t i s) (mark : s.mark = some a) (seen : s.seen = true)
    (head : H.X.ev u = .own t (t,i) p x) :
    ∃ j f l, H.AtTick t j a ∧ j < l ∧ l < i ∧ H.X.ev f = .own t (t,l) 0 (.fence .tcAfter) := by
  obtain ⟨j,l,r,tick,lo,hi,hr,eq⟩ := ent a mark seen
  have own : ownAt H.runs t l 0 0 = some (.fence .tcAfter) := by rw [own_at hr,eq]; rfl
  obtain ⟨f,hf⟩ := H.earlier head (.inl hi) own
  exact ⟨j,f,l,tick,lo,hi,hf⟩

theorem Entered.after {p : Nat} {x : Ev Loc} {u : H.E}
    (clock : Bank.Clock H) (ent : Entered H t i s) (mark : s.mark = some a)
    (cell : Bank.Cell a.offset) (seen : s.seen = true) (head : H.X.ev u = .own t (t,i) p x) :
    ∃ f l, H.start t ≤ l ∧ l < i ∧ H.X.ev f = .own t (t,l) 0 (.fence .tcAfter) := by
  obtain ⟨j,f,l,tick,lo,hi,hf⟩ := ent.event mark seen head
  have low := clock.later ((H.past_of head).mono (by omega)) tick cell
  exact ⟨f,l,by omega,hi,hf⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Entered.after
