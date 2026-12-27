import Kernels.SparseAttention.MemoryBasic
import Kernels.SparseAttention.BankClock

/-! # Recovering actual ordinal counts from a cursor

The counts refer to raw records of the same lane. Splitting the
action path at the last tick keeps the silent records in each slice,
so the recovered index is the one used by H.AtTick. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {q last : Tree} {s : Cursor} {m n i j : Nat} {a : MbOp}
    {e : Env Nat Loc} {rs : List Rec} {ts : List (Option Tree.Item)}

namespace Cursor

def scan (s : Cursor) (ts : List (Option Tree.Item)) : Cursor :=
  ts.foldl (fun z x => match x with
    | none => z
    | some a => z.step a.act.tick a.recd) s

private theorem recover (path : (Tree.plan e).Path m q rs ts n last)
    (mark : (s.scan ts).mark = some a) :
    (s.mark = some a ∧ (s.scan ts).issues = s.issues + rs.countP isIssue ∧
      (s.scan ts).stores = s.stores + rs.countP isStore ∧ ticks ts = []) ∨
    ∃ j, ∃ x : Tree.Item, ts[j]? = some (some x) ∧ x.act.tick = some a ∧
      (s.scan ts).issues = (rs.drop (j+1)).countP isIssue ∧
      (s.scan ts).stores = (rs.drop (j+1)).countP isStore ∧ ticks (ts.drop (j+1)) = [] := by
  induction path generalizing s with
  | nil => exact .inl ⟨mark,rfl,rfl,rfl⟩
  | skip h _ _ => cases h
  | @does m q r tag _ _ rs ts _ _ h _ ih =>
    let z := match tag with | none => s | some x => s.step x.act.tick x.recd
    change (z.scan ts).mark = some a at mark
    change (s.mark = some a ∧ (z.scan ts).issues = _ ∧ (z.scan ts).stores = _ ∧ _) ∨
      ∃ j : Nat, ∃ x : Tree.Item, _ ∧ _ ∧ (z.scan ts).issues = _ ∧ (z.scan ts).stores = _ ∧ _
    rcases ih mark with ⟨hm,hi,hw,dry⟩|⟨j,x,hx,ht,hi,hw,dry⟩
    · cases tag with
      | none =>
        obtain ⟨rfl,_,_⟩ := h
        exact .inl ⟨hm,by simpa [List.countP_cons,isIssue] using hi,
          by simpa [List.countP_cons,isStore] using hw,dry⟩
      | some x =>
        obtain ⟨_,_,_,node,_⟩ := h
        obtain rfl := node.2.2.1
        simp only [z] at hm hi hw
        cases e : x.act.tick with
        | none =>
          simp only [z,e,step] at hm hi hw ⊢
          refine .inl ⟨hm,?_,?_,by simpa [ticks,e] using dry⟩
          · rw [List.countP_cons,hi]
            cases isIssue x.recd <;> simp; omega
          · rw [List.countP_cons,hw]
            cases isStore x.recd <;> simp; omega
        | some b =>
          rw [e] at hm hi hw
          simp only [z,e]
          have hba : b = a := Option.some.inj hm
          subst b
          exact .inr ⟨0,x,rfl,e,by simpa [step,reset] using hi,by simpa [step,reset] using hw,dry⟩
    · exact .inr ⟨j+1,x,hx,ht,hi,hw,dry⟩

end Cursor

def Prior (H : History k d) (t : Thread k) (i : Nat) (s : Cursor) : Prop :=
  ∀ a, s.mark = some a → ∃ j < i, H.AtTick t j a ∧
    s.issues = (((H.runs t).take i).drop (j+1)).countP Cursor.isIssue ∧
    s.stores = (((H.runs t).take i).drop (j+1)).countP Cursor.isStore ∧
    (Bank.Cell a.offset → Bank.place H t i = Bank.place H t j + 1)

theorem prior (clock : Bank.Clock H) (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
    ((H.runs t).take i) ts m last) : Prior H t i (Cursor.scan ⟨none,0,0,false⟩ ts) := by
  intro a mark
  obtain ⟨j,x,hx,ht,hi,hw,dry⟩ := (Cursor.recover path mark).resolve_left (by simp)
  obtain ⟨hr,he,_,next,pre,_⟩ := Tree.position path hx
  rw [List.getElem?_take] at hr
  split at hr
  · rename_i low
    rw [List.take_take,min_eq_left low.le] at pre
    refine ⟨j,low,⟨_,_,_,_,_,pre,hr,⟨rfl,rfl,rfl,he⟩,ht⟩,hi,hw,?_⟩
    intro cell
    have split : ticks ts = ticks (ts.take j) ++ [a] := by
      calc
        _ = ticks (ts.take (j+1) ++ ts.drop (j+1)) := by rw [List.take_append_drop]
        _ = _ := by
          rw [List.take_add_one,hx,Option.toList_some]
          simp only [ticks] at dry
          simp [ticks,ht,dry]
    have keep : Bank.kept a = true := decide_eq_true cell.2
    rw [Bank.place,Bank.place,(clock.packets t).count path,(clock.packets t).count pre,split]
    simp [keep]
  · contradiction

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.prior
