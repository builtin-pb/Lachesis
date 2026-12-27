import Kernels.SparseAttention.CancelResult
import Kernels.SparseAttention.Cursor

/-! # Walking across a full scheduler response

The walk may be cut at any of the three visible actions. After a cut
on the load itself the value is known only if that load has happened. -/

namespace Lachesis.SparseAttention.History
open Front Shield CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {start : Thread k → Nat} {i j n m seat raw : Nat} {q : Tree} {r : Rec}

theorem receipt_step (hr : (H.runs t)[i]? = some r) :
    ((H.runs t).take (i+1)).countP (receipt t.1) =
    ((H.runs t).take i).countP (receipt t.1) + (if receipt t.1 r then 1 else 0) := by
  rw [List.take_add_one,hr,List.countP_append]
  simp [List.countP_cons]

theorem receipt_same (le : i ≤ j)
    (quiet : ∀ l, i ≤ l → l < j → ∀ r, (H.runs t)[l]? = some r → receipt t.1 r = false) :
    ((H.runs t).take j).countP (receipt t.1) =
    ((H.runs t).take i).countP (receipt t.1) := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [List.take_add_one,List.countP_append,ih (fun l lo hi => quiet l lo (by omega))]
    cases he : (H.runs t)[j]? with
    | none => simp
    | some r => simp [List.countP_cons,quiet _ le (by omega) _ he]

theorem receipt_skip (le : i ≤ j)
    (silent : ∀ l, i ≤ l → l < j → (H.runs t)[l]? = some ⟨[],[]⟩) :
    ((H.runs t).take j).countP (receipt t.1) =
    ((H.runs t).take i).countP (receipt t.1) := by
  apply receipt_same le
  intro l lo hi r hr
  rw [silent _ lo hi] at hr
  cases hr
  rfl

theorem receipt_pre (A : Started H start) (hi : i ≤ start t) (past : H.Past t i) :
    ((H.runs t).take i).countP (receipt t.1) = 0 := by
  refine (receipt_same (i := 0) (H := H) (t := t) (Nat.zero_le i) ?_).trans rfl
  intro l _ hl r hr
  rcases (A.pre (past.mono hl.le) (hl.trans_le hi) hr).2 with hu|⟨_,rfl⟩
  · exact no_receipt (by rintro st hs a ha _ hl c p rfl; exact hu.1 st hs a ha c p hl)
  rfl

theorem Cursor.response (A : Started H start)
    (hc : H.Cursor t i m (Tree.response t.1 n seat raw q))
    (hn : ((H.runs t).take i).countP (receipt t.1) = n)
    (task : (tasks k H.runs t.1)[n]? = some raw)
    (le : i ≤ j) (hr : (H.runs t)[j]? = some r) (visible : r ≠ ⟨[],[]⟩) (past : H.Past t j) :
    (∃ u v, r = waitRec t.1 229624 (n+1) u v) ∨
    (∃ v, r = toldRec t.1 v ∧ (H.Here t j → v = .num raw)) ∨
    (∃ v, r = arriveRec t.1 229632 0 v) ∨
    ∃ l, i+3 ≤ l ∧ l ≤ j ∧ H.Cursor t l m q ∧
      ((H.runs t).take l).countP (receipt t.1) = n+1 := by
  rw [Tree.response,Tree.wait,Tree.record] at hc
  obtain ⟨l,x,lo,hi,skip,_,hx,site,cont⟩ := hc.seek le hr visible
  have eq : x.recd = waitRec t.1 229624 (n+1) (x.told.own 0) (x.told.own 1) := site.2.2.2
  rcases hi.eq_or_lt with rfl | lt
  · rw [hr] at hx
    exact .inl ⟨_,_,(Option.some.inj hx).trans eq⟩
  right
  have hcount : ((H.runs t).take (l+1)).countP (receipt t.1) = n := by
    rw [receipt_step hx,receipt_skip lo skip,hn,eq]
    rfl
  have good : x.Good := by rw [Tree.Item.Good,site.2.1,eq]; exact ⟨rfl,trivial⟩
  have hnext : H.Cursor t (l+1) m (Tree.fixed 16 [smBytesAt t.1 230688 16] (fun _ => raw)
      (Tree.arrive t.1 229632 n seat 0 q)) := cont good
  rw [Tree.fixed] at hnext
  obtain ⟨a,y,low,high,quiet,_,hy,node,step⟩ := hnext.seek lt hr visible
  have tell : y.recd = toldRec t.1 (y.told.own 0) := node.2.2.2
  have count := (receipt_skip low quiet).trans hcount
  rcases high.eq_or_lt with eq' | lta
  · subst j
    rw [hr] at hy
    refine .inl ⟨_,(Option.some.inj hy).trans tell,fun here => ?_⟩
    obtain ⟨e,he⟩ := here a le_rfl (p := 0) (q := 0)
      (z := loaded t.1 (y.told.own 0)) (by rw [own_at hr,Option.some.inj hy,tell]; rfl)
    obtain ⟨_,ht,hv⟩ := A.clock.read_task he count (List.getElem?_eq_some_iff.mp task).1
    rw [task] at ht
    cases ht
    exact hv
  right
  have hcount' : ((H.runs t).take (a+1)).countP (receipt t.1) = n+1 := by
    rw [receipt_step hy,count,tell,receipt_load]; rfl
  have after : H.Cursor t (a+1) m (Tree.arrive t.1 229632 n seat 0 q) :=
    step (A.good hy (past a lta) node count task)
  rw [Tree.arrive,Tree.record] at after
  obtain ⟨b,z,lb,hb,zero,_,hz,at_,more⟩ := after.seek lta hr visible
  have arrive : z.recd = arriveRec t.1 229632 0 (z.told.own 0) := at_.2.2.2
  rcases hb.eq_or_lt with rfl | ltb
  · rw [hr] at hz
    exact .inl ⟨_,(Option.some.inj hz).trans arrive⟩
  have done_ : z.Good := by rw [Tree.Item.Good,at_.2.1,arrive]; exact ⟨rfl,trivial⟩
  refine .inr ⟨b+1,by omega,ltb,more done_,?_⟩
  rw [receipt_step hz,receipt_skip lb zero,hcount',arrive]
  rfl

end Lachesis.SparseAttention.History
