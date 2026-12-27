import Kernels.SparseAttention.MemoryRegion
import Kernels.SparseAttention.GrantHandle
import Kernels.SparseAttention.Secure

/-! # Each handle read follows its unique CTA writer -/

namespace Lachesis.SparseAttention.Grant.Handle
open Front Progress History Exec

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {o i j c : Nat} {e x : H.E}

inductive AccessAt (H : History k d) (c : Nat) (e : H.E) : Prop
  | write {t : Thread k} {i : Nat} {u : Told} {p : Pick} {n : Nat}
      (hc : t.1.val = c) (hw : wp t = 2) (hl : ln t = 0)
      (hr : (H.runs t)[i]? = some (grantRecord t u p))
      (ev : H.X.ev e = .own t (t,i) 4 (.acc ⟨handle t.1,.write .weak n⟩)) : AccessAt H c e
  | read {t : Thread k} {i j : Nat} {b : H.E} {v y : Val}
      (hc : t.1.val = c) (hw : wp t = 2) (lt : j < i)
      (hb : H.X.ev b = .own t (t,j) 1 (awaited t v))
      (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨handle t.1,.read .weak .ret y⟩)) : AccessAt H c e

private theorem block (member : sm c o ∈ handle t.1) : t.1.val = c := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp member
  unfold sm at eq
  cases eq
  rfl

theorem locate (ho : range o) (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e)
    (hit : H.X.In e (sm c o)) : AccessAt H c e := by
  obtain ⟨t,i,r,_,hr,_,at_,touch⟩ := Bank.accessible ni hm hit
  obtain ⟨hw,⟨u,v,rfl⟩|⟨⟨r,mem,seen⟩,y,rfl⟩⟩ := at_handle hr at_.past ho touch
  · cases at_ with
    | unit _ _ hs _ => simp [grantRecord] at hs
    | @own p j a he hs =>
      have inside : sm c o ∈ a.fp := by simpa [In,Exec.fp,he,Ev.fp] using hit
      by_cases hl : ln t = 0
      · rcases p with _|_|_|_|_|_|_|p <;> rcases j with _|_|j <;>
          simp [grantRecord,Tree.met,Tree.allocTail,hl] at hs
        all_goals subst a; dsimp only at inside
        all_goals try solve | simp only [Memory.no_rectangle] at inside
        all_goals try solve | simp [sm] at inside
        exact .write (block (t := t) inside) hw hl hr he
      · simp [Bank.Touch,grantRecord,Tree.met,Tree.allocTail,hl,sm] at touch
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_take] at hj
    split at hj
    swap
    · contradiction
    obtain ⟨v,hv⟩ := seen
    obtain ⟨b,hb⟩ := at_.past j (by assumption) j le_rfl (p := 1) (q := 0)
      (z := awaited t v) (by rw [own_at hj]; exact hv)
    cases at_ with
    | unit _ _ hs _ => simp at hs
    | @own p l a he hs =>
      rcases p with _|p <;> rcases l with _|l <;>simp at hs
      subst a
      have inside : sm c o ∈ handle t.1 := by simpa [In,Exec.fp,he,Ev.fp] using hit
      exact .read (block (t := t) inside) hw (by assumption) hb he

theorem AccessAt.unique (a : AccessAt H c e) (b : AccessAt H c x)
    (we : H.X.Writes e) (wx : H.X.Writes x) : e = x := by
  cases a with
  | read _ _ _ _ he => rw [Writes,he,acc?,he] at we;cases we
  | write hc hw hl hr he =>
    cases b with
    | read _ _ _ _ hx => rw [Writes,hx,acc?,hx] at wx;cases wx
    | write hc' hw' hl' hr' hx =>
      obtain rfl := same_leader (hc'.trans hc.symm) (hw'.trans hw.symm) (hl'.trans hl.symm)
      obtain rfl := grant_index hr hr'
      exact CLC.one_own he hx hr ⟨_,by simp [grantRecord,Tree.allocTail,Tree.met,hl]; rfl⟩

theorem AccessAt.data (site : AccessAt H c e) : H.X.Data e := by
  cases site with
  | write _ _ _ _ he => exact Data.write he
  | read _ _ _ _ he => exact Data.read he

theorem AccessAt.number (site : AccessAt H c e) (we : H.X.Writes e) : ∃ n, H.X.wv e = .num n := by
  cases site with
  | write _ _ _ _ he => exact ⟨_,by rw [wv,acc?,he]; rfl⟩
  | read _ _ _ _ he => rw [Writes,he,acc?,he] at we; cases we

end Lachesis.SparseAttention.Grant.Handle
#print axioms Lachesis.SparseAttention.Grant.Handle.locate
