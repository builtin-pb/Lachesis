import Kernels.AllReduce.TransferShape
import Proofs.Kit.Safety

/-! # Validity of numeric accesses

All data reads and updates get a number by the workspace and tensor
invariants. A copy's output is the number seen by its source read. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {e f : H.E}

def dataByte (v : Loc) : Bool := v matches Loc.heap .. | Loc.byte ..

structure Sound (H : History S C) (e : H.E) : Prop where
  defined : ∀ op ∈ H.X.acc? e, op.2.defined
  phase : ¬H.X.mbUpdate e
  free : H.X.Writes e → (H.X.wv e).owed = false
  plain : ∀ {o v}, dataByte v →
    H.X.In e (o,v) → (H.X.wv e).obj = false

namespace Sound

private theorem numeric {p} {a : Op H.E p} (op : H.X.acc? e = some ⟨p,a⟩)
    (defined : a.defined) (phase : ¬H.X.mbUpdate e) (num : ∃ n, H.X.wv e = .num n) :
    H.Sound e := by
  obtain ⟨n,h⟩ := num
  refine ⟨?_,phase,fun _ => by rw [h]; rfl,fun _ _ => by rw [h]; rfl⟩
  intro b mem
  simp only [Option.mem_def,op,Option.some.injEq] at mem
  subst b
  exact defined

theorem data (fed : H.X.Fed) (no : ¬H.X.IsInit e) {p} {a : Op H.E p}
    (op : H.X.acc? e = some ⟨p,a⟩) (h : ordinary a) : H.Sound e := by
  have value (read : a.reads) (plain : a.obj = false) : ∃ n, H.X.rv e = .num n :=
    fed.value H.ok (by rw [Exec.Reads,op]; exact read) (by rw [obj,op]; exact plain)
  cases a with
  | read s u v =>
    have plain : (Op.read (R:=H.E) s u v).obj = false := by
      cases u with
      | test c | wait c => exact h.1
      | _ => rfl
    obtain ⟨n,hn⟩ := value rfl plain
    simp only [rv,op,Option.bind_some,Op.rv?,Option.getD_some] at hn
    subst v
    apply numeric op
    · cases u with
      | test c | wait c => exact h.2 n
      | _ => rfl
    · simp [mbUpdate,upd?,op]
    · cases ev : H.X.ev e with
      | init => exact (no ⟨_,_,ev⟩).elim
      | _ => exact ⟨0,by rw [wv,ev,op]⟩
  | write s n =>
    apply numeric op rfl (by simp [mbUpdate,upd?,op])
    cases ev : H.X.ev e with
    | init => exact (no ⟨_,_,ev⟩).elim
    | _ => exact ⟨n,by rw [wv,ev,op]⟩
  | rmw s u b v =>
    cases u <;> try exact h.elim
    obtain ⟨n,hn⟩ := value rfl rfl
    simp only [rv,op,Option.bind_some,Op.rv?,Option.getD_some] at hn
    subst v
    apply numeric op rfl (by simp [mbUpdate,upd?,op])
    cases ev : H.X.ev e with
    | init => exact (no ⟨_,_,ev⟩).elim
    | _ => simp [wv,ev,op,Upd.eval]
  | _ => exact h.elim

theorem copy (fed : H.X.Fed) {i ls ls' v}
    (src : H.X.ev f = .unit i ⟨ls,.read .weak (.feed .src) v⟩)
    (dst : H.X.ev e = .unit i ⟨ls',.copy f⟩) : H.Sound e := by
  obtain ⟨n,h⟩ := fed.value H.ok (r:=f)
    (by simp [Exec.Reads,acc?,src,Op.reads]) (by simp [obj,acc?,src,Op.obj])
  have op : H.X.acc? e = some ⟨.unit,.copy f⟩ := by rw [acc?,dst]
  exact numeric op rfl (by simp [mbUpdate,upd?,op]) ⟨n,by rw [wv,dst,op]; exact h⟩

end Sound

end Lachesis.AllReduce.History
