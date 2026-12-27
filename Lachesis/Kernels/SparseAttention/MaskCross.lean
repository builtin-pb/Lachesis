import Kernels.SparseAttention.BankProgram
import Kernels.SparseAttention.MmaProfileCommit
import Proofs.Kit.LemSync

/-! # Crossing either mask barrier in causal order -/

namespace Lachesis.SparseAttention.MaskRole
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {o phase seat i j a b : Nat} {x y : H.E}

private theorem arrives (exe : (k.prog d).Executes H.runs H.X)
    (range : 229576 ≤ o ∧ o < 229624) (h : H.AtTick s i (.arrive o phase seat)) :
    ∃ e v, H.X.ev e = .own s (s,i) 0 (Mma.arrival s.1 o v) := by
  obtain ⟨_,_,_,_,w,path,hr,node,tick⟩ := h
  have pkt := (Bank.packet (H := H) H.setup (H.setup.tasks_jobs H.issued.2.2 s.1) path node).1
  rw [tick] at pkt
  generalize he : w.recd = rec_ at hr pkt
  cases pkt with
  | tick tag =>
    cases tag with
    | @arrive _ _ _ v ho _ =>
      have paid : Bank.pledge o = 0 := by unfold Bank.pledge; split_ifs <;> omega
      have event : ownAt H.runs s i 0 0 = some (Mma.arrival s.1 o v) := by
        rw [own_at hr,paid]
        rfl
      obtain ⟨e,he⟩ := exe.own_event event
      exact ⟨e,v,he⟩
    | complete | tile | commit | rotary | request => omega

private theorem acquired (exe : (k.prog d).Executes H.runs H.X)
    (h : H.AtTick t j (.wait o phase)) :
    ∃ e v, H.X.ev e = .own t (t,j) 1 (Mma.acquired t.1 o phase v) := by
  obtain ⟨_,_,_,_,w,path,hr,node,tick⟩ := h
  have pkt := (Bank.packet (H := H) H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node).1
  rw [tick] at pkt
  generalize he : w.recd = rec_ at hr pkt
  cases pkt with
  | tick tag =>
    cases tag with
    | @wait _ _ u v ho =>
      have event : ownAt H.runs t j 1 0 = some (Mma.acquired t.1 o phase v) := by
        rw [own_at hr]
        rfl
      obtain ⟨e,he⟩ := exe.own_event event
      exact ⟨e,v,he⟩

theorem cross {ls lt : List Loc} {u v : Op Empty .thread}
    (exe : (k.prog d).Executes H.runs H.X) (syn : Mma.Synced H)
    (block : s.1 = t.1) (range : 229576 ≤ o ∧ o < 229624)
    (send : H.AtTick s i (.arrive o phase seat)) (recv : H.AtTick t j (.wait o (phase+1)))
    (left : H.X.ev x = .own s (s,a) 0 (.acc ⟨ls,u⟩))
    (right : H.X.ev y = .own t (t,b) 0 (.acc ⟨lt,v⟩)) (before : a < i) (after : j < b)
    (plain : H.X.tcgen05 x = false) (plain' : H.X.tcgen05 y = false)
    (pa : H.X.proxy x = .generic) (pb : H.X.proxy y = .generic) : H.X.Cause x y := by
  obtain ⟨e,_,he⟩ := arrives exe range send
  obtain ⟨f,_,hf⟩ := acquired exe recv
  have edge := syn.arrive block (by unfold Bank.Cell; omega) send recv e f _ _ he hf
  refine LemSync.sync_cause H.ok (exe.access_order left he (.inl before) ?_ ?_)
    edge (not_restrictedFence_acc he) (not_restrictedFence_acc hf)
    (exe.access_order hf right (.inl after) ?_ ?_) pa pb
  · rw [plain,tcgen05,he]; rfl
  · rw [allocator,plain]; rfl
  · rw [plain',tcgen05,hf]; rfl
  · rw [allocator,tcgen05,hf]; rfl

end Lachesis.SparseAttention.MaskRole
#print axioms Lachesis.SparseAttention.MaskRole.cross
