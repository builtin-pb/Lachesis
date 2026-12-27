import Kernels.SparseAttention.BankSignal
import Kernels.SparseAttention.MemoryCommit

/-! # Initialization precedes the first read

For a Tensor Core signal, follow the ordinary wait to the after-fence
and then follow Tensor Core order to the commit issue. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
  {i j m n o p s : Nat} {e a q : H.E} {v : Val} {x : Ev Loc}

def Begun (H : History k d) (t : Thread k) (o : Nat) (e : H.E) : Prop :=
  ∃ (u : Thread k) (l : Nat) (z : H.E) (b : MbCount),
    u.1 = t.1 ∧ Fresh H u l o z b ∧ H.X.Cause z e

theorem ready {a : MbOp} (C : Clock H) (site : H.AtTick t i a)
    (ho : a.offset = w.val) (he : H.X.ev e = .own t (t,i) j x)
    (ordinary : H.X.tcgen05 e = false) (generic : H.X.proxy e = .generic) :
    Begun H t w.val e := by
  obtain ⟨u,b,hc,hb⟩ := owner H t.1 w
  have le := C.later (H.past_of he) site (ho.symm ▸ w.2.1)
  obtain ⟨l,z,hi,hr,hz,path⟩ := History.seed_path le he ordinary hc hb
  exact ⟨_,_,_,_,hc,⟨hi,hr,hz⟩,H.ok.base_cause path (proxy_own hz nofun) generic⟩

private theorem issue_kind {op : AsyncOp} (C : Clock H)
    (site : H.AtTick t i (.arrive o m s))
    (head : H.X.ev a = .own t (t,i) 0 (.issue op)) :
    op.tcgen05 = false ∨ op = .commit := by
  obtain ⟨_,l,eq,ho⟩ := H.own head
  cases eq
  obtain ⟨_,hr,tag,_⟩ := C.tag site
  rw [own_at hr] at ho
  cases tag <;> rcases l with _|l <;> simp [Shield.arriveRec,Shield.askRec,tileRec] at ho
  all_goals subst op; first | exact .inl rfl | exact .inr rfl

private theorem reached_commit (C : Clock H)
    (head : H.X.ev a = .own t (t,i) 0 (.issue .commit)) {b : MbCount}
    (hc : u.1 = t.1) (hb : (o,b) ∈ History.bank u) :
    ∃ l z, Fresh H u l o z b ∧ H.X.BasePath z a := by
  obtain ⟨f,j,_,lt,hf,x,m,y,le,low,hx,nt⟩ := Memory.commit_after C head
  obtain ⟨l,z,hi,hr,hz,path⟩ := History.seed_path le hx nt hc hb
  have xf : H.X.CausalPo x f := ⟨H.po hx hf (.inl low),by simp [allocator,nt],
    .inr (.inr (.inl (by simp [tcAfterFence,hf])))⟩
  have fa : H.X.CausalPo f a := ⟨H.po hf head (.inl lt),by simp [allocator,Exec.acc?,hf],
    .inl (by rw [tcgen05,hf,tcgen05,head];rfl)⟩
  exact ⟨_,_,⟨hi,hr,hz⟩,path.trans (xf.base.trans fa.base)⟩

theorem Seat.begun (C : Clock H) (h : Seat H t i w.val m p e s) :
    Begun H t w.val e := by
  have plain := h.pay.update.plain
  have ob := (h.pay.update.modifies (Ring2.Mode.upd_obj ..)).obj
  cases h.pay with
  | own he _ => exact ready C h.site rfl he plain (proxy_own he nofun)
  | @signal a op _ v head he =>
    obtain ⟨u,b,hc,hb⟩ := owner H t.1 w
    have init : ∃ l z, Fresh H u l w.val z b ∧ H.X.BasePath z a := by
      rcases issue_kind C h.site head with ho|rfl
      · have le := C.later (H.past_of head) h.site w.2.1
        obtain ⟨l,z,hi,hr,hz,path⟩ := History.seed_path le head (by simp [tcgen05,head,ho]) hc hb
        exact ⟨l,z,⟨hi,hr,hz⟩,path⟩
      · exact reached_commit C head hc hb
    obtain ⟨l,z,hz,path⟩ := init
    exact ⟨_,_,_,_,hc,hz,.inr (.inr (.inr ⟨⟨_,_,_,_,_,hz.ev⟩,ob,_,by simp [issueOf,he],path.reach⟩))⟩

end Lachesis.SparseAttention.Bank
