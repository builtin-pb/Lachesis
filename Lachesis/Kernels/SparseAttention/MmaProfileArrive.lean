import Kernels.SparseAttention.Performed
import Kernels.SparseAttention.OutputFence
import Kernels.SparseAttention.MmaProfileSync

/-! # An arrival in a producing lane followed by a matrix issue

The wait is an acquire in the second stage of the wait record. The
after-fence bridges from that ordinary acquire into Tensor Core order. -/

namespace Lachesis.SparseAttention.Mma
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {m n i j o phase seat f b : Nat} {xs ys : List Tree.Item} {p q : Nat → Nat}
    {e a w u : H.E} {op : AsyncOp} {kind : Fence}

def arrival (c o : Nat) (v : Val) : Ev Loc :=
  .acc ⟨mb c o,.rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩

def acquired (c o n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨mb c o,.read (.strong .acquire .cta) (.wait (.parity (n%2 == 0))) v⟩

def Arrived (H : History k d) (s t : Thread k) (i j o n : Nat) : Prop :=
  ∀ a w x y, H.X.ev a = .own s (s,i) 0 (arrival s.1 o x) →
    H.X.ev w = .own t (t,j) 1 (acquired t.1 o n y) → H.X.Sync a w

theorem getFence (exe : (k.prog d).Executes H.runs H.X)
    (placed : Tree.Positions (H.runs t) ys q)
    (site : Soft.Site ys j m (Tree.fence kind .done)) :
    ∃ e, H.X.ev e = .own t (t,q j) 0 (.fence kind) := by
  obtain ⟨_,_,hr,obs,_⟩ := site.record placed
  exact exe.own_event (j := 0) (by rw [own_at hr,obs.effect]; rfl)

theorem getWait (exe : (k.prog d).Executes H.runs H.X)
    (placed : Tree.Positions (H.runs t) ys q)
    (site : Soft.Site ys j m (Tree.wait t.1 o phase .done)) :
    ∃ w y, H.X.ev w = .own t (t,q j) 1 (acquired t.1 o phase y) := by
  obtain ⟨x,_,hr,obs,_⟩ := site.record placed
  have own : ownAt H.runs t (q j) 1 0 = some (acquired t.1 o phase (x.told.own 1)) := by
    rw [own_at hr,obs.effect]; rfl
  obtain ⟨w,ev⟩ := exe.own_event own
  exact ⟨w,_,ev⟩

theorem getArrival (exe : (k.prog d).Executes H.runs H.X)
    (placed : Tree.Positions (H.runs s) xs p)
    (site : Soft.Site xs i m (Tree.arrive s.1 o phase seat 0 .done)) :
    ∃ a x, H.X.ev a = .own s (s,p i) 0 (arrival s.1 o x) := by
  obtain ⟨x,_,hr,obs,_⟩ := site.record placed
  have own : ownAt H.runs s (p i) 0 0 = some (arrival s.1 o (x.told.own 0)) := by
    rw [own_at hr,obs.effect]; rfl
  obtain ⟨a,ev⟩ := exe.own_event own
  exact ⟨a,_,ev⟩

theorem entered {before j' : Nat} {y : Val}
    (exe : (k.prog d).Executes H.runs H.X)
    (placed : Tree.Positions (H.runs t) ys q)
    (wait : H.X.ev w = .own t (t,q j) 1 (acquired t.1 o phase y))
    (after : Soft.Site ys j' m (Tree.fence .tcAfter .done))
    (head : H.X.ev u = .own t (t,before) 0 (.issue op))
    (tc : op.tcgen05 = true) (lt : j < j') (next : q j' < before) :
    H.X.BasePath w u := by
  obtain ⟨ef,hf⟩ := getFence exe placed after
  have first := CausalPo.of (H.po wait hf (.inl (placed.mono lt)))
    (.inr (.inr (.inl (by rw [tcAfterFence,hf])))) (allocator_read wait)
  have last := CausalPo.of (H.po hf head (.inl next)) (.inl (by rw [tcgen05,tcgen05,hf,head]; exact tc.symm))
    (allocator_fence hf)
  exact first.base.trans last.base

theorem Arrived.cross {m' : Nat}
    (sync : Arrived H s t (p i) (q j) o (phase+1))
    (exe : (k.prog d).Executes H.runs H.X)
    (ps : Tree.Positions (H.runs s) xs p) (pt : Tree.Positions (H.runs t) ys q)
    (fence : H.X.ev e = .own s (s,p f) 0 (.fence kind))
    (fl : kind = .tcBefore ∨ kind = .proxy (.sp .shared)) (lt : f < i)
    (arrive : Soft.Site xs i m (Tree.arrive s.1 o phase seat 0 .done))
    (wait : Soft.Site ys j n (Tree.wait t.1 o (phase+1) .done))
    (after : Soft.Site ys (j+2) m' (Tree.fence .tcAfter .done))
    (head : H.X.ev u = .own t (t,b) 0 (.issue op)) (tc : op.tcgen05 = true)
    (next : q (j+2) < b) : H.X.BasePath e u := by
  obtain ⟨a,_,ea⟩ := getArrival exe ps arrive
  obtain ⟨w,_,ew⟩ := getWait exe pt wait
  have give := CausalPo.of (H.po fence ea (.inl (ps.mono lt))) (by
    rcases fl with rfl | rfl
    · exact .inr (.inl (by rw [tcBeforeFence,fence]; rfl))
    · exact .inl (by rw [tcgen05,tcgen05,fence,ea]; rfl)) (allocator_fence fence)
  have relay := (sync a w _ _ ea ew).base (not_restrictedFence_acc ea) (not_restrictedFence_acc ew)
  exact (give.base.trans relay).trans (entered exe pt ew after head tc (by omega) next)

end Lachesis.SparseAttention.Mma
