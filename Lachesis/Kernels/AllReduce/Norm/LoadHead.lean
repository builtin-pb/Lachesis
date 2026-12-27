import Kernels.AllReduce.Norm.LoadShape
import Kernels.AllReduce.Push.Trigger

/-! # Computing the shared bases, notifying the next launch and reading the turn -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x u i : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}

def bases (C : Calls) (r n x u : ℕ) (v : VectorRead) : Regs :=
  [(16,7168),(26,15616),(27,29952),(30,C.place (8+r)+32),(33,v.get 2),(37,C.buffer r r)] ++
    atGrid n x u (C.place (8+r)) (v.get 0) (v.get 1) (v.get 2) (v.get 3)

def readActs (κ : Fin S.launches.length) (C : Calls) (r i : ℕ) (v : VectorRead) (first : Bool) : Actions :=
  [(i+4,argumentRead (S:=S) κ 588 4 (.num 7168)),
   (i+16,⟨[[.launchDependents first]],[]⟩),
   (i+17,argumentRead (S:=S) κ 640 8 (.num (C.place (8+r)))),
   (i+20,readVec (heapVec κ.val 8 0 4 4) .weak v.told),
   (i+23,argumentRead (S:=S) κ 560 8 (.num (C.buffer r r)))]

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem read_bases (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (p : T.Walk i i 0 0 (initial [x,896,u,0,0,n,1,1,1,0,0,1]) []) :
    ∃ v first, T.Walk i (i+24) 24 0 (bases C r n x u v) (readActs (S:=S) t.1 C r i v first) := by
  have p := p.alu (ns:=[262144]) (w:=262144) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[x]) (w:=x) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[896]) (w:=896) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u]) (w:=u) h rfl rfl rfl rfl rfl rfl
  have p := p.field (x:=16) (o:=588) (n:=4) H h rfl rfl rfl (.inl rfl) rfl (by decide) hl.shape.2
  have p := p.alu (ns:=[896,3]) (w:=7168) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168,7168]) (w:=14336) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[14336,4294967295]) (w:=14335) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[14335,7168]) (w:=7167) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[14335,7167]) (w:=7168) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168,896]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168,0]) (w:=7168) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168,1]) (w:=14336) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1280]) (w:=1280) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1280,14336]) (w:=15616) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[15616,14336]) (w:=29952) h rfl rfl rfl rfl rfl rfl
  obtain ⟨first,p⟩ := p.trigger h (pc:=Site.notify) rfl rfl
  have p := p.field (x:=28) (o:=640) (n:=8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.turn
  let a := C.place (8+r)
  have region := hl.words_at (H.admits t.1)
  have bound := region.bound
  have al := (H.contract.aligned.2.2 (8+r)).1
  have p := p.alu (ns:=[a]) (w:=a) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[a,32]) (w:=a+32) h rfl rfl rfl rfl rfl (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨c,d,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑a+0)) = some (a+0) from congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) region (by decide) (by omega) (by decide))
  let v : VectorRead := ⟨c,d⟩
  have p := p.alu (ns:=[v.get 2,v.get 3]) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[v.get 0,v.get 1]) h rfl rfl rfl rfl rfl rfl
  have p := p.field (x:=37) (o:=560) (n:=8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.buffers.2.2.1
  exact ⟨v,first,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.AllReduce.Norm
