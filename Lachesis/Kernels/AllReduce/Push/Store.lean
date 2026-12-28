import Kernels.AllReduce.Multi
import Kernels.AllReduce.Push.Guard

/-! # One multicast instruction

Each of the eight views contributes the four words in little-endian order. With the wrong turn an unaligned access sees no views and fails without writing. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

def broadcast (κ o x : Nat) : Record :=
  ⟨[(copies κ o).map fun (l,i) =>
    .acc ⟨l,.write (.strong .relaxed .sys) (bits x (32*i) 32)⟩],[]⟩

def groupStore (κ o x : Nat) : Record :=
  if o%16 = 0 then broadcast κ o x else .fail ⟨[],[]⟩

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {i j o x r : Nat} {s : Regs} {rs : Actions}

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem issue (H : History S C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hr : t.1.val % 8 = r) (ho : o+16 ≤ 3*C.size)
    (p : T.Walk i j 641 0 ((595,x)::(587,(C.group r+o)%2^64)::s) rs) :
    T.Walk i (j+1) 642 0 ((595,x)::(587,(C.group r+o)%2^64)::s) (rs ++ [(j,groupStore t.1.val o x)]) := by
  subst r
  have hb := H.group_bound t.1
  let b := C.group (t.1.val%8)
  have ha : opd 0 ((595,x)::(587,(b+o)%2^64)::s) (.disp 587 64 0) = some (b+o) :=
    congrArg some (ofInt_add (a := (b+o)%2^64) (j := 0) (by unfold b; omega) (by unfold b; omega))
  unfold groupStore
  split
  next al =>
    have mem := H.multicast t al ho
    dsimp only at mem
    have ne : copies t.1.val o ≠ [] := fun eq => by
      have l := copies_length t.1.val o
      rw [eq] at l
      contradiction
    apply p.one h rfl rfl
    intro u c
    rw [Instr.step,p.here.kn.opd h ha]
    simp only [Option.bind_eq_bind,Option.bind_some,
      p.here.kn.opd h (show opd 0 ((595,x)::(587,(b+o)%2^64)::s) (.reg 595) = some x from rfl)]
    rw [mem]
    simp only [guard,ite_eq_left ne,Option.pure_def,Option.bind_some]
    rfl
  next al =>
    have mem := H.no_view t al
    dsimp only at mem
    obtain ⟨c,hr,hz⟩ := Poll.broken p h (pc := 641) rfl rfl (by
      intro s kn u c
      rw [Instr.step,kn.opd h ha]
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [mem]
      rfl)
    refine ⟨p.path.act (p.live h rfl) hr,?_⟩
    rw [hz]
    exact p.here.next

end Lachesis.AllReduce.Push
