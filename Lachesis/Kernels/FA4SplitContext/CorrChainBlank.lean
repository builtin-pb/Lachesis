import Kernels.FA4SplitContext.CorrNoUnits
import Kernels.FA4SplitContext.SoftFeedSchedule

/-! # Before the first product of a half
No accumulator instruction for these columns and no wait for the
upper probability words of this half precedes its first product. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Prepare Tile Matrix Soft.Feed
open Tile.Loader (Quiet NoCopy)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {x u i j k n pc st b off : Nat}
  {y : Entry Location} {xs ys : List (Entry Location)}

def Blank (x u : Nat) (y : Entry Location) :=
  ∀ ⦃m r⦄, y.shape m r →
    Soft.Link.mark 1 (shared x (128+8*u) 8) r = false ∧
    (r.unit ≠ [] → Ev.issue (.mma (128+128*u) (128,128) false) ∉ r.own.flatten)

def Free (x u : Nat) (xs : List (Entry Location)) :=
  ∀ y ∈ xs, Blank x u y

namespace Blank
private theorem quiet (no : NoCopy y) (off : Uncounted x u .upper y) : Blank x u y :=
  fun _ _ sh => ⟨(off sh).1,fun h => (h (no sh)).elim⟩

theorem swap {g} : Blank x u (exchange e pc g) := quiet NoCopy.meeting Uncounted.meeting
theorem fence {op} : Blank x u (fenceAt pc op) := quiet NoCopy.fence Uncounted.fence
theorem check {o odd} (ne : o≠128+8*u) : Blank x u (Tile.observe pc (shared x o 8) odd) :=
  quiet NoCopy.wait (Uncounted.wait ne)
theorem post : Blank x u (Matrix.signal pc x off) := by
  rintro _ _ ⟨_,rfl⟩
  exact ⟨rfl,by simp⟩
theorem dots : Blank x u (Matrix.score pc x i st j) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩
  exact ⟨rfl,by simp [Mma.issue,Matrix.op]⟩
theorem low {ac} : Blank x 1 (Matrix.sum pc x 0 st i ac) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩
  exact ⟨rfl,by simp [Mma.issue,Matrix.op]⟩
end Blank

namespace Free

theorem append : Free x u (xs++ys) ↔ Free x u xs ∧ Free x u ys :=
  List.forall_mem_append

theorem cons : Free x u (y::ys) ↔ Blank x u y ∧ Free x u ys :=
  List.forall_mem_cons

theorem nil : Free x u [] := by intro y; simp

theorem scores : Free x u (Matrix.scores e e.lane pc x i st) := by
  refine cons.mpr ⟨Blank.swap,cons.mpr ⟨Blank.fence,?_⟩⟩
  intro y h
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp h
  simp only [only,if_true,List.mem_singleton] at hit
  subst y
  exact Blank.dots

theorem give : Free x u (Matrix.give e e.lane pc x off) := by
  simp only [Matrix.give,only,if_true]
  exact cons.mpr ⟨Blank.swap,cons.mpr ⟨Blank.post,nil⟩⟩

theorem observe {o odd} (small : o<128) :
    Blank x u (Tile.observe pc (shared x o 8) odd) := Blank.check (by omega)

theorem lead : Free t.2.1.val u
    (Matrix.opening c p t ++ Matrix.choices (S.prog.env t) c (params t) b ++
      Matrix.offsets c (words c p.ℓ) b) := by
  have init {pc} : Uncounted t.2.1.val u .upper (Tile.initFence pc) := by
    rintro _ _ rfl; exact ⟨rfl,fun _ => rfl⟩
  have collective {e : Env Reg Location} {pc n fn} : NoCopy (Matrix.collective e pc n fn) := by
    rintro _ _ ⟨_,_,_,_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl
  unfold Matrix.opening Matrix.acquire Matrix.scan Matrix.inputs Matrix.countRead Prepare.fetch
    Matrix.choices Matrix.prior Matrix.offsets
  suffices ∀ ls : List (Entry Location), Quiet ls →
      (∀ y∈ls, Uncounted t.2.1.val u .upper y) → Free t.2.1.val u ls by
    apply this
    · split_ifs <;> simp only [Tile.arguments,prologue,Tile.rounds,Quiet.append,Quiet.cons,Quiet.nil,
        NoCopy.load,NoCopy.waitStart,NoCopy.init,collective,Unissued.named,NoCopy.bar,
        NoCopy.meeting,NoCopy.wg,NoCopy.twin,and_self]
    split_ifs <;> simp only [Tile.arguments,prologue,Tile.rounds,List.forall_mem_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,Uncounted.load,Uncounted.start,
      init,Uncounted.collective,Uncounted.bar,Uncounted.barrier,Uncounted.meeting,Uncounted.adjust,
      Uncounted.twin,and_self]
  exact fun _ quiet no y h => Blank.quiet (quiet y h) (no y h)

end Free
end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.Free.lead
