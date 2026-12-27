import Kernels.SparseAttention.MemoryOff

/-! # A Tensor Memory data unit has no object events

Commits, TMA and rotary arrivals have object events. They cannot
be the unit of a Tensor Memory operand. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x : Option AsyncOperand} {b : Bool} {r : Rec} {s : Cursor}
    {tick : Option MbOp} {c h z i j p I w : Nat} {e : H.E} {runs : Thread k → List Rec}

private def Plain (r : Rec) := ∀ st ∈ r.unit, ∀ a ∈ st, a.op.obj = false

private theorem product_plain {m : Mma} {f as bs ds p a} :
    Plain (Layout.record m f as bs ds p a) := by
  intro st hs y hy
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hy with read|write
  · obtain ⟨⟨⟨fp,op⟩,j⟩,_,rfl⟩ := List.mem_map.mp read
    rfl
  · obtain rfl := List.mem_singleton.mp write
    rfl

private theorem read_plain {ls : List Loc} (ev : Read t ls r) : Plain r := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
  intro st hs y hy
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hy
  rfl

private theorem Matrix.plain (site : Matrix t w p I s tick r)
    (hit : Piece r (.cell c h z) x b) : Plain r := by
  cases site with
  | commit _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece,Access.signal,mb,smBytesAt,sm] at hit
  | load _ ev => exact (hit.noLoad ev).elim
  | copy _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Plain,Op.obj]
  | rotary _ _ ev | main _ _ _ ev | product _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    exact product_plain

private theorem Lane.plain (site : Lane t w I s r) (hit : Piece r (.cell c h z) x b) : Plain r := by
  cases site with
  | score _ _ ev | scaleIn _ _ _ ev | finalIn _ ev => exact read_plain ev
  | prob _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | scaleOut _ _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    intro st hs y hy
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hy
    rfl
  | finalOut _ _ _ _ _ ev =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | send _ _ _ _ ev => exact (hit.noSend ev).elim

private theorem body (site : Data runs t s tick r) (hit : Piece r (.cell c h z) x b) :
    Plain r := by
  rcases site with ⟨_,_,_,_,_,_,site⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,site⟩
  · exact site.plain hit
  · exact (hit.noGather ev).elim
  · exact (hit.noRotary ev).elim
  · exact site.plain hit

theorem not_object (clock : Bank.Clock H) (hit : H.X.In e (.cell c h z))
    (issued : H.X.issueOf e ≠ none) : H.X.obj e = false := by
  obtain ⟨t,i,r,s,tick,at_⟩ := actualUnit clock hit issued
  obtain ⟨x,b,mem⟩ := at_.occurs.member at_.recd hit issued
  have plain := body at_.site mem.piece
  cases at_.occurs with
  | own he _ => exact (issued (by rw [Exec.issueOf,he])).elim
  | unit he _ hr eq =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hr
    rw [Exec.obj,Exec.acc?,he]
    exact eq.fp.2.2.1.trans (plain _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx))

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.not_object
