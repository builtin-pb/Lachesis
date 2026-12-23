import Proofs.Snapshot.Shared.Project.Fence
import Proofs.Snapshot.Fp8Gemm.CLC.Published

/-! # Both the read and the preceding response reach the release fence -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x y : Actor} {n i k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {s : Fin 2} {z : Member}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)

theorem released (post : returnAt v u x (turn s n) e) :
    ∃ f a y z, G.ev f = .own (T x) (T x,(B x).release (turn s n)) 0
      (.fence (.restricted (.sharedCta true))) ∧ G.po f e ∧
      reading v u x (turn s n) a ∧ G.BasePath a f ∧
      Packet v u x.1.1 s n y z ∧ G.BasePath z f := by
  obtain ⟨hx,hi,pos⟩ := post
  obtain ⟨_,ev⟩ := credit_event v u (x := x) (s := s) (n := n) ⟨hx,hi,pos⟩
  have held := (credit_pays v u ⟨hx,hi,pos⟩).held
  have live := v.index.record (e := e) (t := T x) (i := (B x).ack (turn s n)) (by rw [pos]; rfl)
  have order : (B x).release (turn s n) < (B x).ack (turn s n) := by unfold Journal.ack; omega
  obtain ⟨f,_,hf⟩ := v.index.fence held live order ((v.lane u hx).send _ hi)
  have lt : (B x).read (turn s n) < (B x).release (turn s n) := by
    have : 12 < (B x).gap := (v.lane u hx).space
    unfold Journal.read Journal.release
    omega
  have row := List.getElem?_eq_getElem (lt.trans (order.trans live))
  obtain ⟨b,_,out⟩ := load_row v u hx hi row
  rw [out] at row
  obtain ⟨a,pa,ha,_⟩ := v.index.prior held (lt.trans order) row (k := 0)
    (v := .acc ⟨dataBytes ℓ u x.1.1 (turn s n),.read .weak .ret b⟩) rfl
  have ticket : reading v u x (turn s n) a := ⟨hx,hi,pa⟩
  obtain ⟨q,hq,qa⟩ := awoke v u ticket
  obtain ⟨y,z,packet,carry,_⟩ := delivered v u hq le_rfl
  have af : G.CausalPo a f :=
    .of (v.index.part.events.order ha hf (.inl lt)) (.inl (by rw [Exec.tcgen05,Exec.tcgen05,ha,hf])) (Exec.allocator_read ha)
  exact ⟨f,a,y,z,hf,v.index.part.events.order hf ev (.inl order),ticket,af.base,packet,
    carry.trans (qa.base.trans af.base)⟩

end Lachesis.Gemm.CLC
