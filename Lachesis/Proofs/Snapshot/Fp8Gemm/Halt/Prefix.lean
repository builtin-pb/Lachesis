import Proofs.Snapshot.Fp8Gemm.Halt.Cluster

/-! # The demanded visit of an incomplete reader -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i k m : Nat}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "B" => fun x => v.book (place h u x)

theorem ack (hx : x ∈ readers) (hi : i ≤ (B x).last)
    (lt : (B x).ack i < f.stop x) : ∃ a, returnAt v u x i a := by
  have row := List.getElem?_eq_getElem (f.record lt)
  obtain ⟨b,out⟩ := credit_row v u hx hi row
  rw [out] at row
  obtain ⟨e,p⟩ := f.event lt row (k := 0) (m := 0)
    (ev := receipt (bytes (ℓ.clusters.cta u 0) (Scheduler.word 224 i) 8) 0 b) rfl
  exact ⟨e,hx,hi,p⟩

theorem agreed (hx : x ∈ readers) (hi : i ≤ (B x).last) (lt : (B x).ack i < f.stop x) :
    i ≤ f.stream.extra ∧ (i = (B x).last ↔ i = f.stream.extra) := by
  obtain ⟨_,p⟩ := f.ack hx hi lt
  obtain ⟨_,read⟩ := ack_load v u p
  obtain ⟨le,_,right⟩ := f.responses.agrees C.run.2.2 read
  exact ⟨le,right⟩

end Lachesis.Gemm.Halt
