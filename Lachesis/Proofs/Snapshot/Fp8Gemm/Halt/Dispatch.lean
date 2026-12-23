import Proofs.Snapshot.Fp8Gemm.Halt.Prefix

/-! # Force the two scheduler payments and the credits from the reader cursors -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x y : Actor} {n i j k m : Nat} {l : Fin 32} {s : Fin 2} {r : Fin 4}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

/-- The arming instruction precedes the issue slot. A positive offset
bound of 26 suffices even for non-issuing scheduler lanes. -/
theorem arm_done (hi : i ≤ (B (manager (armer r))).last)
    (lt : begin v u (armer r) i + 26 < f.stop (manager (armer r))) :
    ∃ a, prepare v u r i a := by
  have prev : begin v u (armer r) i + 21 < f.stop (manager (armer r)) := by omega
  have row := List.getElem?_eq_getElem (f.record prev)
  obtain ⟨b,out⟩ := arm_row v u (r := r) hi row
  rw [out] at row
  obtain ⟨e,p⟩ := f.event prev row (k := 0) (m := 0)
    (ev := receipt (bytes (ℓ.clusters.cta u r) (Scheduler.word 208 i) 8) 16 b) rfl
  exact ⟨e,hi,p⟩

theorem issue_done (hi : turn s n ≤ (B (manager 0)).last)
    (lt : begin v u 0 (turn s n)+26 < f.stop (manager 0)) (r : Fin 4) :
    ∃ a, notify v u r (turn s n) a := by
  have row := List.getElem?_eq_getElem (f.record lt)
  obtain ⟨raw,a,b,c,d,out⟩ := reply_row v u hi row
  rw [out] at row
  have msg := delivered_at (ℓ := ℓ) (d := (S 0).1) (y := payload (turn s n))
    (z := Scheduler.word 208 (turn s n)) (raw := raw) (a := a) (b := b) (c := c) (e := d) r
  obtain ⟨_,p⟩ := f.event lt row msg.1
  obtain ⟨_,q,pair⟩ := packet v u (r := r) hi p
  exact ⟨q,pair.ready⟩

def sent (i : Nat) : Prop :=
  ∀ l, i ≤ (B (manager l)).last ∧ begin v u l i + 26 < f.stop (manager l)

def retired (i : Nat) : Prop :=
  ∀ x ∈ readers, i ≤ (B x).last ∧ (B x).ack i < f.stop x

theorem no_reply_wait (hx : x ∈ readers) (hi : i ≤ (B x).last)
    (sent : ∀ j ≤ i, f.sent j) : ¬C.Waiting (T x) ((B x).wake i) := by
  intro wait
  rw [← turn_index i] at hi wait
  obtain ⟨k,le,z,mem,miss⟩ := need_reply v u f.aligned hx hi wait
  have ready := sent (turn (cell i) k) (by simp only [CLC.turn,cell]; omega)
  change z ∈ insert Member.arm {Member.completion} at mem
  rcases Finset.mem_insert.mp mem with rfl|one
  · obtain ⟨q,p⟩ := f.arm_done (r := x.1.1) (ready _).1 (ready _).2
    exact miss ⟨q,arm v u p⟩
  obtain rfl := Finset.mem_singleton.mp one
  obtain ⟨q,p⟩ := f.issue_done (ready 0).1 (ready 0).2 x.1.1
  exact miss ⟨q,signal v u p⟩

theorem no_return_wait (hi : i ≤ (B (manager l)).last+2)
    (acks : ∀ j, j+2 ≤ i → f.retired j) :
    ¬C.Waiting (S l) (checkAt v u l i) := by
  intro wait
  rw [← turn_index i] at hi wait
  obtain ⟨k,le,z,mem,miss⟩ := need_return v u f.aligned hi wait
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (show z ∈ seats from mem)
  obtain ⟨atX,past⟩ := acks (turn (cell i) k) (by simp only [CLC.turn,cell]; omega) x hx
  obtain ⟨a,p⟩ := f.ack hx atX past
  exact miss ⟨a,paid v u p⟩

end Lachesis.Gemm.Halt
