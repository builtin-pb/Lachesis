import Proofs.Snapshot.Fp8Gemm.CLC.Physical
import Proofs.Snapshot.Fp8Gemm.CLC.Waits

/-! # Observing the load and its acquire wait -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x : Actor} {n i k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e q : E} {s : Fin 2} {w : Key}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)

def reading (x : Actor) (i : Nat) (e : E) : Prop :=
  x ∈ readers ∧ i ≤ (B x).last ∧ v.name e = .own (T x) ((B x).read i) 0 0

theorem load_row {out : StepOut Loc} (hx : x ∈ readers) (hi : i ≤ (B x).last)
    (row : (runs (T x))[(B x).read i]? = some out) :
    ∃ b, Loaded 16 b ((B x).raw i) ∧
      out = ⟨[[.acc ⟨dataBytes ℓ u x.1.1 i,.read .weak .ret b⟩]],[]⟩ := by
  have atR := h.scalar (u := (T x).1) (t := (T x).2) (k := 16) (off := payload i)
    layout .here (by unfold payload slot; omega) (by decide) (by unfold payload; omega)
  rw [place_rank] at atR
  exact ((v.lane u hx).load i hi).load row atR

theorem load_event (p : reading v u x i e) :
    ∃ b, Loaded 16 b ((B x).raw i) ∧
      G.ev e = .own (T x) (T x,(B x).read i) 0
        (.acc ⟨dataBytes ℓ u x.1.1 i,.read .weak .ret b⟩) := by
  have live := v.index.record (e := e) (t := T x) (i := (B x).read i) (by rw [p.2.2]; rfl)
  have row := List.getElem?_eq_getElem live
  obtain ⟨b,hb,shape⟩ := load_row v u p.1 p.2.1 row
  rw [shape] at row
  exact ⟨b,hb,v.index.own p.2.2 row rfl⟩

theorem wake_row {out : StepOut Loc} (hx : x ∈ readers) (hi : turn s n ≤ (B x).last)
    (row : (runs (T x))[(B x).wake (turn s n)]? = some out) :
    ∃ b, out.own[1]? = some [.acc ⟨location ℓ u (.full x.1.1,s),
      .read (.strong .acquire .cta) (.wait (.parity (Phase.parity.odd (phase (turn s n))))) b⟩] := by
  have bar := h.barrier (u := (T x).1) (t := (T x).2) (off := Scheduler.word 208 (turn s n))
    layout .here (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
  rw [place_rank] at bar
  obtain ⟨_,w,rfl⟩ := ((v.lane u hx).wait _ hi).wait row bar
  refine ⟨w,?_⟩
  simp only [location,offset,atRank,Scheduler.word,slot_turn]
  rfl

theorem awoke (p : reading v u x (turn s n) e) :
    ∃ q, consume v u x (turn s n) q ∧ G.CausalPo q e := by
  obtain ⟨b,_,ev⟩ := load_event v u p
  have live := v.index.record (e := e) (t := T x) (i := (B x).read (turn s n)) (by rw [p.2.2]; rfl)
  have lt : (B x).wake (turn s n) < (B x).read (turn s n) := by unfold Journal.read; omega
  have row := List.getElem?_eq_getElem (lt.trans live)
  obtain ⟨_,one⟩ := wake_row v u p.1 p.2.1 row
  obtain ⟨q,pos,hq⟩ := v.index.acquire ev lt row one rfl rfl
  refine ⟨q,⟨p.1,p.2.1,pos⟩,.of (v.index.part.events.order hq ev (.inl lt)) (.inl ?_) (Exec.allocator_read hq)⟩
  rw [Exec.tcgen05,Exec.tcgen05,hq,ev]

theorem woke (p : consume v u x (turn s n) q) :
    ∃ b, G.ev q = .own (T x) (T x,(B x).wake (turn s n)) 1
      (.acc ⟨location ℓ u (.full x.1.1,s),
        .read (.strong .acquire .cta) (.wait (.parity (Phase.parity.odd (phase (turn s n))))) b⟩) := by
  have live := v.index.record (e := q) (t := T x) (i := (B x).wake (turn s n))
    (by rw [p.2.2]; rfl)
  have row := List.getElem?_eq_getElem live
  obtain ⟨b,one⟩ := wake_row v u p.1 p.2.1 row
  exact ⟨b,v.index.own p.2.2 row (by rw [one]; rfl)⟩

end Lachesis.Gemm.CLC
