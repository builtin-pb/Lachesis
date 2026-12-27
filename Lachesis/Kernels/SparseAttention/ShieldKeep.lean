import Kernels.SparseAttention.ShieldNew
import Kernels.SparseAttention.ShieldEdge

/-! # Maintaining every live address over every edge -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {e : Row} {m p : Nat} {tk : Bool} {g : Guard Reg}

def keepsRows (p q : Nat) (l : Flow.Line) : Bool :=
  (Instr.dsts l.2).all fun a => !tracked.testBit a || rows.all fun e =>
    !(e.live p && e.live q && (Nat.beq e.r a || Nat.beq e.base a)) ||
    (decide (e.tag = .counter) && counterSet p e.r l)

def keepTest : Test := fun p q l g tk =>
  Nat.ble 126 q && zoneTo p q g tk && keepsRows p q l &&
  (!tk || rows.all fun e => !e.live q || e.live p)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem keep0 : thousand keepTest 0 = true := by decide +kernel
private theorem keep1 : thousand keepTest 1000 = true := by decide +kernel
private theorem keep2 : thousand keepTest 2000 = true := by decide +kernel
private theorem keep3 : thousand keepTest 3000 = true := by decide +kernel

theorem live_iff : e.live p = true ↔ e.a ≤ p ∧ p < e.b := by
  simp only [Row.live, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

structure Bound (t : Thread k) (s : State) : Prop where
  pc : 126 ≤ s.pc
  zone : (Shield.zone s.pc).has t.2.val = true
  known : Known s.pc t.2.val s.regs

theorem start (h : Setup k d) (hs : At (fun _ => True) s 126 m (common t)) : Bound t s := by
  constructor <;> rw [hs.pc]
  · change (Nat.ble 0 t.2.val && Nat.blt t.2.val 384 && true) = true
    simp [Nat.ble_eq,Nat.blt_eq,h.thread t]
  · intro e he hl
    have he' : e ∈ rows.filter (·.live 126) := List.mem_filter.2 ⟨he,hl⟩
    have h0 : rows.filter (·.live 126) =
        [⟨0,126,2145,.lane fun x => x⟩, ⟨2,126,2423,.plain 0⟩,
         ⟨4,126,2439,.plain 524288⟩, ⟨5,126,3002,.lane fun x => x⟩,
         ⟨7,126,2999,.lane fun x => x/32⟩, ⟨9,126,2965,.lane fun x => x%32⟩,
         ⟨11,126,129,.lane fun x => x/128⟩] := by rfl
    rw [h0] at he'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hs.kn rfl

theorem Bound.next (h : Setup k d) (hs : Bound t s) (hn : Step (env k d t) t s r z)
    (he : Route s z g tk) : Bound t z := by
  obtain ⟨hp,hf,_⟩ := next_goes h hn.1
  have hc := he.ok keepTest (tested keep0 keep1 keep2 keep3 hs.pc hp)
  simp only [keepTest, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨hp',hz⟩,hl⟩,hj⟩ := hc
  refine ⟨hp',he.zone h hs.known hs.zone hz,?_⟩
  intro e hem hq
  by_cases hp : e.live s.pc = true
  · by_cases hw : e.r ∈ Instr.dsts (line s.pc).2 ∨ e.base ∈ Instr.dsts (line s.pc).2
    · have ht := Bool.and_eq_true_iff.1 (List.all_eq_true.1 tracked_rows _ hem)
      have key (a : Nat) (ha : a ∈ Instr.dsts (line s.pc).2) (hat : tracked.testBit a = true)
          (hae : e.r = a ∨ e.base = a) : e.Holds t.2.val z.regs := by
        have h1 := List.all_eq_true.1 hl a ha
        rw [hat, Bool.not_true, Bool.false_or] at h1
        have h2 := List.all_eq_true.1 h1 e hem
        have h3 : (Nat.beq e.r a || Nat.beq e.base a) = true := by
          simpa only [Bool.or_eq_true,nbeq] using hae
        rw [hp, hq, h3] at h2
        have h4 := Bool.and_eq_true_iff.1 (show (decide (e.tag = .counter) &&
            counterSet s.pc e.r (line s.pc)) = true from h2)
        rw [Row.Holds,of_decide_eq_true h4.1]
        exact hn.counter h hs.known h4.2
      rcases hw with hw | hw
      · exact key e.r hw ht.1 (.inl rfl)
      · exact key e.base hw ht.2 (.inr rfl)
    · rw [not_or] at hw
      exact (hs.known e hem hp).frame (hf _ hw.1) (hf _ hw.2)
  · apply hn.given h hs.known hs.zone hs.pc hem
    rcases show tk = false ∨ tk = true by cases tk <;> simp with htk|htk
    ·
      have := he.fall htk
      rw [live_iff] at hq hp
      omega
    ·
      rw [htk, Bool.not_true, Bool.false_or] at hj
      have hw := List.all_eq_true.1 hj e hem
      rw [hq,Bool.not_true,Bool.false_or] at hw
      contradiction

end Lachesis.SparseAttention.Shield
