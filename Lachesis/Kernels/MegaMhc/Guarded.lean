import Kernels.MegaMhc.Found
import Kernels.MegaMhc.TicketRace
import Kernels.MegaMhc.Tickets

/-! # The shared array's data is used well

For a byte of the slots, and for the word of the tickets, what the safety of a program asks at one location (`Exec.Protected`). -/

namespace Lachesis
open Exec

/-- Of a location where nothing races, reads find numbers and writes leave them, and no other CTA comes. -/
theorem Exec.Protected.of_numbers {I : Ids} {E : Type} {G : Exec I E} {l : I.Loc} {done : Prop} (ha : G.Admitted) (safe : ¬G.RaceAt l) (feed : G.FedAt l)
    (defined : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined) (initial : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false)
    (num : ∀ {w}, G.Writes w → ¬G.IsInit w → G.In w l → ∃ n, G.wv w = .num n) (space : G.space l ≠ .local) (near : ∀ {e}, ¬G.Remote e l) : G.Protected l done := by
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' hu => ?_, feed, fun hf {e} hi hm hl => defined hf hi hm hl, fun {a b} hc _ ho hw hi' hl hl' => ?_, fun _ _ _ _ _ _ => space, fun _ {e} hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · by_contra h
    push_neg at h
    exact safe ⟨a, b, hw, hm, hi, hi', hl, hl', hu, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · by_cases hi : G.IsInit a
    · rw [initial hi hl] at ho; cases ho
    · obtain ⟨n, hn⟩ := num (ha.wf.co_wf _ _ hc).1 hi hl; rw [hn] at ho; cases ho
  · exact (near hr).elim
  · obtain ⟨n, hn⟩ := num hw hi hl; rw [hn]; rfl
end Lachesis

namespace Lachesis.MegaMhc
open Front Flow Exec
namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length} {c o : Nat} {e w : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}

/-- An access is made for its thread's block. -/
theorem Use.origin (U : W.Use e u j x it p wr) : X.H.originCta e = (u.1.val, u.2.1.val) := by
  rcases U.step with ⟨_, _, h⟩ | ⟨i, _, _, h, h0⟩
  · unfold originCta; rw [h]; exact Run.cta_own h
  · unfold originCta; rw [h]; exact Run.cta_own h0

/-- No byte of the array holds an object at the start. -/
theorem init_array (hi : X.H.IsInit w) (hl : X.H.In w (sm ⟨S, κ⟩ c o)) : (X.H.wv w).obj = false := by
  obtain ⟨l', v, he⟩ := id hi
  obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := hl; simpa [Exec.fp, he, eq_comm] using this
  have hv := X.he.initial_value he
  rw [show S.prog.init (sm ⟨S, κ⟩ c o) = _ from Setup.init_sm (k := ⟨S, κ⟩) c o] at hv
  simp [Exec.wv, he, hv, Val.obj]

theorem near_array (W : Ways X) : ¬X.H.Remote e (sm ⟨S, κ⟩ c o) := fun hr => by
  obtain ⟨t, j, x, it, p, wr, rfl, U, -⟩ := W.shared_all hr.not_init hr.1 hr.2.1
  exact hr.2.2.2 (U.origin.trans (X.sm_place κ _ o).2.symm)

/-- **A byte of the slots is used well.** -/
theorem shared_protected (B : W.Begun) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : o < 226304) {done : Prop} : X.H.Protected (sm ⟨S, κ⟩ c o) done := by
  refine .of_numbers X.ha (shared_safe B κ c ho) (shared_fed B κ c ho) (fun hf e hi hm hl op hop => ?_) init_array (fun hw hi hl => slot_num B hw hi hl ho) (by rw [(X.sm_place κ c o).1]; nofun) W.near_array
  obtain ⟨hob, -, hd⟩ := (slot_data B hi hm hl ho).1
  exact hd op hop fun hr => hf.value X.ha hr hob

/-! ## The tickets -/

theorem ticket_mem (ho : 226588 ≤ o ∧ o < 226592) : sm ⟨S, κ⟩ c o ∈ smw ⟨S, κ⟩ c 226588 4 := List.mem_map.2 ⟨o - 226588, List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' ho.1]⟩

/-- What is written to the word is a number. -/
theorem ticket_num (W : Ways X) (ho : 226588 ≤ o ∧ o < 226592) (hw : X.H.Writes w) (hi : ¬X.H.IsInit w) (hl : X.H.In w (sm ⟨S, κ⟩ c o)) : ∃ n, X.H.wv w = .num n := by
  obtain ⟨u, h1, h2, ⟨n, D⟩ | Z⟩ := W.ticket_word hi (.inr hw) (ticket_mem ho) hl
  · have hm : w ∈ W.drawers κ c := W.mem_drawers.2 ⟨u, n, h1, h2, D⟩
    exact ⟨_, (W.ticket_tally ⟨w, hm⟩).written X.ha hm⟩
  · exact ⟨0, by simp [Exec.wv, Exec.acc?, Z.2.2, Op.mapR]⟩

/-- **What a draw reads is a number**: it comes after the store of zero. -/
theorem ticket_fed (W : Ways X) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : 226588 ≤ o ∧ o < 226592) : X.H.FedAt (sm ⟨S, κ⟩ c o) := by
  intro e w re ie oe le ww lw
  by_cases iw : X.H.IsInit w
  swap
  · exact .inl (W.ticket_num ho ww iw lw)
  obtain ⟨u, h1, h2, ⟨n, D⟩ | Z⟩ := W.ticket_word ie (.inl re) (ticket_mem ho) le
  swap
  · simp [Exec.Reads, Exec.acc?, Z.2.2, Op.mapR, Op.reads] at re
  obtain ⟨v, z, e1, e2, Z, hne, hc⟩ := D.zeroed
  have fpz : X.H.fp z = smw ⟨S, κ⟩ c 226588 4 := by rw [Exec.fp_own Z.2.2]; exact (smw_byte _ _ _ _).trans (smw_same (e1.trans h1) (e2.trans h2))
  have lz : X.H.In z (sm ⟨S, κ⟩ c o) := by unfold Exec.In; rw [fpz]; exact ticket_mem ho
  have iz : ¬X.H.IsInit z := by rintro ⟨_, _, h⟩; rw [Z.2.2] at h; cases h
  exact .inr (.inr ⟨z, by simp [Exec.Writes, Exec.acc?, Z.2.2, Op.mapR, Op.writes], lz, X.ha.wf.co_init _ _ iw (by simp [Exec.Writes, Exec.acc?, Z.2.2, Op.mapR, Op.writes]) ⟨_, lw, lz⟩ (by rintro rfl; exact iz iw), hne, hc⟩)

/-- **The tickets' word is used well.** -/
theorem ticket_protected (W : Ways X) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : 226588 ≤ o ∧ o < 226592) {done : Prop} : X.H.Protected (sm ⟨S, κ⟩ c o) done := by
  refine .of_numbers X.ha (W.ticket_safe κ c ho) (W.ticket_fed κ c ho) (fun hf e hi hm hl op hop => ?_) init_array (fun hw hi hl => W.ticket_num ho hw hi hl) (by rw [(X.sm_place κ c o).1]; nofun) W.near_array
  obtain ⟨u, h1, h2, ⟨n, D⟩ | Z⟩ := W.ticket_word hi hm (ticket_mem ho) hl
  · obtain ⟨j, x, v, -, -, -, h⟩ := D
    obtain ⟨n, hn⟩ := hf.value X.ha (r := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) (by simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj, Op.mapR])
    obtain rfl : v = .num n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn
    simp only [Exec.acc?, h, Option.map_some, Option.mem_def, Option.some.injEq] at hop
    subst hop; rfl
  · simp only [Exec.acc?, Z.2.2, Option.map_some, Option.mem_def, Option.some.injEq] at hop
    subst hop; rfl
end Ways
end Lachesis.MegaMhc
