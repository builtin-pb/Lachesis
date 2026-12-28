import Kernels.MegaMhc.Base
import Proofs.Exist.Fit
import Proofs.Kit.Realizable.Units

/-! # The maps that the copies name

`Launches.realizable_of_safe` asks of the program that a tensor's copy names, in whatever state a thread comes to, one of the maps that the launch places. The registers that name them are never written again, so their rows (`mapRows`) hold in every run. -/

namespace Lachesis.MegaMhc
open Front Flow

set_option maxRecDepth 100000

/-- What the registers hold that name the maps of the copies to global memory, where `alive` has no row of them. -/
def mapRows : List Held := [⟨9, 7, 1445, .num 1835008 0⟩, ⟨10, 8, 1449, .num 2097152 0⟩,
  ⟨1151, 1445, 1447, .num 1835008 0⟩, ⟨1152, 1446, 1448, .num 1 0⟩, ⟨1153, 1447, 1448, .num 4398048346112 0⟩, ⟨1154, 1448, 1630, .num 4398048346112 0⟩,
  ⟨1155, 1449, 1451, .num 2097152 0⟩, ⟨1156, 1450, 1452, .num 1 0⟩, ⟨1157, 1451, 1452, .num 4398048608256 0⟩, ⟨1158, 1452, 1630, .num 4398048608256 0⟩]
def mapped (p : Nat) : List Held := mapRows.filter fun w => Nat.ble w.lo p && Nat.blt p w.hi

/-- The rows are kept, no line copies a map, and a tensor's copy names one of the host's. -/
noncomputable def mapsOk (p : Nat) : Bool :=
  let l := line p
  ((Warp.succs p l.1 l.2).all fun q => (mapped q).all (rowOk (mapped p) l.1 l.2)) && match l.2 with
  | .cpFenceProxy .. => false
  | .cpBulk _ sw dst src _ _ _ _ => ((srcForm (if sw = .sp .global then alive p else mapped p) (if sw = .sp .global then src else dst)).bind Form.fixed).elim false fun n => (List.range 8).any fun j => Nat.beq n (paramGeneric + (j + 1) * slotSize)
  | _ => true
theorem maps_ok : ((List.range 4188).all mapsOk) = true := by decide +kernel

theorem mapped_held {k : Job} {t : Thread k} (h : Setup k) {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st) :
    ∀ {i : Nat}, i ≤ rs.length → (st i).pc < (env k t).code.length → Holds (mapped (st i).pc) (st i).regs
  | 0, _, _ => by
    rw [T.start, h.entry]
    have r0 : mapped 0 ++ mapped tlen = [] := by decide
    intro w hw
    have hw : w ∈ mapped 0 ++ mapped tlen := by split at hw <;> simp [hw]
    rw [r0] at hw; cases hw
  | i + 1, hi, hp => by
    have hr : rs[i]? = some rs[i] := List.getElem?_eq_getElem (by omega)
    have hn := T.next hr
    obtain ⟨⟨g, i0⟩, hc⟩ := next_line hn
    obtain ⟨hl, hf⟩ := h.coded t _ _ hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have H := mapped_held h T (i := i) (by omega) hlt
    have hk := List.all_eq_true.1 maps_ok (st i).pc (List.mem_range.2 (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega))
    unfold mapsOk at hk
    rw [Bool.and_eq_true, ← hl] at hk
    have hf' : formed i0 = true := by simp only [lineOk, Bool.and_eq_true] at hf; exact hf.1.1.1
    rcases (went hc hf' hn).1 with hs | hs
    · intro w hw
      exact row_ok (h.window t) hc hf H hn (List.all_eq_true.1 (List.all_eq_true.1 hk.1 _ hs) w hw)
    · omega

/-- **Every map that a line names is one that the launch places**, in any state that a thread comes to. -/
theorem placed_maps {S : Launches} (h : Hosted S) : Exist.PlacedMaps S.prog := by
  intro runs _ E G _ _ ⟨κ, t⟩ s hs
  have h := h.setup κ
  have run_by : ∀ {rs : List (StepOut Loc)} {s0 : State}, Lachesis.Run (env ⟨S, κ⟩ t) s0 rs s → RunBy (Next (env ⟨S, κ⟩ t)) s0 rs s := by
    intro rs
    induction rs with
    | nil => intro _ h; exact h
    | cons r rs ih => rintro _ ⟨u, h1, h2⟩; exact ⟨u, .inl h1, ih h2⟩
  obtain ⟨st, h0, h1, h2⟩ := tape_of (run_by hs)
  have T : Tape (env ⟨S, κ⟩ t) (runs ⟨κ, t⟩) st := ⟨h0, h2 _ _⟩
  have key : ∀ {g i}, (env ⟨S, κ⟩ t).code[s.pc]? = some (g, i) → mapsOk s.pc = true ∧ (line s.pc).2 = i := fun {g i} hc => by
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    exact ⟨List.all_eq_true.1 maps_ok _ (List.mem_range.2 (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega)), by rw [← (h.coded t _ _ hc).1]⟩
  refine ⟨fun g a b hc => ?_, fun r z hv u hu => Realizable.unit_no_map hv (fun g dw sw dst src sz mb cm gg hc => .inr fun n hn => ?_) hu⟩
  · obtain ⟨h3, h4⟩ := key hc
    unfold mapsOk at h3
    rw [Bool.and_eq_true, h4] at h3; exact absurd h3.2 Bool.false_ne_true
  · obtain ⟨h3, h4⟩ := key hc
    unfold mapsOk at h3
    rw [Bool.and_eq_true, h4] at h3
    have h3 := h3.2
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have H : Holds (if sw = .sp .global then alive s.pc else mapped s.pc) s.regs := by
      have hx := held h T le_rfl (by rw [h1]; exact hlt)
      have hy := mapped_held h T le_rfl (by rw [h1]; exact hlt)
      rw [h1] at hx hy
      split
      · exact hx
      · exact hy
    dsimp only at h3
    cases hf : (srcForm (if sw = .sp .global then alive s.pc else mapped s.pc) (if sw = .sp .global then src else dst)).bind Form.fixed with
    | none => rw [hf] at h3; cases h3
    | some m =>
      rw [hf] at h3
      obtain ⟨j, h5, h6⟩ := List.any_eq_true.1 h3
      rw [Nat.beq_eq] at h6; subst h6
      obtain ⟨f, h7, h8⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨x, h9, h10⟩ := src_ok (e := env ⟨S, κ⟩ t) (h.window t) H h7
      obtain rfl := Form.fixed_ok h8 h10
      obtain rfl := Option.some.inj (h9.symm.trans hn)
      have h5 := List.mem_range.1 h5
      have hb : tiled[j]? = some (tiled[j]'h5) := List.getElem?_eq_getElem h5
      change ((env ⟨S, κ⟩ t).tmap _).isSome = true
      rw [(h.tensor t hb).1]; rfl
end Lachesis.MegaMhc
