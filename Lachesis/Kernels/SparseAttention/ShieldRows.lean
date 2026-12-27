import Kernels.SparseAttention.ShieldCheck

/-! # Interpreting address rows in a model state -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {p x v key a y : Nat} {lane : Bool} {e : Row}

def slotOf (regs : Nat → Option Nat) (key : Nat) : Nat :=
  bif Nat.beq key 0 then 0 else (regs key).getD 0 % 3

def Scaled (j i : Nat) (v : Option Nat) : Prop :=
  (j = 0 → v = some (AluOp.apply (.mulHi 32 false) [i,2863311531])) ∧
  (j = 1 → v = some (i/3)) ∧
  (j = 2 → v = some (AluOp.apply (.mulLo 32) [i/3,3]))

def Row.Holds (e : Row) (x : Nat) (regs : Nat → Option Nat) : Prop :=
  match e.tag with
  | .counter => ∃ i < 2^32, regs e.r = some i
  | .scale b j => ∃ i < 2^32, regs b = some i ∧ Scaled j i (regs e.r)
  | _ => regs e.r = e.eval x (slotOf regs e.base)

def Known (p x : Nat) (regs : Nat → Option Nat) : Prop :=
  ∀ e ∈ rows, e.live p = true → e.Holds x regs

theorem found (h : find p a = some e) : e ∈ rows ∧ e.r = a ∧ e.live p = true := by
  have h1 := List.find?_some h
  rw [Bool.and_eq_true] at h1
  refine ⟨?_, Nat.eq_of_beq_eq_true h1.1, h1.2⟩
  have h2 := List.mem_of_find?_eq_some h
  unfold rows
  cases h3 : groups[a/128]? with
  | none =>
    rw [h3] at h2
    cases h2
  | some g =>
    rw [h3] at h2
    exact List.mem_flatten.2 ⟨g, List.mem_of_getElem? h3, h2⟩

theorem opt_any {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ y, o = some y ∧ f y = true := by cases o <;> simp_all

theorem nbeq {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem Known.counter (hk : Known p x s.regs) (h : hasTag p a .counter = true) :
    ∃ i < 2^32, s.regs a = some i := by
  obtain ⟨e, he, ht⟩ := opt_any h
  obtain ⟨hm, rfl, hl⟩ := found he
  have := hk e hm hl
  rw [Row.Holds, of_decide_eq_true ht] at this
  exact this

theorem Known.scale {b j : Nat} (hk : Known p x s.regs) (h : hasTag p a (.scale b j) = true) :
    ∃ i < 2^32, s.regs b = some i ∧ Scaled j i (s.regs a) := by
  obtain ⟨e, he, ht⟩ := opt_any h
  obtain ⟨hm, rfl, hl⟩ := found he
  have := hk e hm hl
  rw [Row.Holds, of_decide_eq_true ht] at this
  exact this

theorem Row.project (e : Row) (x v : Nat) :
    e.eval (bif e.byLane then x else 0) v = e.eval x v := by
  unfold Row.eval Row.byLane
  cases e.v <;> try rfl
  rename_i b f
  cases b <;> rfl

theorem Known.valAt (hk : Known p x s.regs)
    (hr : Shield.valAt p key lane (bif lane then x else 0) (slotOf s.regs key) a = some y) :
    s.regs a = some y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨hm, rfl, hl⟩ := found he
  have hh := hk e hm hl
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, nbeq] at hc
    have hv : (bif Nat.beq e.base 0 then 0 else slotOf s.regs key) = slotOf s.regs e.base := by
      rcases hc.1 with h0 | h0
      · rw [h0]; rfl
      · rw [h0]; unfold slotOf; cases Nat.beq key 0 <;> rfl
    rw [hv] at h
    have hx : e.eval x (slotOf s.regs e.base) = some y := by
      rcases hc.2 with hb | rfl
      · cases lane
        · have pr := e.project x (slotOf s.regs e.base)
          rw [Bool.not_eq_true'] at hb
          rw [hb] at pr
          exact pr.symm.trans h
        · exact h
      · exact h
    unfold Row.Holds at hh
    cases ht : e.tag with
    | counter | scale =>
      unfold Row.tag at ht
      unfold Row.eval at hx
      generalize e.v = u at ht hx
      cases u <;> first | cases ht; done | cases hx
    | num | stage => rw [ht] at hh; exact hh.trans hx
  · cases h

theorem Known.src (h : Setup k d) (hk : Known p x s.regs) {u : Src Nat}
    (hr : rowS p key lane (bif lane then x else 0) (slotOf s.regs key) u = some y) :
    s.val (env k d t) u = some y := by
  cases u with
  | reg a => exact hk.valAt hr
  | imm => exact hr
  | shared =>
    change some ((env k d t).window + _) = _
    rw [h.window t, Nat.zero_add]
    exact hr
  | disp a w j =>
    cases hn : Shield.valAt p key lane (bif lane then x else 0) (slotOf s.regs key) a with
    | none => rw [rowS,hn] at hr; cases hr
    | some n =>
      rw [rowS,hn] at hr
      simp at hr
      simp [TState.val,hk.valAt hn,hr]

theorem Known.args (h : Setup k d) (hk : Known p x s.regs) :
    ∀ {as : List (Src Nat)} {ys : List Nat},
      rowL p key lane (bif lane then x else 0) (slotOf s.regs key) as = some ys →
      as.mapM (s.val (env k d t)) = some ys
  | [], _, hr => by cases hr; rfl
  | a :: as, ys, hr => by
    unfold rowL at hr
    split at hr
    · rename_i h1 h2
      cases hr
      simp [List.mapM_cons, hk.src (t := t) h h1, Known.args h hk h2]
    · cases hr

theorem allAt_value {f : Nat → Nat → Bool} (hz : (zone p).has x = true)
    (h : allAt p key lane f = true) (regs : Nat → Option Nat) :
    f (bif lane then x else 0) (slotOf regs key) = true := by
  simp only [Zone.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hz
  have hv (x' : Nat)
      (hf : (bif Nat.beq key 0 then f x' 0 else (List.range 3).all (f x')) = true) :
      f x' (slotOf regs key) = true := by
    unfold slotOf
    cases h0 : Nat.beq key 0
    · rw [h0] at hf
      exact List.all_eq_true.1 hf _ (List.mem_range.2 (Nat.mod_lt _ (by decide)))
    · rw [h0] at hf
      exact hf
  apply hv
  cases lane with
  | false => exact h
  | true =>
    have h1 := List.all_eq_true.1 h (x - (zone p).lo) (List.mem_range.2 (by omega))
    rw [Nat.add_sub_of_le hz.1.1] at h1
    exact h1

end Lachesis.SparseAttention.Shield
