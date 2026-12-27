import Kernels.GatedDelta.TruthLane
import Kernels.GatedDelta.HostArith

/-! # What a register holds wherever it is still read

A list of registers with numbers grows from the thread's own numbers and the launch's parameters. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} (H : History k d) (t : Thread k) (n : Nat)

/-- The records before the `n`-th are performed, as far as they are the thread's own. -/
def History.Past : Prop := ∀ j < n, H.Here t j

/-- Each register of the list holds its number wherever it is still read, up to the `n`-th state. -/
def History.Known (K : Regs) : Prop := ∀ i ≤ n, (H.st t i).pc < Site.length → ∀ z ∈ K, inS (spanOf z.1) (H.st t i).pc = true → (H.st t i).regs z.1 = some z.2

variable {H t n} {K : Regs}

namespace History.Known

theorem nil : H.Known t n [] := fun _ _ _ _ h => by cases h

theorem mono (hK : H.Known t n K) {m : Nat} (h : m ≤ n) : H.Known t m K := fun i hi => hK i (hi.trans h)

theorem add (hn : n ≤ (H.runs t).length) (hK : H.Known t n K) (x c : Nat) (hx : Nat.blt x regs = true)
    (first : inS (spanOf x) 0 = false ∨ (env k d t).start.regs x = some c)
    (defs : ∀ {i r}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc ∈ defsOf x → (H.st t (i + 1)).regs x = some c) : H.Known t n ((x, c) :: K) := by
  have hx := Nat.blt_eq.mp hx
  have T := H.st_tape t
  intro i
  induction i with
  | zero =>
    intro hi hp z hz hs
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [T.zero] at hs ⊢
      exact first.resolve_left (by rw [show inS (spanOf x) 0 = true from hs]; simp)
    · exact hK 0 hi hp z hz hs
  | succ i ih =>
    intro hi hp z hz hs
    rcases List.mem_cons.1 hz with rfl | hz
    · have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
      have w := T.went H.setup hr
      have hlt := T.lt H.setup hr
      by_cases hd : (H.st t i).pc ∈ defsOf x
      · exact defs hi hr hd
      · rcases w.goes with hg | hg
        · rw [w.keep x fun hm => hd ((line_is hlt).writes x hm)]
          exact ih (by omega) hlt (x, c) (List.mem_cons_self ..) ((span_in hx hlt hg hs).resolve_right hd)
        · rw [hg, H.setup.length t] at hp; omega
    · exact hK _ hi hp z hz hs

/-- One of the thread's own numbers. -/
theorem own (hn : n ≤ (H.runs t).length) (hK : H.Known t n K) (x c : Nat) (hx : Nat.blt x regs = true) (h0 : [t.2.val, t.1.val, k.nctas, 1, 1, 0, 0, 0][x]? = some c)
    (hd : defsOf x = []) : H.Known t n ((x, c) :: K) :=
  hK.add hn x c hx (.inr (by rw [show (env k d t).start.regs = _ from H.setup.initial t]; exact h0)) fun _ _ h => by rw [hd] at h; cases h

omit H n in
theorem _root_.Lachesis.GatedDelta.mem_lookup {x v : Nat} : ∀ {K : Regs}, K.lookup x = some v → (x, v) ∈ K
  | [], h => by simp at h
  | (y, c) :: K, h => by
    rw [List.lookup_cons] at h
    by_cases e : x = y
    · subst e; simp at h; simp [h]
    · rw [beq_eq_false_iff_ne.mpr e] at h
      exact List.mem_cons_of_mem _ (mem_lookup h)

theorem vals_at (hK : H.Known t n K) {i : Nat} (hi : i ≤ n) {p : Nat} (hp : (H.st t i).pc = p) (hlt : Nat.blt p Site.length = true) :
    ∀ {xs : List (Src Nat)} {ns : List Nat}, vals 0 K xs = some ns → (regsOf xs).all (fun x => inS (spanOf x) p) = true → xs.mapM ((H.st t i).val (env k d t)) = some ns
  | [], _, h, _ => h
  | a :: xs, ns, h, live => by
    rw [List.all_eq_true] at live
    have reg : ∀ {x v}, K.lookup x = some v → x ∈ regsOf (a :: xs) → (H.st t i).regs x = some v := fun h hm =>
      hK i hi (by rw [hp]; exact Nat.blt_eq.mp hlt) _ (mem_lookup h) (by rw [hp]; exact live _ hm)
    unfold vals at h
    split at h
    · rename_i v vs hv hvs
      cases h
      have h2 := vals_at hK hi hp hlt hvs (List.all_eq_true.2 fun x hx => live x (by cases a <;> simp [regsOf, hx]))
      have h1 : (H.st t i).val (env k d t) a = some v := by
        cases a with
        | reg x => exact reg hv (by simp [regsOf])
        | imm m => exact hv
        | shared m => simp only [TState.val, H.setup.window t]; exact hv
        | disp x w j =>
          cases hz : K.lookup x with
          | none => simp [opd, hz] at hv
          | some u =>
            have := reg hz (by simp [regsOf])
            simp only [opd, hz] at hv
            simp only [TState.val, this]; exact hv
      simp only [List.mapM_cons, h1, h2]; rfl
    · cases h

/-- What an arithmetic line computes. -/
theorem alu (hn : n ≤ (H.runs t).length) (hK : H.Known t n K) (p : Nat) {x : Nat} {o : AluOp} {xs : List (Src Nat)} {ns : List Nat} (hl : line p = (none, .alu o x xs))
    (hd : defsOf x = [p]) (hv : vals 0 K xs = some ns) (side : (Nat.blt x regs && !inS (spanOf x) 0 && detOp o && Nat.beq xs.length o.arity && Nat.blt p Site.length && (regsOf xs).all fun x => inS (spanOf x) p) = true) :
    H.Known t n ((x, o.apply ns) :: K) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at side
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := side
  refine hK.add hn x _ h1 (.inl h2) fun {i r} hi hr hp => ?_
  rw [hd, List.mem_singleton] at hp
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  rw [hp, hl] at hc
  exact alu_step (by rw [hp]; exact hc) h4 h3 (hK.vals_at hi.le hp h5 hv h6) (T.next hr)

/-- What a parameter load gives. -/
theorem par (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hK : H.Known t n K) (p j : Nat) {x w a : Nat} {ds : List Nat} (hl : line p = (none, .ld .weak (.sp .param) w ds (.imm a)))
    (hd : defsOf x = [p]) (hx : ds[j]? = some x) (side : (Nat.blt x regs && !inS (spanOf x) 0 && decide ds.Nodup && parFits a w ds.length) = true) :
    H.Known t n ((x, (k.arg (a / 262144 - 1)).field (a % 262144 + j * w) w) :: K) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at side
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := side
  refine hK.add hn x _ h1 (.inl h2) fun {i r} hi hr hp => ?_
  rw [hd, List.mem_singleton] at hp
  exact H.par hr (past i hi) (by rw [hp]; exact hl) h3 h4 hx

/-- Ask for a register's number. -/
theorem get (hK : H.Known t n K) {i : Nat} (hi : i ≤ n) {p : Nat} (hp : (H.st t i).pc = p) (x : Nat) {c : Nat} (hc : K.lookup x = some c)
    (side : (Nat.blt p Site.length && inS (spanOf x) p) = true) : (H.st t i).regs x = some c := by
  rw [Bool.and_eq_true] at side
  exact hK i hi (by rw [hp]; exact Nat.blt_eq.mp side.1) _ (mem_lookup hc) (by rw [hp]; exact side.2)

end History.Known

/-- The warp's number, from the thread's. -/
theorem History.known_tid (H : History k d) (t : Thread k) {n : Nat} (hn : n ≤ (H.runs t).length) :
    H.Known t n [(98, wp t), (97, t.2.val), (0, t.2.val)] := by
  have h0 := (Known.nil (H := H) (t := t) (n := n)).own hn 0 t.2.val rfl rfl (by decide +kernel)
  have h1 := h0.alu hn 70 rfl (by decide +kernel) rfl (by decide +kernel)
  have h2 := h1.alu hn 71 rfl (by decide +kernel) rfl (by decide +kernel)
  have ht := H.setup.tid t
  have e1 : AluOp.apply .mov [t.2.val] = t.2.val := rfl
  have e2 : AluOp.apply (.shr 32 false) [AluOp.apply .mov [t.2.val], 5] = wp t := by
    rw [e1, a_shr_div (P := 32) (by decide), Nat.mod_eq_of_lt (by omega)]
  rw [e2, e1] at h2; exact h2

end Lachesis.GatedDelta
