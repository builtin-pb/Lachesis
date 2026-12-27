import Kernels.GatedDelta.TruthTame

/-! # What registers hold in a stretch, from those that stand still there -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- Each register of the list that is still read holds its number. -/
def At (s : State) (K : Regs) : Prop := ∀ z ∈ K, inS (spanOf z.1) s.pc = true → s.regs z.1 = some z.2

theorem At.append {s : State} {K K' : Regs} (h : At s K) (h' : At s K') : At s (K ++ K') := fun z hz =>
  (List.mem_append.1 hz).elim (h z) (h' z)

theorem At.get {s : State} {K : Regs} (h : At s K) (x : Nat) {c p : Nat} (hp : s.pc = p) (hc : K.lookup x = some c) (hs : inS (spanOf x) p = true) : s.regs x = some c :=
  h _ (mem_lookup hc) (by rw [hp]; exact hs)

theorem At.vals (h : Setup k d) (t : Thread k) {s : State} {K : Regs} (hK : At s K) {p : Nat} (hp : s.pc = p) :
    ∀ {xs : List (Src Nat)} {ns : List Nat}, vals 0 K xs = some ns → (regsOf xs).all (fun x => inS (spanOf x) p) = true → xs.mapM (s.val (env k d t)) = some ns
  | [], _, e, _ => e
  | a :: xs, ns, e, live => by
    rw [List.all_eq_true] at live
    have reg : ∀ {x v}, K.lookup x = some v → x ∈ regsOf (a :: xs) → s.regs x = some v := fun e hm => hK.get _ hp e (live _ hm)
    unfold Flow.vals at e
    split at e
    · rename_i v vs hv hvs
      cases e
      have h2 := At.vals h t hK hp hvs (List.all_eq_true.2 fun x hx => live x (by cases a <;> simp [regsOf, hx]))
      have h1 : s.val (env k d t) a = some v := by
        cases a with
        | reg x => exact reg hv (by simp [regsOf])
        | imm m => exact hv
        | shared m => simp only [TState.val, h.window t]; exact hv
        | disp x w j =>
          cases hz : K.lookup x with
          | none => simp [opd, hz] at hv
          | some u =>
            have := reg hz (by simp [regsOf])
            simp only [opd, hz] at hv
            simp only [TState.val, this]; exact hv
      simp only [List.mapM_cons, h1, h2]; rfl
    · cases e

namespace History
variable (H : History k d) (t : Thread k) (n : Nat)

variable {H t n} in
theorem Known.at {K : Regs} (hK : H.Known t n K) {i : Nat} (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) : At (H.st t i) K := hK i hi hp

variable {H t n} in
/-- Take one register from a list, with its number in another form. -/
theorem Known.pick {K K' : Regs} (hK : H.Known t n K) (x : Nat) {c c' : Nat} (hc : K.lookup x = some c) (e : c = c') (hK' : H.Known t n K') : H.Known t n ((x, c') :: K') :=
  fun i hi hp z hz hs => (List.mem_cons.1 hz).elim (fun h => by subst h; rw [← e]; exact hK i hi hp (x, c) (mem_lookup hc) hs) fun h => hK' i hi hp z h hs

noncomputable def num (i r : Nat) : Nat := ((H.st t i).regs r).getD 0

/-- In the lines `I`, where `C` holds, the registers of `K` hold their numbers, which may depend on what is written nowhere there. -/
def Local (I : List (Nat × Nat)) (C : (Nat → Nat) → Prop) (K : (Nat → Nat) → Regs) : Prop :=
  ∀ i ≤ n, (H.st t i).pc < Site.length → inS I (H.st t i).pc = true → C (H.num t i) → At (H.st t i) (K (H.num t i))

variable {H t n} {I X : List (Nat × Nat)} {C : (Nat → Nat) → Prop} {K : (Nat → Nat) → Regs}

theorem Local.nil : H.Local t n I C fun _ => [] := fun _ _ _ _ _ _ h => by cases h

theorem Local.mono (hK : H.Local t n I C K) {m : Nat} (h : m ≤ n) : H.Local t m I C K := fun i hi => hK i (hi.trans h)

/-- A register that stands still holds its own number. -/
theorem Local.self (hn : n ≤ (H.runs t).length) (hK : H.Local t n I C K) (y : Nat) (hy : Nat.blt y regs = true) : H.Local t n I C fun v => (y, v y) :: K v := by
  intro i hi hp hI hC z hz hs
  rcases List.mem_cons.1 hz with rfl | hz
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((H.st_tape t).full H.setup (hi.trans hn) hp y (Nat.blt_eq.mp hy) hs)
    simp only [num, hv, Option.getD_some]
  · exact hK i hi hp hI hC z hz hs

/-- The registers `ys` stand still over a line of `I`. -/
theorem still (ys : List Nat) (hy : (ys.all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS I q) = true) {i : Nat} {r : Rec} (hr : (H.runs t)[i]? = some r)
    (hI : inS I (H.st t i).pc = true) : ∀ y ∈ ys, H.num t (i + 1) y = H.num t i y := by
  intro y hy'
  have h := List.all_eq_true.1 hy y hy'
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.not_eq_true'] at h
  have T := H.st_tape t
  unfold num
  rw [(T.went H.setup hr).keep y fun hm => ?_]
  have := h.2 _ ((defs_iff (T.lt H.setup hr) h.1).2 hm)
  rw [this] at hI; cases hI

theorem Local.add (hn : n ≤ (H.runs t).length) (hK : H.Local t n I C K) (hc : closed I X = true) (ys : List Nat)
    (hy : (ys.all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS I q) = true) (x : Nat) (c : (Nat → Nat) → Nat)
    (dep : ∀ v v', (∀ y ∈ ys, v y = v' y) → (C v → C v') ∧ c v = c v')
    (side : (Nat.blt x regs && !inS I 0 && X.all fun z => !inS (spanOf x) z.2) = true)
    (defs : ∀ {i r}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc ∈ defsOf x → inS I (H.st t i).pc = true → C (H.num t i) → (H.st t (i + 1)).regs x = some (c (H.num t i))) :
    H.Local t n I C fun v => (x, c v) :: K v := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.blt_eq] at side
  obtain ⟨⟨hx, h0⟩, hX⟩ := side
  have T := H.st_tape t
  intro i
  induction i with
  | zero => intro _ _ hI; rw [T.zero] at hI; exact absurd h0 (by rw [show inS I 0 = true from hI]; simp)
  | succ i ih =>
    intro hi hp hI hC z hz hs
    rcases List.mem_cons.1 hz with rfl | hz
    · have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
      have w := T.went H.setup hr
      have hlt := T.lt H.setup hr
      rcases w.goes with hg | hg
      · rcases closed_in hc hlt hg hI with h1 | h1
        · have st := still (H := H) ys hy hr h1
          have hC' := (dep _ _ st).1 hC
          have e := (dep _ _ st).2
          simp only at hs ⊢
          by_cases hd : (H.st t i).pc ∈ defsOf x
          · rw [defs hi hr hd h1 hC', e]
          · rw [w.keep x fun hm => hd ((defs_iff hlt hx).2 hm), e]
            exact ih (by omega) hlt h1 hC' (x, c (H.num t i)) (List.mem_cons_self ..) ((span_in hx hlt hg hs).resolve_right hd)
        · have := hX _ h1; rw [this] at hs; cases hs
      · rw [hg, H.setup.length t] at hp; omega
    · exact hK _ hi hp hI hC z hz hs

/-- What arithmetic lines compute, one or two that write the register. -/
theorem Local.alu (hn : n ≤ (H.runs t).length) (hK : H.Local t n I C K) {K0 : Regs} (h0 : H.Known t n K0) (hc : closed I X = true) (ys : List Nat)
    (hy : (ys.all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS I q) = true) (p : Nat) {x : Nat} {o : AluOp} {xs : List (Src Nat)} {ns : (Nat → Nat) → List Nat}
    (hl : line p = (none, .alu o x xs)) (hd : (defsOf x).filter (inS I) = [p]) (hv : ∀ v, vals 0 (K v ++ K0) xs = some (ns v))
    (dep : ∀ v v', (∀ y ∈ ys, v y = v' y) → (C v → C v') ∧ ns v = ns v')
    (side : (Nat.blt x regs && !inS I 0 && X.all fun z => !inS (spanOf x) z.2) = true)
    (side' : (detOp o && Nat.beq xs.length o.arity && (regsOf xs).all fun x => inS (spanOf x) p) = true) : H.Local t n I C fun v => (x, o.apply (ns v)) :: K v := by
  simp only [Bool.and_eq_true] at side'
  obtain ⟨⟨h3, h4⟩, h6⟩ := side'
  refine hK.add hn hc ys hy x (fun v => o.apply (ns v)) (fun v v' h => ⟨(dep v v' h).1, congrArg _ (dep v v' h).2⟩) side fun {i r} hi hr hp hI hC => ?_
  have hp : (H.st t i).pc = p := by
    have : (H.st t i).pc ∈ (defsOf x).filter (inS I) := List.mem_filter.2 ⟨hp, hI⟩
    rw [hd] at this; simpa using this
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  have hlt := T.lt H.setup hr
  rw [hp, hl] at hcd
  exact alu_step (by rw [hp]; exact hcd) h4 h3 (((hK i hi.le hlt hI hC).append (h0.at hi.le hlt)).vals H.setup t hp (hv _) h6) (T.next hr)

end History
end Lachesis.GatedDelta

namespace Lachesis.GatedDelta.History
open Front Flow Warp
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {n : Nat} {I X : List (Nat × Nat)} {C : (Nat → Nat) → Prop} {K K' : (Nat → Nat) → Regs}

theorem Local.pick (hK : H.Local t n I C K) (x : Nat) {c c' : (Nat → Nat) → Nat} (hc : ∀ v, (K v).lookup x = some (c v)) (e : ∀ v, C v → c v = c' v) (hK' : H.Local t n I C K') :
    H.Local t n I C fun v => (x, c' v) :: K' v :=
  fun i hi hp hI hC z hz hs => (List.mem_cons.1 hz).elim (fun h => by subst h; simp only; rw [← e _ hC]; exact hK i hi hp hI hC (x, c _) (mem_lookup (hc _)) hs) fun h => hK' i hi hp hI hC z h hs

/-- What one arithmetic line computes there. -/
theorem Local.line (hK : H.Local t n I C K) {K0 : Regs} (h0 : H.Known t n K0) {i : Nat} {r : Rec} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hI : inS I (H.st t i).pc = true) (hC : C (H.num t i))
    {p : Nat} (hp : (H.st t i).pc = p) {x : Nat} {o : AluOp} {xs : List (Src Nat)} {ns : List Nat}
    (hl : line p = (none, .alu o x xs)) (hv : vals 0 (K (H.num t i) ++ K0) xs = some ns)
    (side' : (detOp o && Nat.beq xs.length o.arity && (regsOf xs).all fun x => inS (spanOf x) p) = true) : (H.st t (i + 1)).regs x = some (o.apply ns) := by
  simp only [Bool.and_eq_true] at side'
  obtain ⟨⟨h3, h4⟩, h6⟩ := side'
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  have hlt := T.lt H.setup hr
  rw [hp, hl] at hcd
  exact alu_step (by rw [hp]; exact hcd) h4 h3 (((hK i hi.le hlt hI hC).append (h0.at hi.le hlt)).vals H.setup t hp hv h6) (T.next hr)

theorem Local.weaken (hK : H.Local t n I C K) {I' : List (Nat × Nat)} {C' : (Nat → Nat) → Prop} (hI : ∀ p, inS I' p = true → inS I p = true) (hC : ∀ v, C' v → C v) : H.Local t n I' C' K :=
  fun i hi hp h hc => hK i hi hp (hI _ h) (hC _ hc)

end Lachesis.GatedDelta.History
