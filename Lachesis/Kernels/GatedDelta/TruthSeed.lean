import Kernels.GatedDelta.TruthRead

/-! # What the seeds of a map write: the bytes of the parameter -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

def seedBase : Regs := [(65, 3670016), (62, 2621440), (61, 2097152), (60, 1572864)]

/-- Number `j` of the seed at `p` is loaded just once, from the parameter that is as far in as the map. -/
noncomputable def seedOk (p j : Nat) : Bool := match stForm (line p), line p with
  | some (_, o), (none, .st _ _ _ _ xs) => match xs[j]? with
    | some (.reg r) => match defsOf r with
      | [p'] => match line p' with
        | (none, .ld .weak (.sp .param) w ds (.disp y 64 (.ofNat o'))) => match seedBase.lookup y with
          | some b => Nat.beq w 8 && decide ds.Nodup && parFits (b + o') 8 ds.length && Nat.beq ((b + o') / 262144 - 1) (mapParam (Fin.ofNat 4 (o / 128))) && (ds[ds.idxOf r]? == some r) &&
            Nat.beq ((b + o') % 262144 + ds.idxOf r * 8) (8 * (o % 128 / 8 + j)) && Nat.blt p' Site.length && inS (spanOf y) p' && Nat.blt r regs && !inS (spanOf r) 0 && inS (spanOf r) p
          | none => false
        | _ => false
      | _ => false
    | _ => false
  | _, _ => false

theorem seeds_ok : seedLines.all (fun p => (List.range 4).all (seedOk p)) = true := by decide +kernel

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

theorem known_base (hn : n ≤ (H.runs t).length) : H.Known t n seedBase :=
  ((((Known.nil (H := H) (t := t) (n := n)).alu hn 36 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 37 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 38 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 41 rfl (by decide +kernel) rfl (by decide +kernel)

/-- The numbers of a seed. -/
theorem seed_reg (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : (H.st t i).pc ∈ seedLines) {j : Nat} (hj : j < 4) {o x : Nat} (hf : stForm (line (H.st t i).pc) = some (x, o))
    {xs : List (Src Nat)} (hl : line (H.st t i).pc = (none, .st .weak (.sp .global) 8 (.disp x 64 (o : Nat)) xs)) :
    ∃ a, xs[j]? = some a ∧ (H.st t i).val (env k d t) a = some ((k.arg (mapParam (Fin.ofNat 4 (o / 128)))).field (8 * (o % 128 / 8 + j)) 8) := by
  have ok := List.all_eq_true.1 (List.all_eq_true.1 seeds_ok _ hp) j (List.mem_range.2 hj)
  unfold seedOk at ok
  rw [hf, hl] at ok
  simp only at ok
  split at ok
  · rename_i r hr
    split at ok
    · rename_i p' hd
      split at ok
      · rename_i w ds y o' hl'
        split at ok
        · rename_i b hb
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at ok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok
          refine ⟨_, hr, ?_⟩
          have K0 := known_base (H := H) (t := t) hn
          have hb' : b + o' < 2 ^ 64 := by
            obtain ⟨v, -, e, h, -⟩ := parFits_iff h2
            have : b ≤ 3670016 := by
              have := mem_lookup hb
              simp only [seedBase, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
              omega
            have : mapParam (Fin.ofNat 4 (o / 128)) ≤ 13 := by
              have : ∀ q : Fin 4, mapParam q ≤ 13 := by decide
              exact this _
            omega
          have K := (Known.nil (H := H) (t := t) (n := n)).add hn r ((k.arg (mapParam (Fin.ofNat 4 (o / 128)))).field (8 * (o % 128 / 8 + j)) 8) (Nat.blt_eq.mpr h8) (.inl h9) fun {i r'} hi hr' hd' => by
            rw [hd, List.mem_singleton] at hd'
            have hy := K0.get hi.le hd' y hb (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h6, h7⟩)
            rw [H.par_at hr' (past i hi) (by rw [hd']; exact hl') (disp_val hy hb') h1 h2 h4, h3, h5]
          exact K.get hi rfl r (by simp) (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr (by
            have := List.all_eq_true.1 seeds_form _ hp
            rw [hf] at this
            simp only [Bool.and_eq_true, Nat.blt_eq] at this; exact this.2), h10⟩)
        · cases ok
      · cases ok
    · cases ok
  · cases ok

end History
end Lachesis.GatedDelta
