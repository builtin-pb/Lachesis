import Kernels.MegaMoe.OwnPull

/-! # The words of the barriers that a warp uses alone -/

namespace Lachesis
/-- A place that nobody uses is safe. -/
theorem Exec.Protected.unused {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {done : Prop} (none_ : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → False) (sp : G.space l ≠ .local) (near : ∀ {e}, ¬G.Remote e l) : G.Protected l done :=
  ⟨fun _ hw _ hi _ ha _ _ => (none_ hi (.inr hw) ha).elim, fun h1 h2 _ h3 _ _ => (none_ h2 (.inl h1) h3).elim, fun _ _ h1 h2 h3 => (none_ h1 h2 h3).elim, fun _ _ _ hb hi _ hbl => (none_ hi (.inr hb.1) hbl).elim, fun _ _ _ _ _ _ => sp, fun _ _ h => (near h).elim, fun _ _ _ h1 h2 h3 _ => (none_ h2 (.inr h1) h3).elim⟩
end Lachesis

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Event `a` sets up the barrier at `o` of block `c`. -/
def Sets (W : World k d C) (c o : Nat) (a : W.E) : Prop := ∃ (t : Thread k) (i : Nat) (n : MbCount), t.1.val = c ∧ W.H.ev a = .own t (t, i) 0 (.acc ⟨mb c o, .fresh n⟩)
/-- Event `a` is of a line past the opening, of block `c`. -/
def PastUse (W : World k d C) (c : Nat) (a : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (y : Ev Loc) (e0 : W.E), W.H.ev e0 = .own t (t, i) j y ∧ t.1.val = c ∧ 242 ≤ W.pc t i ∧ (e0 = a ∨ W.H.issueOf a = some e0)

/-- **A barrier that a warp uses alone is safe**, and its updates wait for the phase before. -/
theorem lone_mb {c o : Nat} {P : Rota Unit W.E} (hL : ∀ {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own t (t, i) j y → 242 ≤ W.pc t i → t.1.val = c → ∃ z, Lone W c o P z)
    (hU : ∀ {a : W.E} {o' : Nat}, ¬W.H.IsInit a → W.H.IsMemOp a → o ≤ o' → o' < o + 8 → W.H.In a (sm c o') → Sets W c o a ∨ PastUse W c a) (hS : ∀ {a a' : W.E}, Sets W c o a → Sets W c o a' → a = a') {o' : Nat} (h1 : o ≤ o') (h2 : o' < o + 8) :
    Safe W (sm c o') ∧ ∀ a, W.H.mbUpdate a → W.H.In a (sm c o') → Waited W a := by
  by_cases h : ∃ a, PastUse W c a
  · obtain ⟨a, t, i, j, y, e0, h3, h4, h5, -⟩ := h
    obtain ⟨z, L⟩ := hL h3 h5 h4
    exact ⟨L.safe h1 h2, fun a hmb hl => L.waited hmb h1 h2 hl⟩
  obtain ⟨hs1, hs2, -⟩ := home_sm W c o'
  have use : ∀ {a : W.E}, ¬W.H.IsInit a → W.H.IsMemOp a → W.H.In a (sm c o') → Sets W c o a := fun hi hm hl => (hU hi hm h1 h2 hl).resolve_right fun hp => h ⟨_, hp⟩
  have near : ∀ {e : W.E}, ¬W.H.Remote e (sm c o') := fun {e} hr => by
    have hi := hr.not_init
    obtain ⟨hmo, hl, -, hne⟩ := hr
    obtain ⟨t, i, n, h3, h4⟩ := use hi hmo hl
    rw [hs1] at hne
    exact hne (by unfold Exec.originCta; rw [h4]; exact (cta_own h4).trans h3)
  constructor
  · by_cases he : ∃ e, ¬W.H.IsInit e ∧ W.H.IsMemOp e ∧ W.H.In e (sm c o')
    · obtain ⟨z, g1, g2, g3⟩ := he
      have hz := use g1 g2 g3
      obtain ⟨t, i, n, h3, h4⟩ := id hz
      refine .lone W.ha z h4 (fun hi hm hl => hS (use hi hm hl) hz) (fun {w} hw hwl => ?_) (by rw [hs2]; decide) near
      obtain ⟨l, v, hw⟩ := hw
      simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hwl
      subst hwl
      rw [sm_def] at hw
      simp only [Exec.wv, hw, W.he.initial_value hw]; rfl
    · exact .unused (fun hi hm hl => he ⟨_, hi, hm, hl⟩) (by rw [hs2]; decide) near
  · intro a hmb hl _
    exfalso
    have hu : (W.H.upd? a).isSome := by rcases hmb with ⟨_, _, h⟩ | h <;> rw [h] <;> rfl
    have hw : ¬W.H.IsInit a ∧ W.H.IsMemOp a := by
      refine ⟨by rintro ⟨_, _, h⟩; simp [Exec.upd?, Exec.acc?, h] at hu, ?_⟩
      unfold Exec.upd? at hu
      left
      cases h : W.H.acc? a with
      | none => simp [h] at hu
      | some x => rcases x with ⟨p, op⟩; cases op <;> simp [h] at hu; simp [Exec.Reads, h, Op.reads]
    obtain ⟨t, i, n, h3, h4⟩ := use hw.1 hw.2 hl
    simp [Exec.upd?, Exec.acc?, h4, Op.mapR] at hu

namespace World
theorem Adds.past {t : Thread k} {i c o a1 : Nat} {x : Int} {a i0 : W.E} (h : Adds W t i c o a1 x a i0) (hc : t.1.val = c) (h2 : 242 ≤ W.pc t i) : PastUse W c a := by
  rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h3⟩
  · exact ⟨t, i, _, _, a, h, hc, h2, .inl rfl⟩
  · exact ⟨t, i, _, _, i0, h1, hc, h2, .inr (by simp [Exec.issueOf, h3])⟩
theorem Asks.past {c o : Nat} {a : W.E} (h : Asks W c o a) : PastUse W c a := by
  obtain ⟨t, i, j, _, _, _, _, h1, -, h2, h3⟩ := h
  exact ⟨t, i, j, _, a, h1, h3, h2, .inl rfl⟩

/-- **The barriers of the warps' places for rows are safe.** -/
theorem pull_mb {N : Nat → Nat} (TN : Totals W N) : SafeMb W 205632 205664 := by
  have key : ∀ {c o : Nat}, 205632 ≤ o → o < 205664 → Safe W (sm c o) ∧ ∀ a, W.H.mbUpdate a → W.H.In a (sm c o) → Waited W a := fun {c o} h1 h2 => by
    obtain ⟨w, hw, h3, h4⟩ : ∃ w < 4, 205632 + 8 * w ≤ o ∧ o < 205632 + 8 * w + 8 := ⟨(o - 205632) / 8, by omega, by omega, by omega⟩
    refine lone_mb (P := pullP W c w) (fun he h242 hc => pull_rules TN hw he h242 hc) (fun {a o'} hi hm h5 h6 hl => ?_) (fun {a a'} ha ha' => ?_) h3 h4
    · by_cases hwr : W.H.Writes a
      · rcases pull_writes TN hw hi hwr h5 h6 hl with ⟨t, i, n, g1, -, -, -, -, g6⟩ | ⟨m, p, t, i, a1, x, i0, g1, -, -, -, -, g6, g7⟩
        · exact .inl ⟨t, i, n, g1, g6⟩
        · exact .inr (Adds.past g7 g1 (by rcases seat_line g6 with h | h <;> omega))
      · exact .inr (Asks.past (pull_reads TN hw hi (hm.resolve_right hwr) hwr h5 h6 hl))
    · have at_ : ∀ {a : W.E}, Sets W c (205632 + 8 * w) a → ∃ (t : Thread k) (i : Nat) (n : MbCount), t.1.val = c ∧ ln t = w ∧ W.pc t i = 135 ∧ i < (W.runs t).length ∧ W.Past t i ∧ W.H.ev a = .own t (t, i) 0 (.acc ⟨mb c (205632 + 8 * w), .fresh n⟩) := fun {a} ⟨t, i, n, g1, g2⟩ => by
        rcases pull_writes TN hw (o := 205632 + 8 * w) (not_init_own g2) (by simp [Exec.Writes, Exec.acc?, g2, Op.writes, Op.mapR]) le_rfl (by omega) (by unfold Exec.In Exec.fp; rw [g2]; exact mem_mb.2 ⟨rfl, le_rfl, by omega⟩) with h | ⟨m, p, t', i', a1, x, i0, -, -, -, -, -, -, g7⟩
        · exact h
        · have := g7.hit.reads.1
          simp [Exec.Reads, Exec.acc?, g2, Op.reads, Op.mapR] at this
      obtain ⟨t, i, n, g1, g2, g3, g4, g5, g6⟩ := at_ ha
      obtain ⟨u, j, n', k1, k2, k3, k4, k5, k6⟩ := at_ ha'
      obtain ⟨rfl, rfl⟩ := init_row_once (Fin.ext (g1.trans k1.symm)) (g2.trans k2.symm) g4 g5 g3 k4 k5 k3
      obtain ⟨-, -, n, -, hrec⟩ := init_row g4 g5 g3
      exact own_one (List.getElem?_eq_getElem g4) (by rw [hrec]; rfl) g6 k6
  exact ⟨fun c o h1 h2 => (key h1 h2).1, fun c o a h1 h2 hmb hl => (key h1 h2).2 a hmb hl⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.pull_mb
