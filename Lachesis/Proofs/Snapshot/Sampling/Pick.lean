import Proofs.Snapshot.Sampling.Out
import Proofs.Snapshot.Sampling.Draw

/-! # The pick: the token two words name, or the end with none (lines 970 to 985) -/
namespace Lachesis.Samp
open Front Lockstep.Read
open Lockstep hiding arg
open Targets.FiTopkToppSampling hiding text V

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {Says : Option Nat → Prop} {t low high q g n b e p far : Nat} {s : Option Nat} {C : Nat → Cfg ℓ.nthreads}
  {r : Nat → Fin ℓ.nthreads → StepOut Loc} {L D : List Nat} {C0 : Cfg ℓ.nthreads}

set_option maxRecDepth 8000

/-- Where the lines since have only read the array from byte `far` on, the phase stays clear below. -/
theorem clear_reads (S : Sweep table c b e C r) (hi : p ≤ e) (range : D.all (fun m => Nat.ble b m && Nat.blt m p) = true)
    {far' : Nat} (le : far ≤ far') (ph : Lockstep.Phase reach c C r p far' D L) (reads : (D.all fun m => (table.line m).any fun l => match l.2 with
      | .ld _ (.sp .shared) _ _ (.shared n) => Nat.ble (1024 + far) n
      | _ => false) = true) : Clear ℓ c far L (C p) := by
  refine ⟨fun v fp k hl => ?_, ph.near⟩
  rcases ph.log v fp k hl with h | ⟨m, hm, on, acc⟩
  · exact fun j hj => ⟨le.trans (h j hj).1, (h j hj).2⟩
  have rg := List.all_eq_true.mp range m hm
  have rd := List.all_eq_true.mp reads m hm
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at rg
  cases line : table.line m with
  | none => rw [line] at rd; cases rd
  | some l =>
    obtain ⟨g, i⟩ := l
    rw [line, Option.any_some] at rd
    split at rd
    swap
    · cases rd
    rename_i sem w ds n eq
    dsimp only at eq
    subst eq
    obtain ⟨-, rfl, fps, hf, m'⟩ := (S.acc rg.1 (by omega) on line fp k).mp acc
    obtain ⟨-, rfl⟩ := S.flat.elems hf
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m'
    have := cell_mem.mp hj
    have rd := Nat.le_of_ble_eq_true rd
    change n - 1024 + i * w ≤ j ∧ _ at this
    exact ⟨by omega, rfl⟩

theorem pick (K : Known ℓ c) (O : Outlets ℓ c) (P : Picked ℓ c t low high q g s C0)
    (nothing : s = none → voc ℓ < 2 ^ 31 → Says none)
    (next : ∀ C' x, s = some x → Pivot ℓ c t low high q g x C' → Wins program c (End ℓ c Says) n C') :
    Wins program c (End ℓ c Says) (n + 1 + (986 - 970)) C0 := by
  have H := K.shape
  have small := K.inputs.small
  obtain ⟨L0, clear⟩ := P.clear
  obtain ⟨a, b, wa, wb, rfl⟩ := P.words
  have la : a < 2 ^ 32 := wa.1
  have lb : b < 2 ^ 32 := wb.1
  -- where everyone is on the way, to any line
  have way : ∀ {C r e}, C 970 = C0 → Sweep table c 970 e C r → (∀ u, On C 970 u) ∧ Sound (c := c) written fixed (C 970) ∧
      (971 ≤ e → Holds (C 971).mem (cells c table 4 2048) a ∧ Holds (C 971).mem (cells c table 4 2052) b) ∧
      (973 ≤ e → ∀ u, V (C 973) u 994 = a ∧ V (C 973) u 995 = if a = voc ℓ then 0 else 1) ∧
      (976 ≤ e → a = voc ℓ → ∀ u, On C 974 u ∧ V (C 976) u 994 = b ∧ V (C 976) u 996 = if b = 2 ^ 32 - 1 then 0 else 1) := by
    intro C r e h0 S
    have on (u) : On C 970 u := by rw [On, h0]; exact P.here u
    have snd0 : Sound (c := c) written fixed (C 970) := h0 ▸ P.sound
    have calm (n) : Calm (C 970) c table 4 n := fun v fp k hl ⟨l, h1, h2⟩ => by
      obtain ⟨j, -, rfl⟩ := mem_cells.mp h1
      exact ((clear 0).log v fp k (h0 ▸ hl) _ h2).2
    have words : 971 ≤ e → Holds (C 971).mem (cells c table 4 2048) a ∧ Holds (C 971).mem (cells c table 4 2052) b := fun hi =>
      ⟨keep H S snd0 le_rfl (by omega) hi (by rw [size]; omega) (calm _) (by by_reduction) (by omega) (h0 ▸ wa),
        keep H S snd0 le_rfl (by omega) hi (by rw [size]; omega) (calm _) (by by_reduction) (by omega) (h0 ▸ wb)⟩
    have first : 973 ≤ e → ∀ u, V (C 973) u 994 = a ∧ V (C 973) u 995 = if a = voc ℓ then 0 else 1 := fun hi u => by
      have h := (line% S (on u) 971 973).unique (words (by omega)).1
      have h' := line% S (on u) 972 973 [h, (fix% S snd0 (on u) 11 973).trans (r11 H c u)]
      rw [keep32 la, show ℓ.args.getD 8 0 % 4294967296 = voc ℓ from keep32 small] at h'
      exact ⟨h, h'.trans (by split_ifs <;> rfl)⟩
    refine ⟨on, snd0, words, first, fun hi e u => ?_⟩
    have on974 := fall% S (on u) 973 ((first (by omega) u).2.trans (ite_eq_left e))
    have h := line% S on974 974 976
    rw [S.mem (p := 971) (by by_reduction) (by omega) (by omega) (by omega)] at h
    have h := h.unique (words (by omega)).2
    have h' := line% S on974 975 976 [h]
    rw [keep32 lb] at h'
    exact ⟨on974, h, h'.trans (by split_ifs <;> omega)⟩
  -- who comes past the two branches, and who stores
  have late : ∀ {C r e p u}, C 970 = C0 → Sweep table c 970 e C r → 977 ≤ p → p < 986 → p ≤ e → On C p u →
      a = voc ℓ ∧ b = 2 ^ 32 - 1 ∧ (979 ≤ p → u.val = 0) := by
    intro C r e p u h0 S h1 h2 hi on'
    obtain ⟨on, snd0, -, first, second⟩ := way h0 S
    have e1 : a = voc ℓ := by
      by_contra no
      exact (S.taken (p := 973) (by omega) (by omega) (at% S (on u) 973) (g := some (995, true)) (t := 986) rfl
        (by simp [(first (by omega) u).2, no])).2 p (by omega) h2 hi on'
    obtain ⟨on974, -, two⟩ := second (by omega) e1 u
    have e2 : b = 2 ^ 32 - 1 := by
      by_contra no
      exact (S.taken (p := 976) (by omega) (by omega) (at% S on974 976) (g := some (996, true)) (t := 986) rfl
        (by simp only [act_pos, two, ite_eq_right no]; decide)).2 p (by omega) h2 hi on'
    refine ⟨e1, e2, fun h3 => ?_⟩
    have on977 := fall% S on974 976 (two.trans (ite_eq_left e2))
    have flag := line% S on977 977 978 [(fix% S snd0 on977 22 978).trans (fixed% fixed c u 22)]
    have := H.lt u
    rw [r1 H] at flag
    by_contra z
    exact (S.taken (p := 978) (by omega) (by omega) (at% S on977 978) (g := some (997, true)) (t := 1504) rfl
      (by rw [act_pos, flag, ite_eq_left (by omega)]; decide)).2 p (by omega) (by omega) hi on'
  have lines : globals 970 986 = [982, 984] := by by_reduction
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (P.here u).ge) P.sound
    (fun C r h0 p hp S snd ⟨u, on'⟩ => ?_) fun C r h0 S snd => ?_
  · obtain ⟨on, snd0, words, first, second⟩ := way h0 S
    have fresh : ∀ {p}, 971 ≤ p → p ≤ 986 → Sweep table c 970 p C r → ∀ v fp kd, ¬(C 971).log v fp kd := fun h1 h2 S =>
      (S.bar (p := 970) le_rfl (by omega) (on u) rfl).2.2
    rw [show table.busy 970 986 = [970, 971, 974, 982, 984] from by by_reduction] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact can_bar H.flat snd.good rfl on
    · exact can_load H S snd0 (by omega) (by rw [size]; omega) (phase% reach S snd0 on 971) rfl (line := rfl) rfl rfl rfl rfl fun _ _ i hi => by
        obtain rfl : i = 0 := by simpa using hi
        exact ⟨a, (words (by omega)).1⟩
    · exact can_load H S snd0 (by omega) (by rw [size]; omega) (phase% reach S snd0 on 974) rfl (line := rfl) rfl rfl rfl rfl fun _ _ i hi => by
        obtain rfl : i = 0 := by simpa using hi
        rw [S.mem (p := 971) (by by_reduction) (by omega) (by omega) le_rfl]
        exact ⟨b, (words (by omega)).2⟩
    · exact can_out K O S snd (fresh (by omega) (by omega) S) (s := 971) (by omega) (by omega) (by by_reduction) (line := rfl)
        (fun v hv => (late h0 S (by omega) (by omega) le_rfl hv).2.2 (by omega))
        (fun v hv => .inl ⟨(out_at K O S snd0 (by omega) le_rfl (by rw [size]; omega) hv (by by_reduction)).1 (.inl rfl), rfl⟩)
        fun m hm => by rw [show globals 971 982 = [] from by by_reduction] at hm; cases hm
    · exact can_out K O S snd (fresh (by omega) (by omega) S) (s := 971) (by omega) (by omega) (by by_reduction) (line := rfl)
        (fun v hv => (late h0 S (by omega) (by omega) le_rfl hv).2.2 (by omega))
        (fun v hv => .inr ⟨(out_at K O S snd0 (by omega) le_rfl (by rw [size]; omega) hv (by by_reduction)).2 (.inl rfl), rfl⟩)
        fun m hm v hv => by
          rw [show globals 971 984 = [982] from by by_reduction, List.mem_singleton] at hm
          subst hm
          exact ⟨_, _, _, _, _, rfl, by omega, .inl ⟨(out_at K O S snd0 (by omega) (by omega) (by rw [size]; omega) hv (by by_reduction)).1 (.inl rfl), rfl⟩⟩
  obtain ⟨on, snd0, words, first, second⟩ := way h0 S
  -- a token drawn
  have drawn : ∀ x, said (voc ℓ) a b = some x → (∀ u, On C 986 u ∧ V (C 986) u 994 = x) → (∀ p u, 977 ≤ p → p < 986 → ¬On C p u) →
      Wins program c (End ℓ c Says) (n + 1) (C 986) := fun x hx here none_ => by
    obtain ⟨read, lt, cand⟩ := P.candidate x hx
    have legal : Legal ℓ c (C 986) := Legal.on S (h0 ▸ P.legal) (by omega) le_rfl fun m hm u on' => by
      rw [lines] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact absurd on' (none_ m u (by omega) (by omega))
    refine (next _ x hx { Held.on S (by omega) (h0 ▸ P.toHeld) legal (by by_reduction) with
      here := fun u => (here u).1
      read
      clear := ⟨_, clear_reads (far := 2048) (p := 986) (D := [971, 974]) (far' := 65536) S le_rfl rfl (by omega) (phase% reach S snd0 on 986) (by by_reduction)⟩
      token := fun u => (here u).2
      lt
      candidate := cand }).mono (by omega)
  by_cases e1 : a = voc ℓ
  · by_cases e2 : b = 2 ^ 32 - 1
    · -- none
      have on977 (u) : On C 977 u := fall% S (second (by omega) e1 u).1 976 ((second (by omega) e1 u).2.2.trans (ite_eq_left e2))
      have flag (u : Fin ℓ.nthreads) : V (C 978) u 997 = if u.val = 0 then 0 else 1 := by
        have := H.lt u
        rw [line% S (on977 u) 977 978 [(fix% S snd0 (on977 u) 22 978).trans (fixed% fixed c u 22)], r1 H]; split_ifs <;> omega
      have zero {u : Fin ℓ.nthreads} (z : u.val = 0) : On C 979 u := fall% S (on977 u) 978 ((flag u).trans (ite_eq_left z))
      have stays {u : Fin ℓ.nthreads} (z : u.val ≠ 0) : ((C 979).st u).pc = 1504 :=
        (S.branch (p := 978) (by omega) (by omega) (at% S (on977 u) 978) (g := some (997, true)) (t := 1504) rfl).1 (by simp [flag, z])
      have nobody : said (voc ℓ) a b = none := by simp [said, e1, e2]
      have ended : End ℓ c Says (C 986) := end_of H O S (by omega) (h0 ▸ P.legal) (s := none) lines (lT := rfl) (lV := rfl) (by omega) (by omega)
        (fun u => ⟨fun hu => (late h0 S (by omega) (by omega) (by omega) hu).2.2 (by omega), fun z => at% S (zero z) 982⟩)
        (fun u => ⟨fun hu => (late h0 S (by omega) (by omega) (by omega) hu).2.2 (by omega), fun z => at% S (zero z) 984⟩)
        (fun u hu => (out_at K O S snd0 (by omega) (by omega) (by rw [size]; omega) hu (by by_reduction)).1 (.inl rfl))
        (fun u hu => (out_at K O S snd0 (by omega) (by omega) (by rw [size]; omega) hu (by by_reduction)).2 (.inl rfl))
        (fun _ _ => rfl) (fun _ _ => rfl) (nothing nobody)
      refine (leave H (fun u => ?_) snd ended).mono (by omega)
      by_cases z : u.val = 0
      · exact (S.branch (p := 985) (by omega) (by omega) (at% S (zero z) 985) (g := none) (t := 1504) rfl).1 trivial
      · rw [S.wait (p := 979) (by omega) (by omega) le_rfl (by rw [stays z]; omega)]; exact stays z
    · refine drawn b (by simp [said, e1, show ¬b = 4294967295 from e2]) (fun u => ?_) fun p u h1 h2 on' => e2 (late h0 S h1 h2 (by omega) on').2.1
      obtain ⟨on974, h, h'⟩ := second (by omega) e1 u
      have go : V (C 976) u 996 ≠ 0 := by rw [h', ite_eq_right e2]; decide
      exact ⟨jump% S on974 976 go, (S.leapt (p := 976) (t := 986) (by omega) (at% S on974 976) rfl (by simpa using go) le_rfl (by omega) _).trans h⟩
  · refine drawn a (by simp [said, e1]) (fun u => ?_) fun p u h1 h2 on' => e1 (late h0 S h1 h2 (by omega) on').1
    obtain ⟨h, h'⟩ := first (by omega) u
    have go : V (C 973) u 995 ≠ 0 := by rw [h', ite_eq_right e1]; decide
    exact ⟨jump% S (on u) 973 go, (S.leapt (p := 973) (t := 986) (by omega) (at% S (on u) 973) rfl (by simpa using go) le_rfl (by omega) _).trans h⟩

end Lachesis.Samp
