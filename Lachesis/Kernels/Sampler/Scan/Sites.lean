import Kernels.Sampler.Scan.Last

/-! # The scan's accesses, collectives and barriers are sound -/

namespace Lachesis.Sampler
open text (program decoded)
open Front Lockstep Lockstep.Read
open Sampling (Less Weigh)

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {u : Fin ℓ.nthreads} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}
  {b e : Nat}

set_option maxRecDepth 4000

/-- A word at a constant address, as a load of it asks. -/
theorem one_word {D : Cfg ℓ.nthreads} {f : Nat → Nat} {n m : Nat} (hm : n = 1024 + m) (h : ∃ v, Holds D.mem (cells c table 4 m) v) :
    ∀ i < 1, ∃ v, Holds D.mem (cells c table 4 (valueOf f (.shared n) - 1024 + i * 4)) v := by
  intro i hi
  obtain rfl : i = 0 := by omega
  rwa [value_shared, hm, Nat.add_sub_cancel_left, Nat.zero_mul]

theorem moved {D : Cfg ℓ.nthreads} {k n m : Nat} (h : ∃ v, Holds D.mem (cells c table k m) v) (e : n = m) :
    ∃ v, Holds D.mem (cells c table k n) v := e ▸ h

/-- The word the threads take minima into is of the array. -/
theorem in2048 (H : Shape ℓ) : InArray table ℓ 3072 4 := by
  have dyn := H.dyn
  refine ⟨?_, ?_, ?_⟩ <;> show _ <;> simp [table] <;> omega

/-! The terms that show a line sound where everyone stands at the line `a` before it. -/

macro "shfl% " H:term:max S:term:max snd:term:max on:term:max c:term:max p:term:max m:term:max : term => `(
  can_shfl (Shape.flat $H) (Sweep.sound $S $snd (p := $p) (by omega) (by omega)).good rfl (fun _ v _ _ => at% $S ($on v) $p) fun u h => by
    rw [(Sweep.sound $S $snd (p := $p) (by omega) (by omega)).arg h (by rw [size]; omega) (by by_reduction)]
    exact (congrArg (· % 2 ^ 32) (fixed% fixed $c u $m)).trans rfl)
macro "shfli% " H:term:max S:term:max snd:term:max on:term:max p:term:max : term => `(
  can_shfl (Shape.flat $H) (Sweep.sound $S $snd (p := $p) (by omega) (by omega)).good rfl (fun _ v _ _ => at% $S ($on v) $p) fun _ _ => rfl)
macro "bar% " H:term:max S:term:max snd:term:max on:term:max p:term:max : term => `(
  can_bar (Shape.flat $H) (Sweep.sound $S $snd (p := $p) (by omega) (by omega)).good rfl fun v => at% $S ($on v) $p)
macro "load% " H:term:max S:term:max snd:term:max on:term:max p:term:max full:term:max : term => `(
  can_load $H $S $snd (by omega) (by rw [size]; omega) (phase% reach $S $snd $on $p) (by first | (simp; done) | (simp; omega)) (line := rfl) rfl rfl
    rfl rfl $full)
macro "gather% " H:term:max S:term:max snd:term:max on:term:max words:term:max a:term:max p:term:max : term => `(
  load% $H $S $snd $on $p (fun _ _ => (show Words _ (C $p) 4 32 _ by
    rw [Words, Sweep.mem $S (p := $a) (by by_reduction) (by omega) (by omega) (by omega)]; exact $words).full rfl))
macro "store_ " H:term:max S:term:max snd:term:max on:term:max p:term:max beside:term:max : term => `(
  can_store $H $S $snd (by omega) (by rw [size]; omega) (phase% reach $S $snd $on $p) (by first | (simp; done) | (simp; omega)) (line := rfl) rfl rfl
    rfl $beside)

/-- Two threads' accesses are apart, at an address that the register `r` says for each. -/
macro "apart_ " H:term:max u:term:max v:term:max ne:term:max r:term:max : tactic => `(tactic| (
  have := Shape.lt $H $u; have := Shape.lt $H $v
  have : Fin.val $u ≠ Fin.val $v := fun h => $ne (Fin.ext h)
  simp only [value_disp, Int.reduceLE, $r:term, Apart]
  simp; omega))

both

section
variable (H : Shape ℓ) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ l!332) (on : ∀ u, On C l!332 u) {K : Task} (I : Start K (C l!332))

section
include H snd lo on

theorem can382 (S : Sweep table c b l!382 C r) (ph : Lockstep.Phase reach c C r l!382 65536 [] [l!382]) :
    Can program c l!382 (C l!382) := by
  refine can_store H S snd (by omega) (by rw [size]; omega) ph rfl (line := rfl) rfl rfl rfl fun u v ne hu hv => .inl ?_
  have hu := (on382 H S snd lo on le_rfl u).mp hu
  have hv := (on382 H S snd lo on le_rfl v).mp hv
  apart_ H u v ne (r150 H)
theorem can427 (S : Sweep table c b l!427 C r) : Can program c l!427 (C l!427) :=
  store_ H S snd on l!427 (fun u v ne hu hv => absurd (Fin.ext (((on427 H S snd lo on le_rfl u).mp hu).trans
    ((on427 H S snd lo on le_rfl v).mp hv).symm)) ne)
theorem can429 (S : Sweep table c b l!429 C r) : Can program c l!429 (C l!429) := by
  have n := H.threads
  have put := store% S ((on427 H S snd lo on (by omega) ⟨0, by omega⟩).mpr rfl) l!427 l!429
  exact load% H S snd on l!429 (fun _ _ => one_word (m := 2060) rfl ⟨_, put⟩)
end

section
include H snd lo on I

/-- Past the branch at which the weight so far has not passed the target, everyone is in the search. -/
theorem all433 (S : Sweep table c b e C r) {p : Nat} (h1 : l!432 < p) (h2 : p < l!579) (hi : p ≤ e) {u : Fin ℓ.nthreads} (at_ : On C p u) :
    ∀ v, On C l!433 v := by
  obtain ⟨-, flag⟩ := total H S snd lo on I (by omega)
  refine S.past (p := l!432) (by omega) (fun v => at% S (on v) l!432) (g := some (r!414, true)) (by by_reduction) (fun v w => ?_) h1 h2 hi at_
  rw [act_pos, act_pos, flag, flag]; exact id

theorem can484 (S : Sweep table c b l!484 C r) {u : Fin ℓ.nthreads} (at_ : On C l!484 u) : Can program c l!484 (C l!484) := by
  have n := H.threads
  have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
  refine store_ H S snd on l!484 fun u v ne _ _ => ?_
  have hu := H.lt u; have hv := H.lt v
  simp only [value_disp le_rfl, r150 H, Apart]
  by_cases w : u.val / 32 = v.val / 32
  · -- one warp stores its total
    refine .inr ⟨by rw [w], fun x hx => ?_⟩
    obtain rfl := List.mem_singleton.mp hx
    have h1 := (line% S (on' u) l!463 l!484).1
    have h2 := (line% S (on' v) l!463 l!484).1
    have same : mate u (4294967295 % 32) = mate v (4294967295 % 32) := Fin.ext (by
      rw [mate_val (by omega) u (by decide), mate_val (by omega) v (by decide), w])
    rw [shfl_idx] at h1 h2
    rw [arg_reg, arg_reg, h1, h2, same]
  · exact .inl (by simp; omega)

/-- In the body of the branch at 486 are the threads of warp 0. -/
theorem warp0 (S : Sweep table c b e C r) {p : Nat} (h1 : l!486 < p) (h2 : p < l!534) (hi : p ≤ e) (on' : ∀ u, On C l!433 u)
    (within : table.inner l!487 p = true) (u : Fin ℓ.nthreads) : On C p u ↔ u.val < 32 := by
  rw [S.skip (p := l!486) (by omega) (at% S (on' u) l!486) (g := some (r!424, true)) (t := l!534) (by by_reduction) h1 h2 hi within,
    act_pos, not_not, fix% S snd (on' u) r!424 l!486, fixed% fixed c u r!424, r1 H, keep32 (by have := H.lt u; omega)]
  by_cases z : 31 < u.val
  · rw [ite_eq_left z]; omega
  · rw [ite_eq_right z]; omega

theorem can497 (S : Sweep table c b l!497 C r) {u : Fin ℓ.nthreads} (at_ : On C l!497 u) : Can program c l!497 (C l!497) := by
  have n := H.threads
  have dyn := H.dyn
  have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
  have who := warp0 H snd lo on I S (p := l!497) (by omega) (by omega) le_rfl on' (by by_reduction)
  refine site_ld S snd (by omega) (by rw [size]; omega) (phase% reach S snd on' l!497) rfl (line := rfl) rfl (fun u => u.val < 32)
    (fun u h => (who u).mp h) (fun u hu => ?_) (fun u hu i hi => ?_) ?_ ?_
  · simp only [value_disp le_rfl, r153 H]
    refine ⟨?_, ?_, ?_⟩ <;> show _ <;> simp [table] <;> omega
  · let v : Fin ℓ.nthreads := ⟨32 * u.val, by omega⟩
    have put := totals H S snd lo on I (by omega) on' v
    rw [← (S.mem (p := l!486) (q := l!497) (by by_reduction) (by omega) (by omega) (by omega) : (C l!497).mem = _)] at put
    obtain rfl : i = 0 := by simpa using hi
    refine moved ⟨_, put⟩ ?_
    rw [value_disp le_rfl, r153 H]
    show (1024 + 4 * u.val + Int.toNat 0) % 2 ^ 32 - 1024 + 0 * 4 = 4 * (32 * u.val / 32)
    simp; omega
  · reaches; simp
  · reaches
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_implies]
    intro u v hu ne
    apart_ H v u ne (r153 H)
theorem can533 (S : Sweep table c b l!533 C r) {u : Fin ℓ.nthreads} (at_ : On C l!533 u) : Can program c l!533 (C l!533) := by
  have dyn := H.dyn
  have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
  have who := warp0 H snd lo on I S (p := l!533) (by omega) (by omega) le_rfl on' (by by_reduction)
  refine site_st S snd (by omega) (by rw [size]; omega) (phase% reach S snd on' l!533) (by simp; omega) (line := rfl) rfl (fun u => u.val < 32)
    (fun u h => (who u).mp h) (fun u hu => ?_) ?_ (fun u v ne hu hv => .inl ?_)
  · simp only [value_disp le_rfl, r153 H]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> show _ <;> simp [table] <;> omega
  · reaches
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and]
    intro u v hu
    by_cases e : v = u
    · exact .inl e
    apart_ H v u e (r153 H)
  · apart_ H u v ne (r153 H)
theorem can536 (S : Sweep table c b l!536 C r) {u : Fin ℓ.nthreads} (at_ : On C l!536 u) : Can program c l!536 (C l!536) := by
  have n := H.threads
  have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
  refine load% H S snd on' l!536 fun u _ i hi => ?_
  obtain rfl : i = 0 := by simpa using hi
  have hu := H.lt u
  let v : Fin ℓ.nthreads := ⟨u.val / 32, by omega⟩
  have here := (warp0 H snd lo on I S (p := l!533) (by omega) (by omega) (by omega) on' (by by_reduction) v).mpr (show u.val / 32 < 32 by omega)
  have put := store% S here l!533 l!534
  rw [fix% S snd here 153 l!534,
    r153 H] at put
  refine moved ⟨_, put⟩ ?_
  rw [value_disp le_rfl, r150 H]
  show (1024 + 4 * (u.val / 32) + Int.toNat 0) % 2 ^ 32 - 1024 + 0 * 4 = (1024 + 4 * (u.val / 32)) % 4294967296 - 1024
  simp
theorem can556 (S : Sweep table c b l!556 C r) {u : Fin ℓ.nthreads} (at_ : On C l!556 u) : Can program c l!556 (C l!556) := by
  have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
  refine store_ H S snd on' l!556 fun u v ne _ _ => .inl ?_
  apart_ H u v ne (r154 H)
theorem can562 (S : Sweep table c b l!562 C r) {u : Fin ℓ.nthreads} (at_ : On C l!562 u) : Can program c l!562 (C l!562) := by
  have n := H.threads
  have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
  refine load% H S snd on' l!562 fun u here i hi => ?_
  obtain rfl : i = 0 := by simpa using hi
  have hu := H.lt u
  have z : u.val ≠ 0 := fun z => by
    have who := (skip% S (on' u) l!561 l!562).mp here
    rw [fix% S snd (on' u) r!533 l!561, fixed% fixed c u r!533, r1 H, keep32 (by omega), ite_eq_left z] at who
    cases who
  let v : Fin ℓ.nthreads := ⟨u.val - 1, by omega⟩
  have put := store% S (on' v) l!556 l!557
  rw [fix% S snd (on' v) 154 l!557,
    r154 H, ← (S.mem (p := l!558) (q := l!562) (by by_reduction) (by omega) (by omega) (by omega) : (C l!562).mem = _)] at put
  refine moved ⟨_, put⟩ ?_
  rw [value_disp (show (0 : Int) ≤ 1023 by decide), r154 H]
  show (1024 + u.val + Int.toNat 1023) % 2 ^ 32 - 1024 + 0 * 1 = (1024 + (u.val - 1) + 1024) % 4294967296 - 1024
  simp; omega

/-- **After the search**: nobody has accessed the array since its barrier, or nobody searched and all read the total. -/
theorem phase579 (S : Sweep table c b e C r) (hi : l!579 ≤ e) :
    Lockstep.Phase reach c C r l!579 65536 [l!429] [l!595, l!484] := by
  by_cases any : ∃ u, On C l!433 u
  · obtain ⟨u, at_⟩ := any
    have on' := all433 H snd lo on I S (by omega) (by omega) (by omega) at_
    exact (phase% reach S snd on' l!579).mono (by simp) (by simp)
  · have same := S.vacant (p := l!433) (q := l!579) (by omega) (by omega) hi fun m h1 h2 u at_ =>
      any ⟨u, all433 H snd lo on I S (by omega) h2 (by omega) at_ u⟩
    have ph := phase% reach S snd on l!433
    exact ⟨fun v fp k => same ▸ ph.log v fp k, fun v => same ▸ ph.near v⟩

/-- The next line's phase, with the search's word read. -/
theorem phase595 (S : Sweep table c b e C r) (hi : l!595 ≤ e) :
    Lockstep.Phase reach c C r l!595 65536 [l!429, l!583] [l!595, l!484] := by
  have ph := (phase579 H snd lo on I S (by omega)).on S snd (p := l!595) (by by_reduction) (by omega) (by omega) hi
  rwa [show [l!429] ++ table.array_ l!579 l!595 = [l!429, l!583] by by_reduction] at ph

section
variable (calm : Calm (C l!332) c table 4 2048) (word : Holds (C l!332).mem (cells c table 4 2048) K.n)
include calm word

theorem word579 (S : Sweep table c b e C r) (hi : l!579 ≤ e) : ∃ a, Holds (C l!579).mem (cells c table 4 2048) a := by
  by_cases any : ∃ u, On C l!433 u
  · obtain ⟨u, at_⟩ := any
    obtain ⟨a, ha, -⟩ := least H S snd lo on I hi (all433 H snd lo on I S (by omega) (by omega) (by omega) at_) calm word
    exact ⟨a, ha⟩
  · rw [S.vacant (p := l!433) (q := l!579) (by omega) (by omega) hi fun m h1 h2 u at_ =>
      any ⟨u, all433 H snd lo on I S (by omega) h2 (by omega) at_ u⟩]
    exact ⟨_, keep H S snd (p := l!332) (q := l!433) lo (by omega) (by omega) (by rw [size]; omega) calm (by by_reduction) (by omega) word⟩

theorem can583 (S : Sweep table c b l!583 C r) : Can program c l!583 (C l!583) := by
  obtain ⟨a, w⟩ := word579 H snd lo on I calm word S (by omega)
  rw [← (S.mem (p := l!579) (q := l!583) (by by_reduction) (by omega) (by omega) (by omega) : (C l!583).mem = _)] at w
  have ph := (phase579 H snd lo on I S (by omega)).on S snd (p := l!583) (by by_reduction) (by omega) (by omega) le_rfl
  rw [show [l!429] ++ table.array_ l!579 l!583 = [l!429] by by_reduction] at ph
  exact can_load H S snd (by omega) (by rw [size]; omega) ph (by simpa using by omega) (line := rfl) rfl rfl rfl rfl
    fun _ _ => one_word (m := 2048) rfl ⟨_, w⟩

/-- Where no token passed and another chunk follows none, or one did, nobody gathers the last candidates; else everyone. -/
theorem all591 (S : Sweep table c b e C r) {i : Nat} (idx : ∀ u, V (C l!332) u 288 = i) {p : Nat} (h1 : l!590 < p) (h2 : p < l!641)
    (hi : p ≤ e) {u : Fin ℓ.nthreads} (at_ : On C p u) : ∀ v, On C l!591 v := by
  obtain ⟨tot, -⟩ := total H S snd lo on I (by omega)
  generalize chunkSum (row K.P K.n) K.x (K.i + 1) = z at tot
  obtain ⟨a, w⟩ := word579 H snd lo on I calm word S (by omega)
  rw [← (S.mem (p := l!579) (q := l!583) (by by_reduction) (by omega) (by omega) (by omega) : (C l!583).mem = _)] at w
  have S1 := fun v => (line% S (on v) l!583 l!585).unique w
  have n586 := S.past (p := l!585) (by omega) (fun v => at% S (on v) l!585) (g := some (r!572, true)) (by by_reduction) (fun v w => by
    have e : ∀ v, V (C l!585) v r!572 = if a % 2 ^ 32 = K.n % 2 ^ 32 then 0 else 1 := fun v => by
      have h := line% S (on v) l!584 l!585
      rw [S1, (I.keep S lo on (q := l!585) (by omega) (by omega) (by omega)).vocab v] at h
      simpa using h
    rw [act_pos, act_pos, e, e]; exact id) (by omega) h2 hi at_
  refine S.past (p := l!590) (by omega) (fun v => at% S (n586 v) l!590) (g := some (r!576, true)) (by by_reduction) (fun v w => ?_) h1 h2 hi at_
  have e : ∀ v, V (C l!590) v r!576 = V (C l!590) w r!576 := fun v => by
    have hz : ∀ u, V (C l!590) u r!413 = z := fun u => (S.kept (by by_reduction) (by omega) (by omega) (by omega) u).trans (tot u)
    have h288 : ∀ u, V (C l!590) u 288 = i := fun u => (S.kept (by by_reduction) lo (by omega) (by omega) u).trans (idx u)
    have h144 : ∀ u, V (C l!590) u 144 = V (C l!590) w 144 := fun u => by
      rw [fix% S snd (n586 u) 144 l!590,
        fix% S snd (n586 w) 144 l!590,
        fixed% fixed c u 144, fixed% fixed c w 144, r11 H, r11 H]
    have I := I.keep S lo on (q := l!590) (by omega) (by omega) (by omega)
    have go : ∀ v, V (C l!590) v r!576 = _ := fun v => by
      rw [line% S (n586 v) l!589 l!590, line% S (n586 v) l!588 l!590, line% S (n586 v) l!587 l!590, line% S (n586 v) l!586 l!590, hz, h288,
        h144, I.target]
    rw [go v, go w]
  rw [act_pos, act_pos, e]; exact id

theorem can593 (S : Sweep table c b l!593 C r) {i : Nat} (idx : ∀ u, V (C l!332) u 288 = i) {u : Fin ℓ.nthreads} (at_ : On C l!593 u) :
    Can program c l!593 (C l!593) := by
  have on' := all591 H snd lo on I calm word S idx (by omega) (by omega) le_rfl at_
  exact can_redux H.flat (S.sound snd (p := l!593) (by omega) (by omega)).good rfl (fun _ v _ _ => at% S (on' v) l!593)
    fun u h => by rw [arg_reg, line% S (on' u) l!592 l!593]; norm_num
theorem can595 (S : Sweep table c b l!595 C r) {i : Nat} (idx : ∀ u, V (C l!332) u 288 = i) {u : Fin ℓ.nthreads} (at_ : On C l!595 u) :
    Can program c l!595 (C l!595) := by
  have on' := all591 H snd lo on I calm word S idx (by omega) (by omega) le_rfl at_
  have who : ∀ u, On C l!595 u ↔ u.val % 32 = 0 := fun u => by who H S snd on' c u l!594 l!595 r!577
  refine can_store H S snd (by omega) (by rw [size]; omega) (phase595 H snd lo on I S (by omega)) (by simp; omega) (line := rfl) rfl rfl rfl
    fun u v ne hu hv => .inl ?_
  have hu := (who u).mp hu
  have hv := (who v).mp hv
  apart_ H u v ne (r150 H)
theorem can640 (S : Sweep table c b l!640 C r) {i : Nat} (idx : ∀ u, V (C l!332) u 288 = i) {u : Fin ℓ.nthreads} (at_ : On C l!640 u) :
    Can program c l!640 (C l!640) := by
  have on' := all591 H snd lo on I calm word S idx (by omega) (by omega) le_rfl at_
  have who : ∀ u, On C l!640 u → u.val = 0 := fun u at_ => by
    revert at_
    rw [skip% S (at% S (on' u) l!639) l!639 l!640, fix% S snd (on' u) r!580 l!639, fixed% fixed c u r!580, r1 H]
    have := H.lt u
    split <;> omega
  exact store_ H S snd on' l!640 (fun u v ne hu hv => absurd (Fin.ext ((who u hu).trans (who v hv).symm)) ne)
end

include H snd lo on I in
/-- **Every access, collective and barrier of a half is sound**, from the words, the index and the phase it starts with. -/
theorem half_can {p : Nat} (hp : p ∈ table.busy l!332 l!643) (S : Sweep table c b p C r)
    (clear : Lockstep.Phase reach c C r l!332 65536 [] [l!382]) (calm : Calm (C l!332) c table 4 2048)
    (word : Holds (C l!332).mem (cells c table 4 2048) K.n) {i : Nat} (idx : ∀ u, V (C l!332) u 288 = i) {u : Fin ℓ.nthreads}
    (at_ : On C p u) : Can program c p (C p) := by
  -- the lines, by kind
  have hp : p ∈ [l!362, l!366, l!370, l!374, l!378, l!384, l!428, l!642, l!386, l!388, l!391, l!396, l!401, l!406, l!411, l!416, l!421, l!382, l!427, l!429,
      l!583, l!448, l!451, l!454, l!457, l!460, l!463, l!465, l!469, l!473, l!477, l!481, l!485, l!535, l!557, l!565, l!578, l!498, l!501, l!504, l!507,
      l!510, l!514, l!518, l!522, l!526, l!530, l!484, l!497, l!533, l!536, l!556, l!562, l!568, l!571, l!574, l!577, l!593, l!595, l!597, l!599, l!601,
      l!604, l!609, l!614, l!619, l!624, l!629, l!634, l!640] := among (by by_reduction) hp
  have ph : l!382 = p → Lockstep.Phase reach c C r l!382 65536 [] [l!382] := fun e => by
    have := clear.on S snd (p := l!382) (by by_reduction) lo (by omega) e.le
    rwa [show [] ++ table.array_ l!332 l!382 = [] by by_reduction] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  lines_ hp [l!362, l!366, l!370, l!374, l!378] => exact shfl% H S snd on c here_ r!330
  lines_ hp [l!384, l!428, l!642] => exact bar% H S snd on here_
  lines_ hp [l!386, l!388, l!391, l!396, l!401, l!406, l!411, l!416, l!421] =>
    exact gather% H S snd on (words385 H S snd lo on (by omega)) l!385 here_
  lines_ hp [l!382] => exact can382 H snd lo on S (ph rfl)
  lines_ hp [l!427] => exact can427 H snd lo on S
  lines_ hp [l!429] => exact can429 H snd lo on S
  lines_ hp [l!583] => exact can583 H snd lo on I calm word S
  lines_ hp [l!448, l!451, l!454, l!457, l!460, l!463, l!465, l!469, l!473, l!477, l!481] => (
    have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
    exact shfli% H S snd on' here_)
  lines_ hp [l!485, l!535, l!557, l!565, l!578] => (
    have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
    exact bar% H S snd on' here_)
  lines_ hp [l!498, l!501, l!504, l!507, l!510, l!514, l!518, l!522, l!526, l!530] => (
    have who := warp0 H snd lo on I S (p := here_) (by omega) (by omega) le_rfl (all433 H snd lo on I S (by omega) (by omega) le_rfl at_) (by by_reduction)
    exact can_shfl H.flat (S.sound snd (p := here_) (by omega) le_rfl).good rfl
      (fun u v w h => (who v).mpr (by have := (who u).mp h; omega)) fun _ _ => rfl)
  lines_ hp [l!484] => exact can484 H snd lo on I S at_
  lines_ hp [l!497] => exact can497 H snd lo on I S at_
  lines_ hp [l!533] => exact can533 H snd lo on I S at_
  lines_ hp [l!536] => exact can536 H snd lo on I S at_
  lines_ hp [l!556] => exact can556 H snd lo on I S at_
  lines_ hp [l!562] => exact can562 H snd lo on I S at_
  lines_ hp [l!568, l!571, l!574, l!577] => (
    have on' := all433 H snd lo on I S (by omega) (by omega) le_rfl at_
    have w := waits H S snd lo on (.inl rfl) (by omega) on' calm word
    rw [← (S.mem (p := l!566) (q := here_) (by by_reduction) (by omega) (by omega) (by omega) : (C here_).mem = _)] at w
    exact site_atom S snd (by omega) (phase% reach S snd on' here_) (by first | rfl | (simp; omega)) (line := rfl) rfl (in2048 H) (by decide)
      (fun m hm g i hl => by fin_cases hm <;> (cases hl; exact .inl ⟨_, _, _, _, rfl⟩)) ⟨_, w⟩)
  lines_ hp [l!593] => exact can593 H snd lo on I calm word S idx at_
  lines_ hp [l!595] => exact can595 H snd lo on I calm word S idx at_
  lines_ hp [l!597] => (
    have on' := all591 H snd lo on I calm word S idx (by omega) (by omega) le_rfl at_
    exact bar% H S snd on' here_)
  lines_ hp [l!599, l!601, l!604, l!609, l!614, l!619, l!624, l!629, l!634] => (
    have on' := all591 H snd lo on I calm word S idx (by omega) (by omega) le_rfl at_
    have w := words598 H S snd lo on (by omega) on'
    exact gather% H S snd on' w l!598 here_)
  subst hp
  exact can640 H snd lo on I calm word S idx at_

end
end
both_end

end Lachesis.Sampler
