import Proofs.Kit.Flow.Port
import Proofs.Kit.Matrix.Cells
import Proofs.FA4.Addresses

/-! # Allocator stages of the performing and other lanes -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

def slot (c : Nat) : List Loc := (List.range 4).map fun j => shared c (280+j)

def grantStages (env : Env Reg Loc) (s : State) (c b : Nat) (v u w w' : Val) : List (List (Ev Loc)) :=
  let l := env.meet s.meets
  (if env.leads then
    [[.acc ⟨[.alloc c],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩],
     [.acc ⟨rectangle c 0 128 512,.rmw .weak (.alloc b 16) none u⟩],
     [.acc ⟨slot c,.write .weak (32*b)⟩],
     [.acc ⟨[l],.rmw .weak .rendezvousArrive none w⟩]]
   else []) ++
  [[.acc ⟨[l],.read .weak (.wait (.reached (env.peers+1))) w'⟩]]

def Grant (env : Env Reg Loc) (s : State) (c : Nat) (r : StepOut Loc) : Prop :=
  ∃ mt v b u w w', (env.leads → Val.fits v b 16) ∧
    r = ⟨syncEvs env s (Nat.pair 512 (1024+280)) false mt ++ grantStages env s c b v u w w', []⟩

def GiveUp (env : Env Reg Loc) (s : State) (c : Nat) (r : StepOut Loc) : Prop :=
  ∃ mt v, r = ⟨syncEvs env s 0 false mt ++
    (if env.leads then [[.acc ⟨[.alloc c],.rmw .weak .relinquish none v⟩]] else []), []⟩

def Free (env : Env Reg Loc) (s : State) (c x : Nat) (r : StepOut Loc) : Prop :=
  ∃ mt v u, r = ⟨syncEvs env s (Nat.pair 512 x) false mt ++
    (if env.leads then [[.acc ⟨[.alloc c],.rmw .weak (.dealloc x 16) none v⟩,
      .acc ⟨rectangle c 0 128 512,.rmw .weak (.dealloc x 16) none u⟩]] else []), []⟩

variable {ℓ : KLaunch} {d : KDecoded} {s : State} {c t : Nat}

private theorem full_span {a : Nat} {cs : List Loc}
    (h : (ℓ.env d c t).span a 128 512 = some cs) : cs = rectangle c 0 128 512 := by
  have bounds (r j : Nat) (hr : r < 128) (hj : j < 512) :
      tmemAt a r j / 2^16 < 128 ∧ tmemAt a r j % 2^16 < 512 := by
    let xs := (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r)
    have hmem : tmemAt a r j ∈ xs :=
      List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have hmap : xs.mapM ((ℓ.env d c t).locate (.sp .tmem) 1) = some cs := h
    obtain ⟨hlen, hget⟩ := mapM_getElem? hmap
    have hidx : i < cs.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
    have hloc := hget i
    rw [hi, Option.bind_some, List.getElem?_eq_getElem hidx] at hloc
    change (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .tmem) 1 (tmemAt a r j) = some _ at hloc
    simp only [Vars.locateIn] at hloc
    split at hloc
    · assumption
    · cases hloc
  have hlo := bounds 0 0 (by decide) (by decide)
  have hhi := bounds 127 511 (by decide) (by decide)
  rw [show tmemAt a 0 0 = a % 2^32 by simp [tmemAt]] at hlo
  have hnowrap : a % 2^32 + (2^16 * 127 + 511) < 2^32 := by
    have := hlo.1
    omega
  have hlast : tmemAt a 127 511 = a % 2^32 + (2^16 * 127 + 511) := by
    unfold tmemAt
    rw [Nat.add_assoc, Nat.add_mod a, Nat.mod_eq_of_lt (by decide : 2^16 * 127 + 511 < 2^32),
      Nat.mod_eq_of_lt hnowrap]
  rw [hlast] at hhi
  have hbase : a % 2^32 = 0 := by
    obtain ⟨hloRow, hloCol⟩ := hlo
    obtain ⟨hhiRow, hhiCol⟩ := hhi
    omega
  have haddr (r : Nat) : tmemAt a r = tmemAt 0 r := by
    funext j
    simp only [tmemAt, Nat.zero_add, Nat.add_assoc]
    rw [Nat.add_mod a, hbase, Nat.zero_add, Nat.mod_mod]
  have hspan : (ℓ.env d c t).span a 128 512 = (ℓ.env d c t).span 0 128 512 := by
    unfold Env.span
    simp only [haddr]
  rw [hspan, locate_span ℓ d c t (a := 0) (m := 128) (n := 512) (by decide) (by decide)] at h
  exact (Option.some.inj h).symm

/-- All allocator instructions can step at their specified arguments. Inverting a successful deallocation also works before the value of the loaded address has been established. -/
theorem allocator_steps (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (c t : Nat) (s : State) :
    let e := ℓ.env d c t
    (∀ a n, s.val e a = some (1024+280) → s.val e n = some 512 →
      Can e s (.alloc a n) ∧
      ∀ r s', Took e s (.alloc a n) r s' → s'.fault = false →
        s'.pc = s.pc+1 ∧ s'.regs = s.regs ∧ Grant e s c r) ∧
    (Can e s .relinquish ∧
      ∀ r s', Took e s .relinquish r s' → s'.fault = false →
        s'.pc = s.pc+1 ∧ s'.regs = s.regs ∧ GiveUp e s c r) ∧
    (∀ a n x, s.val e a = some x → s.val e n = some 512 →
      (x = 0 → Can e s (.dealloc a n)) ∧
      ∀ r s', Took e s (.dealloc a n) r s' → s'.fault = false →
        s'.pc = s.pc+1 ∧ s'.regs = s.regs ∧ Free e s c x r) := by
  intro e
  have halloc : e.alloc = some (.alloc c) := rfl
  have hpair : e.pair = none := by simp [e, KLaunch.env, Front.threadEnv, (single_of hd).2]
  have hsides : e.sides = some [.own] := by simp [Env.sides, hpair]
  have hslot : e.bytes (.sp .shared) 4 4 (1024+280) = some (slot c) :=
    shared_bytes hd hc (.inl rfl) c t (by decide) (by decide) (by decide) (by decide)
  have hunits : nUnits 512 = some 16 := by decide
  have hspan : e.span 0 128 512 = some (rectangle c 0 128 512) :=
    locate_span ℓ d c t (by decide) (by decide)
  let v₀ := Val.tmem TmemState.init
  have hfit : v₀.fits 0 16 = true := by decide
  let mt₀ : Meet := ⟨fun _ => none, .arrived 0, .arrived e.peers⟩
  have hmeet (x : Nat) : (MeetOk s mt₀.1 && ArgOk x mt₀.1) = true := by
    simp [mt₀, MeetOk, ArgOk, Offers.all]
  have canMeet {i : Instr Reg} {x : Nat} {rest : Unit → Option (List (List (Ev Loc)))}
      {after : List (List (Ev Loc))} (hm : i.mask = some (.imm full)) (hr : (rest ()).isSome) :
      ∃ r s', tcStep e s i x mt₀ rest after = some (r, s') := by
    obtain ⟨stages, hstages⟩ := Option.isSome_iff_exists.mp hr
    have h : (if e.leads then rest () else some []) = some (if e.leads then stages else []) := by
      rw [hstages]
      split <;> rfl
    exact ⟨_, _, tcStep_some h hm rfl (hmeet x)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a n ha hn
    constructor
    · refine ⟨(mt₀, v₀, 0, .unheld, .arrived e.peers, .arrived (e.peers+1), .leftover, false), ?_⟩
      simp [Instr.step, hn, hunits, halloc, ha, hslot, hsides, hpair, Side.own]
      exact canMeet rfl (by simp [guard, hfit, hspan, unitCols])
    · rintro r s' ⟨⟨mt, v, b, u, w, w', pv, blk⟩, h⟩ hf
      simp [Instr.step, hn, hunits, halloc, ha, hslot, hsides, hpair, Side.own] at h
      obtain ⟨rs, hrs, h⟩ := tcStep_cases h
      rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · refine ⟨rfl, rfl, mt, v, b, u, w, w', ?_⟩
        by_cases hl : e.leads = true
        · simp only [hl, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hrs
          obtain ⟨⟨⟩, hg, cs, hcs, rfl⟩ := hrs
          obtain ⟨cells, hcells, rfl⟩ := hcs
          exact ⟨fun _ => (Option.guard_eq_some' _).mp hg,
            by simp [grantStages, hl, full_span (ℓ := ℓ) (d := d) (c := c) (t := t) hcells]⟩
        · simp [hl] at hrs
          subst rs
          simp [grantStages, hl]
      · cases hf
  · constructor
    · refine ⟨(mt₀, v₀, v₀, false), ?_⟩
      simp only [Instr.step, halloc, Env.peerWait_unpaired hpair, Option.bind_eq_bind, Option.bind_some]
      exact canMeet rfl rfl
    · rintro r s' ⟨⟨mt, v, w, blk⟩, h⟩ hf
      simp only [Instr.step, halloc, Env.peerWait_unpaired hpair, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨rs, hrs, h⟩ := tcStep_cases h
      rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · refine ⟨rfl, rfl, mt, v, ?_⟩
        split at hrs <;> simp_all
      · cases hf
  · intro a n x ha hn
    constructor
    · rintro rfl
      refine ⟨(mt₀, v₀, .num 0, v₀, false), ?_⟩
      simp only [Instr.step, ha, hn, hunits, halloc, Env.peerWait_unpaired hpair, Option.bind_eq_bind, Option.bind_some]
      exact canMeet rfl (by simp [hspan, unitCols])
    · rintro r s' ⟨⟨mt, v, u, _, _⟩, h⟩ hf
      simp only [Instr.step, ha, hn, hunits, halloc, Env.peerWait_unpaired hpair, Option.bind_eq_bind,
        Option.bind_some] at h
      obtain ⟨rs, hrs, h⟩ := tcStep_cases h
      rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · refine ⟨rfl, rfl, mt, v, u, ?_⟩
        by_cases hl : e.leads = true
        · simp only [hl, ↓reduceIte, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at hrs
          obtain ⟨cs, hcs, rfl⟩ := hrs
          simp [hl, full_span (ℓ := ℓ) (d := d) (c := c) (t := t) hcs]
        · simp [hl] at hrs
          subst rs
          simp [hl]
      · cases hf

end Lachesis.FA4
