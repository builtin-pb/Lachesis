import Proofs.Snapshot.Sampling.Lockstep.Safe
import Proofs.Snapshot.Sampling.Target
import Proofs.Snapshot.Sampling.Decode.Source
import Proofs.Snapshot.Sampling.Facts
import Proofs.Exist.Decoded

/-! # The claim, from the machine

What each CTA's run on the lockstep machine must end in (`End`), and that it gives the two conjuncts of `Output`. -/
namespace Lachesis.Samp
open Front Exec
open Lockstep hiding Apart arg
open Targets.FiTopkToppSampling hiding text

variable {ℓ : KLaunch}

/-- The CTA's own output: the bytes `fp` of its token, or of its flag. -/
def Mine (ℓ : KLaunch) (a n : Nat) (fp : List Loc) : Prop := (List.range n).mapM (fun j => ℓ.allocLoc 1 (a + j)) = some fp

/-- **What a CTA's run ends in**: it read global memory only where its output is decided from, wrote only its own token and
flag, and these say an `s` that `Says` allows. -/
structure End (ℓ : KLaunch) (c : Fin ℓ.nctas) (Says : Option Nat → Prop) (C : Cfg ℓ.nthreads) : Prop where
  reads : ∀ u fp k, C.seen u fp k → (∀ n, k ≠ .write n) → ∀ l ∈ fp, program.V.spaceOf l = .global →
    Among ℓ (sources ℓ program c) l
  writes : ∀ u fp k, C.seen u fp k → k ≠ .read → ∀ l ∈ fp, program.V.spaceOf l = .global → ∃ v, k = .write v ∧
    (Mine ℓ (Targets.FiTopkToppSampling.tokens ℓ + 4 * c) 4 fp ∨ Mine ℓ (valid ℓ + c) 1 fp)
  sampled : V ℓ < 2 ^ 31 → ∃ s, Says s ∧
    ∀ fp, (Mine ℓ (Targets.FiTopkToppSampling.tokens ℓ + 4 * c) 4 fp → (∃ u, C.seen u fp (.write (s.getD 0))) ∧
        ∀ u v, C.seen u fp (.write v) → v = s.getD 0) ∧
      (Mine ℓ (valid ℓ + c) 1 fp → (∃ u, C.seen u fp (.write (if s.isSome then 1 else 0))) ∧
        ∀ u v, C.seen u fp (.write v) → v = if s.isSome then 1 else 0)

/-- Every CTA of the launch wins, in one number of ticks. -/
def Won (ℓ : KLaunch) (Says : Fin ℓ.nctas → Option Nat → Prop) : Prop := ∃ N, ∀ c, Wins program c (End ℓ c (Says c)) N (first program c)

theorem plain : Plain program := table.plain

/-- No launch gives a tensor map: no parameter holds one. -/
theorem no_maps (hc : Contract ℓ program) : ℓ.maps = [] := by
  obtain ⟨_, ⟨-, -, -, -, -, -, -, -, maps, -⟩, -⟩ := hc
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  obtain ⟨-, ⟨q, n, hq, h1, h2, -⟩, -⟩ := maps p hp
  have small : program.params.all (fun q => decide (q.size ≤ 8)) = true := by by_reduction
  have := of_decide_eq_true (List.all_eq_true.mp small q (List.of_mem_zip hq).1)
  omega

theorem fits (hc : Contract ℓ program) : Exist.Fit (ℓ.prog program) := by
  have bars : program.body.all (fun p => match p.2 with
      | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = true := by by_reduction
  have peers : program.peers = false := by by_reduction
  have fences : program.body.all (fun p => !(p.2 matches .cpFenceProxy ..)) = true := by by_reduction
  obtain ⟨_, -, -, -, hcl, -⟩ := id hc
  refine Exist.fit_of_decoded decoded hcl peers (Exist.counts_of_immediate bars) (Exist.syncs_of_immediate bars)
    (by simp [Realizable.Elements, no_maps hc]) ⟨fun t g a b h => ?_, fun t rs s r z _ hv u hu => ?_⟩
  · have := List.all_eq_true.mp fences _ h; simp at this
  · cases Lockstep.shape (c := t.1) (t := t.2) plain hv <;> cases hu

theorem claim {Says : ∀ ℓ : KLaunch, Fin ℓ.nctas → Option Nat → Prop} (won : ∀ ℓ, Contract ℓ program → Won ℓ (Says ℓ)) :
    KernelClaim Targets.FiTopkToppSampling.text Contract := by
  refine ⟨program, decoded, rfl, ⟨launch 256 256 129280 false, launches (by by_reduction) (256, 256, 129280, false) (by simp)⟩, fun ℓ hc => ?_⟩
  have shape : ℓ.nthreads = 1024 := by
    obtain ⟨_, -, -, hb, -⟩ := hc; simp [KLaunch.nthreads, hb]
  obtain ⟨N, win⟩ := won ℓ hc
  have hs := safe plain (by rw [shape]) (by rw [shape]; decide) win
  exact ⟨hs, Exist.realizable_of_safe (fits hc) hs⟩

/-- An address names one byte. -/
theorem allocLoc_inj {a b : Nat} {l : Loc} (ha : ℓ.allocLoc 1 a = some l) (hb : ℓ.allocLoc 1 b = some l) : a = b := by
  obtain ⟨k, A, hA, h1, h2, rfl⟩ := allocLoc_byte ha
  obtain ⟨k', B, hB, h3, h4, h⟩ := allocLoc_byte hb
  obtain ⟨rfl, h⟩ := Loc.heap.inj h
  rw [hA] at hB; cases hB
  omega

theorem allocLoc_global {a : Nat} {l : Loc} (ha : ℓ.allocLoc 1 a = some l) : program.V.spaceOf l = .global := by
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ha; rfl

theorem Mine.get {a n : Nat} {fp : List Loc} (h : Mine ℓ a n fp) {l : Loc} (hl : l ∈ fp) : ∃ j < n, ℓ.allocLoc 1 (a + j) = some l := by
  obtain ⟨j, hj, h⟩ := mem_mapM h hl
  exact ⟨j, List.mem_range.mp hj, h⟩

theorem Mine.at_ {a n : Nat} {fp : List Loc} (h : Mine ℓ a n fp) {j : Nat} (hj : j < n) :
    ∃ l, ℓ.allocLoc 1 (a + j) = some l ∧ fp[j]? = some l := by
  have h' := (mapM_getElem? h).2 j
  rw [List.getElem?_range hj, Option.bind_some] at h'
  have : j < fp.length := by rw [(mapM_getElem? h).1]; simpa using hj
  exact ⟨fp[j], by rw [h', List.getElem?_eq_getElem this], List.getElem?_eq_getElem this⟩

theorem out_token : (Targets.FiTopkToppSampling.tokens ℓ, 4 * B ℓ) ∈ outputs ℓ := List.mem_cons_self
theorem out_valid : (valid ℓ, B ℓ) ∈ outputs ℓ := List.mem_cons_of_mem _ List.mem_cons_self

/-- An output is allocated, byte by byte. -/
theorem mine_exists {a n : Nat} (h : ∀ j < n, (ℓ.allocLoc 1 (a + j)).isSome) : ∃ fp, Mine ℓ a n fp := by
  unfold Mine
  have : ∀ xs : List Nat, (∀ j ∈ xs, (ℓ.allocLoc 1 (a + j)).isSome) → ∃ fp, xs.mapM (fun j => ℓ.allocLoc 1 (a + j)) = some fp := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons x xs ih =>
      intro h
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
      obtain ⟨fp, hf⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      exact ⟨l :: fp, by rw [List.mapM_cons, hl, hf]; rfl⟩
  exact this _ fun j hj => h j (List.mem_range.mp hj)

/-- What an output's address is beside another's, and beside what the output is decided from. -/
theorem apart_out (hc : Contract ℓ program) {b b' : Nat} (hb : b < B ℓ) (hb' : b' < B ℓ) :
    (∀ i < 4, ∀ j < 4, Targets.FiTopkToppSampling.tokens ℓ + 4 * b + i = Targets.FiTopkToppSampling.tokens ℓ + 4 * b' + j → b = b') ∧
    (∀ i < 4, ∀ j < 1, Targets.FiTopkToppSampling.tokens ℓ + 4 * b + i ≠ valid ℓ + b' + j) ∧
    ∀ x ∈ sources ℓ program b, ∀ j < x.2, (∀ i < 4, x.1 + j ≠ Targets.FiTopkToppSampling.tokens ℓ + 4 * b' + i) ∧
      ∀ i < 1, x.1 + j ≠ valid ℓ + b' + i := by
  obtain ⟨rows, -, -, -, -, -, -, ⟨s1, s2⟩, hrow, -, -, -, ap, apin⟩ := hc
  refine ⟨fun i hi j hj h => by omega, fun i hi j hj h => by rcases ap with h' | h' <;> omega, ?_⟩
  -- each source lies in an input
  have inside : ∀ x ∈ sources ℓ program b, ∃ y ∈ inputs ℓ rows, y.1 ≤ x.1 ∧ x.1 + x.2 ≤ y.1 + y.2.2 := by
    have r := hrow b hb
    intro x hx
    simp only [sources, List.mem_cons, List.mem_map, List.mem_filter, List.not_mem_nil, or_false] at hx
    have opt {a al n} (h : (a, al, n) ∈ [(topKs ℓ, 4, 4 * rows), (topPs ℓ, 4, 4 * rows), (indices ℓ, 4, 4 * B ℓ),
        (seeds ℓ, 8, 8 * if arg ℓ 13 = 1 then B ℓ else 1), (offsets ℓ, 8, 8 * if arg ℓ 14 = 1 then B ℓ else 1)]) (h0 : a ≠ 0) :
        (a, al, n) ∈ inputs ℓ rows := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, by simpa using h0⟩)
    rcases hx with rfl | ⟨⟨a, i, n⟩, ⟨h, h0⟩, rfl⟩
    · refine ⟨_, List.mem_cons_self, by simp, ?_⟩
      have : V ℓ * row ℓ program b + V ℓ ≤ rows * V ℓ := by
        calc _ = (row ℓ program b + 1) * V ℓ := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ r
      change probs ℓ + 4 * (V ℓ * row ℓ program b) + 4 * V ℓ ≤ probs ℓ + 4 * rows * V ℓ
      rw [Nat.mul_assoc]; omega
    · have h1 : a ≠ 0 := by simpa using h0
      clear h0
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨_, opt (a := topKs ℓ) (al := 4) (n := 4 * rows) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change topKs ℓ + 4 * row ℓ program b + 4 ≤ topKs ℓ + 4 * rows; omega
      · refine ⟨_, opt (a := topPs ℓ) (al := 4) (n := 4 * rows) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change topPs ℓ + 4 * row ℓ program b + 4 ≤ topPs ℓ + 4 * rows; omega
      · refine ⟨_, opt (a := indices ℓ) (al := 4) (n := 4 * B ℓ) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change indices ℓ + 4 * b + 4 ≤ indices ℓ + 4 * B ℓ; omega
      · refine ⟨_, opt (a := seeds ℓ) (al := 8) (n := 8 * if arg ℓ 13 = 1 then B ℓ else 1) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change seeds ℓ + 8 * (arg ℓ 13 * b) + 8 ≤ seeds ℓ + 8 * _
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp s1 with h | h <;> simp [h]; omega
      · refine ⟨_, opt (a := offsets ℓ) (al := 8) (n := 8 * if arg ℓ 14 = 1 then B ℓ else 1) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change offsets ℓ + 8 * (arg ℓ 14 * b) + 8 ≤ offsets ℓ + 8 * _
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp s2 with h | h <;> simp [h]; omega
  intro x hx j hj
  obtain ⟨y, hy, h1, h2⟩ := inside x hx
  have h3 := apin _ out_token y hy
  have h4 := apin _ out_valid y hy
  simp only [Apart] at h3 h4
  exact ⟨fun i hi => by rcases h3 with h | h <;> omega, fun i hi => by rcases h4 with h | h <;> omega⟩

/-- **What a complete execution leaves**: `Output`, but for what is sampled: each output's token and flag say an `s` that `Says` allows. -/
theorem output {Says : Fin ℓ.nctas → Option Nat → Prop} (won : Won ℓ Says) (hc : Contract ℓ program)
    {rs} (hr : (ℓ.prog program).Runs rs) (complete : (ℓ.prog program).Complete rs) {E : Type} {X : Exec _ E}
    (hx : (ℓ.prog program).Executes rs X) (ha : X.Admitted) :
    (∀ r l, X.Reads r → X.In r l → X.space l = .global → Among ℓ (sources ℓ program (X.ctaOf r)) l ∧ ∃ w, X.IsInit w ∧ X.rf w l r) ∧
    (V ℓ < 2 ^ 31 → ∀ b < B ℓ, ∃ c : Fin ℓ.nctas, c.val = b ∧ ∃ s, Says c s ∧
      Written ℓ X b (Targets.FiTopkToppSampling.tokens ℓ + 4 * b) 4 (s.getD 0) ∧ Written ℓ X b (valid ℓ + b) 1 (if s.isSome then 1 else 0)) ∧
    ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global → Among ℓ (outputs ℓ) l := by
  have shape : ℓ.nthreads = 1024 := by
    obtain ⟨_, -, -, hb, -⟩ := id hc; simp [KLaunch.nthreads, hb]
  have grid : ℓ.nctas = B ℓ := by
    obtain ⟨_, -, ⟨-, h⟩, -⟩ := id hc; simp [KLaunch.nctas, B, PTX.vol, h]
  obtain ⟨N, win⟩ := won
  obtain ⟨x, -, fin⟩ := finishes plain (by rw [shape]) (by rw [shape]; decide) win hr complete hx ha
  choose C fin seen using fin
  let v := fullView hr hx ha x
  have cb (c : Fin ℓ.nctas) : c.val < B ℓ := grid ▸ c.isLt
  have space : X.space = program.V.spaceOf := by obtain ⟨_, -, -, -, -, -, -, h, -⟩ := v.index.part.events; exact h
  have did {e : E} {c u i fp k} (h : v.Access e (c, u) i fp k) : (C c).seen u fp k := (seen c u fp k).mpr ⟨i, h.acc⟩
  -- a write of an output's byte is of that output
  have writer {e : E} {l : Loc} (hw : X.Writes e) (hl : X.In e l) (hi : ¬X.IsInit e) (hs : program.V.spaceOf l = .global) :
      ∃ c u i fp y, v.Access e (c, u) i fp (.write y) ∧ l ∈ fp ∧
        (Mine ℓ (Targets.FiTopkToppSampling.tokens ℓ + 4 * c) 4 fp ∨ Mine ℓ (valid ℓ + c) 1 fp) := by
    rcases v.events plain e with ⟨l, h⟩ | ⟨⟨c, u⟩, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨l, o, ins, h⟩ | h⟩
    · exact (hi ⟨_, _, h⟩).elim
    · have hl' := h.mem.mp hl
      obtain ⟨y, rfl, h'⟩ := (fin c).writes u fp k (did h) (h.writes.mp hw) l hl' hs
      exact ⟨c, u, i, fp, y, h, hl', h'⟩
    · obtain ⟨-, l', h1, h2, -⟩ := h.obj
      have h1 : X.fp e = [l'] := h1
      obtain rfl : l = l' := by simpa [Exec.In, h1] using hl
      rw [h2] at hs; cases hs
    · have h : X.ev e = _ := h
      simp [Exec.Writes, Exec.acc?, h] at hw
    · have h : X.ev e = _ := h
      simp [Exec.Writes, Exec.acc?, h] at hw
  refine ⟨fun r l hrd hl hs => ?_, fun small b hb => ?_, fun w l hw hi hl hs => ?_⟩
  · rw [space] at hs
    rcases v.events plain r with ⟨l, h⟩ | ⟨⟨c, u⟩, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨l, o, ins, h⟩ | h⟩
    · have h : X.ev r = _ := h
      simp [Exec.Reads, Exec.acc?, h] at hrd
    · have hl' := h.mem.mp hl
      have among := (fin c).reads u fp k (did h) (h.reads.mp hrd) l hl' hs
      have hcta : X.ctaOf r = c := h.cta
      rw [hcta]
      refine ⟨among, ?_⟩
      obtain ⟨w, hrf⟩ := ha.wf.rf_total r l hrd hl
      refine ⟨w, ?_, hrf⟩
      by_contra hi
      obtain ⟨hw, -, hwl, -⟩ := ha.wf.rf_wf w l r hrf
      obtain ⟨c', u', i', fp', y, -, hin, mine⟩ := writer hw hwl hi hs
      obtain ⟨z, hz, j, hj, hloc⟩ := among
      obtain ⟨-, -, far⟩ := apart_out hc (cb c) (cb c')
      rcases mine with mine | mine <;> obtain ⟨j', hj', hloc'⟩ := mine.get hin
      · exact (far z hz j hj).1 j' hj' (allocLoc_inj hloc hloc')
      · exact (far z hz j hj).2 j' hj' (allocLoc_inj hloc hloc')
    · obtain ⟨-, l', h1, h2, -⟩ := h.obj
      have h1 : X.fp r = [l'] := h1
      obtain rfl : l = l' := by simpa [Exec.In, h1] using hl
      rw [h2] at hs; cases hs
    · have h : X.ev r = _ := h
      simp [Exec.Reads, Exec.acc?, h] at hrd
    · have h : X.ev r = _ := h
      simp [Exec.Reads, Exec.acc?, h] at hrd
  · -- the last write of an output whose writes are all one
    have written {a n y : Nat} (pos : 0 < n) {fp : List Loc} (mine : Mine ℓ a n fp) {c : Fin ℓ.nctas} {u}
        (one : (C c).seen u fp (.write y)) (all : ∀ u z, (C c).seen u fp (.write z) → z = y)
        (own : ∀ {e : E} {l c' u i fp' z}, v.Access e (c', u) i fp' (.write z) → l ∈ fp → l ∈ fp' →
          program.V.spaceOf l = .global → c' = c ∧ fp' = fp) : Written ℓ X c a n y := by
      obtain ⟨l0, hl0, h0⟩ := mine.at_ pos
      have in0 := List.mem_of_getElem? h0
      obtain ⟨i, r, hr', hacc⟩ := (seen c u fp _).mp one
      obtain ⟨e0, he0⟩ := v.access plain hr' hacc (List.getElem?_eq_some_iff.mp hr').1
      obtain ⟨⟨s, hs⟩, ⟨u', i', z, h⟩, top⟩ := (View.founded v l0).2.has_min {w | ∃ u i z, v.Access w.1 (c, u) i fp (.write z)}
        ⟨⟨e0, he0.writes.mpr (by simp), he0.mem.mpr in0⟩, u, i, y, he0⟩
      obtain rfl := all u' z (did h)
      obtain ⟨op, ev, -⟩ := id h.ev
      refine ⟨s, ⟨_, _, _, _, ev⟩, hs.1, h.cta, h.value, fun j hj => ?_⟩
      obtain ⟨l, hl, hf⟩ := mine.at_ hj
      refine ⟨l, hl, by have := h.fp_eq; change X.fp s = _ at this; rw [this]; exact hf, fun w hw hco => ?_⟩
      have hin := List.mem_of_getElem? hf
      have ww := (ha.wf.co_wf s w hco).2.1
      have hi : ¬X.IsInit w := fun hi => ha.co_cycle hco (ha.wf.co_init w s hi hs.1 ⟨l, hw, h.mem.mpr hin⟩
        (by rintro rfl; exact ha.wf.co_irrefl _ hco))
      obtain ⟨c', u1, i1, fp1, z1, h1, hl1, -⟩ := writer ww hw hi (allocLoc_global hl)
      obtain ⟨rfl, rfl⟩ := own h1 hin hl1 (allocLoc_global hl)
      exact top ⟨w, ww, h1.mem.mpr in0⟩ ⟨u1, i1, z1, h1⟩ hco
    obtain ⟨c, rfl⟩ : ∃ c : Fin ℓ.nctas, c.val = b := ⟨⟨b, grid ▸ hb⟩, rfl⟩
    obtain ⟨s, sampled, both⟩ := (fin c).sampled small
    have alloc : (∀ j < 4, (ℓ.allocLoc 1 (Targets.FiTopkToppSampling.tokens ℓ + 4 * c + j)).isSome) ∧
        ∀ j < 1, (ℓ.allocLoc 1 (valid ℓ + c + j)).isSome := by
      obtain ⟨_, -, -, -, -, -, -, -, -, -, -, al, -⟩ := id hc
      constructor
      · intro j hj
        rw [Nat.add_assoc]
        exact al _ out_token (4 * c + j) (by change _ < 4 * B ℓ; omega)
      · intro j hj
        rw [Nat.add_assoc]
        exact al _ out_valid (c + j) (by change _ < B ℓ; omega)
    -- whose write a byte of an output is
    have own {e : E} {l c' u i fp' z} (h : v.Access e (c', u) i fp' (.write z)) (hl' : l ∈ fp') (hs : program.V.spaceOf l = .global) :
        Mine ℓ (Targets.FiTopkToppSampling.tokens ℓ + 4 * c') 4 fp' ∨ Mine ℓ (valid ℓ + c') 1 fp' := by
      obtain ⟨_, -, h'⟩ := (fin c').writes u fp' _ (did h) (by simp) l hl' hs
      exact h'
    obtain ⟨f1, m1⟩ := mine_exists alloc.1
    obtain ⟨f2, m2⟩ := mine_exists alloc.2
    obtain ⟨⟨u1, one1⟩, all1⟩ := (both f1).1 m1
    obtain ⟨⟨u2, one2⟩, all2⟩ := (both f2).2 m2
    refine ⟨c, rfl, s, sampled, written (by decide) m1 one1 all1 fun {e l c' u i fp' z} h hl hl' hs => ?_,
      written (by decide) m2 one2 all2 fun {e l c' u i fp' z} h hl hl' hs => ?_⟩
    · obtain ⟨same, far, -⟩ := apart_out hc (cb c) (cb c')
      obtain ⟨j, hj, e1⟩ := m1.get hl
      rcases own h hl' hs with m | m <;> obtain ⟨j', hj', e2⟩ := m.get hl'
      · obtain rfl : c' = c := (Fin.ext (same j hj j' hj' (allocLoc_inj e1 e2))).symm
        exact ⟨rfl, Option.some.inj (m.symm.trans m1)⟩
      · exact (far j hj j' hj' (allocLoc_inj e1 e2)).elim
    · obtain ⟨-, far, -⟩ := apart_out hc (cb c') (cb c)
      obtain ⟨j, hj, e1⟩ := m2.get hl
      rcases own h hl' hs with m | m <;> obtain ⟨j', hj', e2⟩ := m.get hl'
      · exact (far j' hj' j hj (allocLoc_inj e2 e1)).elim
      · obtain rfl : c' = c := Fin.ext (by have := allocLoc_inj e1 e2; omega)
        exact ⟨rfl, Option.some.inj (m.symm.trans m2)⟩
  · rw [space] at hs
    obtain ⟨c, u, i, fp, y, h, hin, mine⟩ := writer hw hl hi hs
    rcases mine with mine | mine <;> obtain ⟨j, hj, e⟩ := mine.get hin
    · exact ⟨_, out_token, 4 * c + j, by have := cb c; change _ < 4 * B ℓ; omega, by rw [← e, Nat.add_assoc]⟩
    · exact ⟨_, out_valid, c + j, by have := cb c; change _ < B ℓ; omega, by rw [← e, Nat.add_assoc]⟩

end Lachesis.Samp
