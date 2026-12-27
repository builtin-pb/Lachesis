import Kernels.AllReduceSgl.Contract
import Kernels.TopkMask.Script

/-! # What the host gives to each launch and to each of its threads

Launch `κ` is one of call `κ / 24`, on rank `κ % 8`: its copy in, its sum or its copy out, as `κ % 24 / 8` is 0, 1 or 2. -/

namespace Lachesis.AllReduceSgl
open Front Flow

noncomputable abbrev copyK : KDecoded := copyText.program
noncomputable abbrev sumK : KDecoded := text.program

/-- A program that the contract admits. -/
structure Host (S : Launches) where
  C : Calls
  hc : Contract C S [copyK, sumK]
  ha : S.Admits [copyK, sumK]

namespace Host
variable {S : Launches} (H : Host S)
include H

/-- The bytes of a tensor in launch `κ`'s call; and where a copy reads and writes. -/
def size (κ : Nat) : Nat := H.C.sizes.getD (κ / 24) 0
def src (κ : Nat) : Nat := if κ % 24 / 8 = 0 then H.C.place (H.C.input (κ / 24) (κ % 8)) else H.C.work (κ % 8) (κ % 8)
def dst (κ : Nat) : Nat := if κ % 24 / 8 = 0 then H.C.work (κ % 8) (κ % 8) else H.C.place (H.C.output (κ / 24) (κ % 8))

theorem call_lt (κ : Fin S.launches.length) : κ.val / 24 < H.C.sizes.length := by
  have := κ.isLt; have := H.hc.calls.2; omega

theorem size_get (κ : Fin S.launches.length) : H.C.sizes[κ.val / 24]? = some (H.size κ) := by
  rw [size, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (H.call_lt κ)]; rfl

theorem size_ok (κ : Fin S.launches.length) : 0 < H.size κ ∧ 32 ∣ H.size κ ∧ H.size κ ≤ H.C.room ∧ H.size κ ≤ 2 ^ 27 :=
  H.hc.sizes _ (List.mem_of_getElem? (H.size_get κ))

theorem launch (κ : Fin S.launches.length) : Launch H.C κ (κ / 24) (κ % 8) (H.size κ) S.launches[κ] ∧
    (κ.val % 24 / 8 = 1 ∧ S.launches[κ].d = sumK ∧ Sum H.C (κ % 8) (H.size κ) S.launches[κ].ℓ ∨
      κ.val % 24 / 8 ≠ 1 ∧ S.launches[κ].d = copyK ∧ Copy (H.size κ) (H.dst κ) (H.src κ) S.launches[κ].ℓ) := by
  have hn := H.size_get κ
  have r : κ.val % 8 < 8 := by omega
  have get : ∀ g, S.launches[κ.val]? = some g → g = S.launches[κ] := fun g h => (Option.some.inj ((List.getElem?_eq_getElem κ.isLt).symm.trans h)).symm
  rcases (by omega : κ.val % 24 / 8 = 0 ∨ κ.val % 24 / 8 = 1 ∨ κ.val % 24 / 8 = 2) with h | h | h
  · obtain ⟨g, hg, hd, hl, hk⟩ := H.hc.copiesIn _ _ hn _ r
    rw [show copyIn (κ.val / 24) (κ.val % 8) = κ.val by unfold copyIn; omega] at hg hl
    obtain rfl := get g hg
    exact ⟨hl, .inr ⟨by omega, (Option.some.inj hd).symm, by simpa [dst, src, h] using hk⟩⟩
  · obtain ⟨g, hg, hd, hl, hk⟩ := H.hc.sums _ _ hn _ r
    rw [show reduce (κ.val / 24) (κ.val % 8) = κ.val by unfold reduce; omega] at hg hl
    obtain rfl := get g hg
    exact ⟨hl, .inl ⟨h, (Option.some.inj hd).symm, hk⟩⟩
  · obtain ⟨g, hg, hd, hl, hk⟩ := H.hc.copiesOut _ _ hn _ r
    rw [show copyOut (κ.val / 24) (κ.val % 8) = κ.val by unfold copyOut; omega] at hg hl
    obtain rfl := get g hg
    exact ⟨hl, .inr ⟨by omega, (Option.some.inj hd).symm, by simpa [dst, src, h] using hk⟩⟩

/-- The threads of a block, and the blocks. -/
def threads (κ : Nat) : Nat := if κ % 24 / 8 = 1 then 512 else 128
def blocks (κ : Nat) : Nat := if κ % 24 / 8 = 1 then 32 else (H.size κ / 32 + 127) / 128

theorem shape (κ : Fin S.launches.length) : S.launches[κ].ℓ.grid = (H.blocks κ, 1, 1) ∧ S.launches[κ].ℓ.block = (threads κ, 1, 1) := by
  rcases (H.launch κ).2 with ⟨h, -, s⟩ | ⟨h, -, s⟩ <;> simpa [blocks, threads, h] using s.grid

theorem nctas (κ : Fin S.launches.length) : S.launches[κ].ℓ.nctas = H.blocks κ := by
  change PTX.vol S.launches[κ].ℓ.grid = _; rw [(H.shape κ).1]; simp [PTX.vol]
theorem nthreads (κ : Fin S.launches.length) : S.launches[κ].ℓ.nthreads = threads κ := by
  change PTX.vol S.launches[κ].ℓ.block = _; rw [(H.shape κ).2]; simp [PTX.vol]

variable (t : S.Thread)

theorem cta_lt : t.2.1.val < H.blocks t.1 := t.2.1.isLt.trans_eq (H.nctas t.1)
theorem tid_lt : t.2.2.val < threads t.1 := t.2.2.isLt.trans_eq (H.nthreads t.1)

/-- A thread of each place. -/
theorem thread (κ : Fin S.launches.length) {c u : Nat} (hc : c < H.blocks κ) (hu : u < threads κ) :
    ∃ t : S.Thread, t.1 = κ ∧ t.2.1.val = c ∧ t.2.2.val = u :=
  ⟨⟨κ, ⟨c, hc.trans_eq (H.nctas κ).symm⟩, ⟨u, hu.trans_eq (H.nthreads κ).symm⟩⟩, rfl, rfl, rfl⟩

/-- A launch waits for those before it on its rank: none for a rank's first. -/
theorem stream (κ : Fin S.launches.length) : (S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty) = decide (κ.val < 8) := by
  have o := (H.launch κ).1.order
  rw [Bool.eq_iff_iff, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b⟩
    by_contra h
    rcases (o (κ.val - 8)).2 (by omega) with x | x
    · rw [a] at x; cases x
    · rw [b] at x; cases x
  · intro h
    exact ⟨List.eq_nil_iff_forall_not_mem.2 fun p hp => by have := (o p).1 (.inl hp); omega,
      List.eq_nil_iff_forall_not_mem.2 fun p hp => by have := (o p).1 (.inr hp); omega⟩

theorem code : (S.prog.env t).code = S.launches[t.1].d.body ++ (if t.1.val < 8 then [] else [(none, .asyncWait .start), (none, .bra 0)]) := by
  obtain ⟨κ, c, u⟩ := t
  have h := H.stream κ
  simp only [Launches.prog, h]
  by_cases k : κ.val < 8 <;> simp [k, startAfter] <;> rfl

theorem start : (S.prog.env t).start.pc = if t.1.val < 8 then 0 else S.launches[t.1].d.body.length := by
  obtain ⟨κ, c, u⟩ := t
  have h := H.stream κ
  simp only [Launches.prog, h]
  by_cases k : κ.val < 8 <;> simp [k, startAfter, Env.start] <;> rfl

theorem window : (S.prog.env t).window = 0 := by
  obtain ⟨κ, c, u⟩ := t
  have hr : S.launches[κ].ℓ.clusters.rank c.val = 0 := by
    change Clusters.rank ⟨_, S.launches[κ].ℓ.cluster⟩ c.val = 0
    rw [(H.launch κ).1.cluster]; exact Clusters.rank_one _ _
  simp only [Launches.prog]
  split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;> rw [hr, Nat.zero_mul]

theorem sum_text (h : S.launches[t.1].d = sumK) : OfText (S.prog.env t) text.line 80 0 := by
  refine ⟨fun {pc} hp => ?_, H.window t⟩
  have hp := Nat.blt_eq.mp hp
  rw [H.code, h, List.getElem?_append_left (by rw [text.body]; simpa using hp), text.body]
  simp [hp]

theorem copy_text (h : S.launches[t.1].d = copyK) : OfText (S.prog.env t) copyText.line 20 0 := by
  refine ⟨fun {pc} hp => ?_, H.window t⟩
  have hp := Nat.blt_eq.mp hp
  rw [H.code, h, List.getElem?_append_left (by rw [copyText.body]; simpa using hp), copyText.body]
  simp [hp]

/-- The special registers that each text reads. -/
def entry (t : S.Thread) : Regs := if t.1.val % 24 / 8 = 1 then [(0, t.2.1.val), (1, t.2.2.val), (2, 512), (3, 32)] else [(0, t.2.1.val), (1, 128), (2, t.2.2.val)]

theorem initial : Knows (S.prog.env t).start (entry t) := by
  have hc := H.cta_lt t; have hu := H.tid_lt t
  obtain ⟨κ, c, u⟩ := t
  have init : (S.prog.env ⟨κ, c, u⟩).start.regs = (S.launches[κ].ℓ.env S.launches[κ].d c u).initial := by
    simp only [Launches.prog]; split <;> rfl
  have s := H.shape κ
  dsimp only at hc hu
  intro r v hv
  rw [init, (S.launches[κ].ℓ.kenv S.launches[κ].d c u).initial r]
  have sum : sumK.sregs = [.ctaid .x, .tid .x, .ntid .x, .nctaid .x] := by decide +kernel
  have copy : copyK.sregs = [.ctaid .x, .ntid .x, .tid .x] := by decide +kernel
  have e1 : c.val % S.launches[κ].ℓ.grid.1 = c.val := by rw [s.1]; exact Nat.mod_eq_of_lt hc
  have e2 : u.val % S.launches[κ].ℓ.block.1 = u.val := by rw [s.2]; exact Nat.mod_eq_of_lt hu
  rcases (H.launch κ).2 with ⟨h, d, -⟩ | ⟨h, d, -⟩
  · rw [d, sum]; simp only [entry, h, ite_true] at hv
    simp only [blocks, threads, h, ite_true] at s
    rcases r with _ | _ | _ | _ | r <;> simp [List.lookup_cons] at hv <;> subst hv
    exacts [congrArg some e1, congrArg some e2, congrArg (some ·.1) s.2, congrArg (some ·.1) s.1]
  · rw [d, copy]; simp only [entry, h, ite_false] at hv
    simp only [threads, h, ite_false] at s
    rcases r with _ | _ | _ | r <;> simp [List.lookup_cons] at hv <;> subst hv
    exacts [congrArg some e1, congrArg (some ·.1) s.2, congrArg some e2]

theorem at_start : Flow.At (fun _ => True) (S.prog.env t).start (if t.1.val < 8 then 0 else S.launches[t.1].d.body.length) 0 (entry t) :=
  ⟨H.start t, rfl, H.initial t, trivial⟩

end Host
end Lachesis.AllReduceSgl
