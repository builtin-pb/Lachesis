import Kernels.AllReduceSglOneFence.Claim
import Kernels.AllReduceSglOneFence.Values

/-!
# What the calls compute: a second claim

* **`Summed`**: every number of a call's output is a sum of the eight ranks' numbers at that place, as `multimem.ld_reduce` adds them (`Reduction.gives`): it lies between a sum in f32 whose every step, the last one to bf16 too, is rounded down and one whose every step is rounded up, each in some order; where a NaN or an infinity is among the eight, or such a sum leaves the range, that bound is gone. **All eight ranks get the same bits**, since each sum is made once, by one rank, and stored into all eight workspaces.
* **`once`**: every byte of an output is written by one store, of its own call's copy out.
* **`still`**: the words are zero again, as `Contract` asks them for further calls.
* **`only`**: in global memory nothing is written but the workspaces, two words on each rank and the outputs.
-/

namespace Lachesis.AllReduceSglOneFence
open Front

/-- A sum of bf16 numbers, accumulated in f32, as `multimem.ld_reduce.add.acc::f32` makes one. -/
def added : Reduction := .sum Float.bf16 Float.f32

section
variable (S : Launches) (C : Calls) {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)} (X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E)

/-- Byte `b` of memory `m`, for every launch that maps it. -/
def byte (m b : Nat) : Option Nat × Loc := (none, .heap m b)

/-- Event `e` is a write of launch `k` to byte `l`; and it has the byte `y` there. -/
def Stores (k : Nat) (e : E) (l : Option Nat × Loc) : Prop := X.Writes e ∧ ¬X.IsInit e ∧ X.launchAt e = k ∧ X.In e l
def At (e : E) (l : Option Nat × Loc) (y : Nat) : Prop := ∃ i v, (X.fp e)[i]? = some l ∧ X.wv e = .num v ∧ bits v (8 * i) 8 = y

/-- **Launch `k` leaves the byte `y`** at `b` of memory `m`. -/
def Gives (k m b y : Nat) : Prop := ∃ e, Stores X k e (byte m b) ∧ At X e (byte m b) y

/-- Call `i` writes byte `b` of memory `m`, on rank `r`. -/
def Covers (i r m b : Nat) : Prop := ∃ n, C.sizes[i]? = some n ∧ C.output i r = m ∧ b < n

/-- **What call `j` finds** in byte `b` of its input on rank `r`: what the last call before it that writes there has left, or else what was there from the start. -/
def Finds (j r b y : Nat) : Prop :=
  (∃ i < j, Covers C i r (C.input j r) b ∧ (∀ i', i < i' → i' < j → ¬Covers C i' r (C.input j r) b) ∧ Gives X (copyOut i r) (C.input j r) b y) ∨
    (∀ i < j, ¬Covers C i r (C.input j r) b) ∧ (S.init (C.input j r) b).map Fin.val = some y

/-- Number `h` of a tensor, two bytes, by what stands in its bytes. -/
def Number (stands : Nat → Nat → Prop) (h v : Nat) : Prop := v < 2 ^ 16 ∧ ∀ b < 2, stands (2 * h + b) (v / 256 ^ b % 256)

/-- **Number `h` of call `j`**: from the eight ranks' numbers `x` one sum is made, and every rank gets it. -/
def Summed (j h : Nat) : Prop :=
  ∃ x s, (∀ q < 8, Number (Finds S C X j q) h (x q)) ∧ added.gives ((List.range 8).map x) s ∧ ∀ r < 8, Number (Gives X (copyOut j r) (C.output j r)) h s

/-- Write `e` is the last to byte `l`; and the `n` bytes from `off` of memory `m` end as the number `v`. -/
def Last (e : E) (l : Option Nat × Loc) : Prop := X.Writes e ∧ X.In e l ∧ ∀ e', X.In e' l → ¬X.co e e'
def Ends (m off n v : Nat) : Prop := ∀ b < n, ∃ e, Last X e (byte m (off + b)) ∧ At X e (byte m (off + b)) (v / 256 ^ b % 256)

/-- **What the calls compute.** -/
structure Output : Prop where
  sums : ∀ j n, C.sizes[j]? = some n → ∀ h < n / 2, Summed S C X j h
  once : ∀ j r m b, r < 8 → Covers C j r m b → ∃! e, Stores X (copyOut j r) e (byte m b)
  still : ∀ r < 8, ∀ c < 32, Ends X (8 + r) (128 * c + 4) 4 0
  only : ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l → X.space l = .global →
    (∃ r < 8, (∃ b < C.room, l = byte r b) ∨ ∃ c < 2, ∃ b < 4, l = byte (8 + r) (128 * c + 4 + b)) ∨ ∃ j, ∃ r < 8, ∃ m b, Covers C j r m b ∧ l = byte m b

end

open Hist Host Exec in
/-- **What a run computes.** -/
theorem Hist.output {S : Launches} (h : Hist S) (hx : S.prog.Executes h.runs h.X) (done : S.prog.Complete h.runs) : Output S h.C h.X := by
  have en := all_ended hx done
  have fed := (right hx).1
  obtain ⟨-, len⟩ := h.hc.calls
  have size {κ j n : Nat} (hs : h.C.sizes[j]? = some n) (e : κ / 24 = j) : h.size κ = n := by unfold Host.size; rw [e, List.getD_eq_getElem?_getD, hs]; rfl
  have out {u : S.Thread} {j r : Nat} (hu : u.1.val = 24 * j + 16 + r) (hr : r < 8) : to_ h.toHost u = h.C.output j r := by
    unfold to_; rw [ite_eq_right (by omega), show u.1.val / 24 = j by omega, show u.1.val % 8 = r by omega]
  have fits {j n} (hs : h.C.sizes[j]? = some n) : j < h.C.sizes.length := (List.getElem?_eq_some_iff.1 hs).1
  constructor
  · intro j n hs k hk
    have hj := fits hs
    obtain ⟨t, i, s, tj, hi, b1, b2⟩ := h.round_of (b := 2 * k) ⟨24 * j, by omega⟩ (by rw [size hs (by simp)]; omega)
    replace tj : t.1.val / 24 = j := by simp only at tj; omega
    obtain ⟨g, tile⟩ : ∃ g, h.tile t i = 16 * g := ⟨_, rfl⟩
    have get : ∀ q < 8, ∀ b < 2, ∃ v < 2 ^ 16, (h.o t (h.ld t i)).1.own (8 * q + (2 * k - h.tile t i) / 2) = .num v ∧ Finds S h.C h.X j q (2 * k + b) (v / 256 ^ b % 256) := fun q hq b hb => by
      obtain ⟨p, u, y, hu, hp, lp, wp, go⟩ := gathered fed en s hi hq (b := 2 * k + b) (by omega) (by omega)
      obtain ⟨e, x, he, re, oe, le, on⟩ := copied hp lp
      have fm : from_ h.toHost u = h.C.input j q := by unfold from_; rw [ite_eq_left (by omega), show u.1.val / 24 = j by omega, show u.1.val % 8 = q by omega]
      obtain ⟨y, hy, find⟩ := brought fed en (by omega) he re oe le
      obtain ⟨v, lv, ov, bv⟩ := go y (on y hy)
      rw [show (2 * k + b - h.tile t i) / 2 = (2 * k - h.tile t i) / 2 by omega] at ov
      rw [show (2 * k + b - h.tile t i) % 2 = b by omega, bits, pow_mul] at bv
      refine ⟨v, lv, ov, ?_⟩
      change v / 256 ^ b % 256 = y at bv
      rw [bv]; unfold Finds; rw [← fm]
      rcases find with ⟨p, u', z, hp, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2⟩
      · have eu : u'.1.val = 24 * (u'.1.val / 24) + 16 + q := by omega
        refine .inl ⟨u'.1.val / 24, by omega, ⟨_, h.size_get u'.1, (out eu hq).symm.trans a4, a7⟩, fun i' l1 l2 ⟨n', c1, c2, c3⟩ => ?_, p, ⟨a6, not_init_own hp.ev, hp.launchAt.trans eu, a5⟩, a9⟩
        exact absurd (a8 i' n' l1 (by omega) c1 (by rw [show u.1.val % 8 = q by omega]; exact c2)) (by omega)
      · exact .inr ⟨fun i' l1 ⟨n', c1, c2, c3⟩ => absurd (a1 i' n' (by omega) c1 (by rw [show u.1.val % 8 = q by omega]; exact c2)) (by omega), a2⟩
    refine ⟨fun q => ((h.o t (h.ld t i)).1.own (8 * q + (2 * k - h.tile t i) / 2)).loaded 2 ((h.o t (h.ld t i)).2.num (8 * q + (2 * k - h.tile t i) / 2)), _, fun q hq => ?_, adds en s hi _ (by omega), fun r hr => ⟨Nat.mod_lt _ (by decide), fun b hb => ?_⟩⟩
    · obtain ⟨v, lv, ov, -⟩ := get q hq 0 (by decide)
      have num : ∀ m, (Val.num v).loaded 2 m = v := fun _ => Nat.mod_eq_of_lt lv
      simp only [ov, num]
      refine ⟨lv, fun b hb => ?_⟩
      obtain ⟨v', -, ov', fd⟩ := get q hq b hb
      rw [ov] at ov'; cases ov'
      exact fd
    · obtain ⟨p, u, y, hu, hp, lp, wp, val⟩ := handed fed en s hi hr (b := 2 * k + b) (by omega) (by omega)
      rw [tj] at hu
      rw [out hu hr] at lp val
      refine ⟨p, ⟨wp, not_init_own hp.ev, hp.launchAt.trans hu, lp⟩, ?_⟩
      rw [show 8 * (2 * k + b - h.tile t i) = 16 * ((2 * k - h.tile t i) / 2) + 8 * b by omega, ← bits_bits (w := 16) (by omega)] at val
      rwa [show ∀ x, bits x (8 * b) 8 = x / 256 ^ b % 256 from fun x => by rw [bits, pow_mul]; rfl] at val
  · rintro j r m b hr ⟨n, hs, rfl, hb⟩
    have hj := fits hs
    have big := ((h.hc.tensors j hj r hr).1 _ (.tail _ (.head _))).1
    obtain ⟨u, p, y, hu, hp, lp, wp⟩ := put_at (h := h) (b := b) ⟨24 * j + 16 + r, by omega⟩ (by simp; omega) (by rw [size hs (by simp; omega)]; exact hb) fun u _ => en u
    have hu := congrArg Fin.val hu; simp only at hu
    rw [out hu hr] at lp
    refine ⟨p, ⟨wp, not_init_own hp.ev, hp.launchAt.trans hu, lp⟩, fun e ⟨w, i, l, le⟩ => ?_⟩
    obtain ⟨t, a, k, x, he⟩ := (h.init_or_at e).resolve_left i
    have tl : t.1.val = 24 * j + 16 + r := he.launchAt.symm.trans l
    obtain ⟨-, rfl, -⟩ := tensor_store he le w big
    exact alone he hp le lp (.inr big) w (by unfold time; omega)
  · intro r hr c hc b hb
    have mem : byte (8 + r) (128 * c + 4 + b) ∈ cell r c := List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩
    have nth : ∀ {m off k b : Nat}, b < k → (bytes m off k)[b]? = some (byte m (off + b)) := bytes_get
    by_cases c2 : c < 2
    · obtain ⟨z0, hz0⟩ := MegaMoeEightGpus.inits_of hx (none, .heap (8 + r) (128 * c + 4 + 0))
      obtain ⟨z, zs, last, val⟩ := still en hr c2 ⟨_, _, hz0⟩ (by simp [In, Exec.fp, hz0])
      refine ⟨z, ⟨zs.writes, zs.in_ mem, fun e le co => last e (h.ok.wf.co_wf _ _ co).2.1 _ mem le co⟩, b, 0, ?_, val, by simp [bits]⟩
      rw [zs.fp]; exact nth hb
    · -- no thread writes this word
      have no {w} (hw : h.X.Writes w) (hl : h.X.In w (byte (8 + r) (128 * c + 4 + b))) : h.X.IsInit w := (word_writes hr mem hw hl).resolve_right fun s => c2 (by obtain ⟨_, _, _, _, _, -, -, c2, -⟩ := s.ev; exact c2)
      obtain ⟨z0, hz0⟩ := MegaMoeEightGpus.inits_of hx (byte (8 + r) (128 * c + 4 + b))
      classical
      obtain ⟨z, zw, zl, last⟩ := last_write (G := h.X) (A := ∅) h.ok (fun w hw hl => .inl (no hw hl)) (by simp) ⟨_, _, hz0⟩ (by simp [In, Exec.fp, hz0])
      have val := cell_init hr hc (i := b) (nth hb) (no zw zl) zl
      obtain ⟨l, v, ez⟩ := no zw zl
      obtain rfl : _ = l := by simpa [In, Exec.fp, ez] using zl
      exact ⟨z, ⟨zw, zl, fun e le co => last e (h.ok.wf.co_wf _ _ co).2.1 le co⟩, 0, 0, by simp [Exec.fp, ez], val, by simp [bits]⟩
  · intro e l w i le sp
    obtain ⟨t, a, k, x, he⟩ := (h.init_or_at e).resolve_left i
    obtain ⟨m, b, rfl⟩ : ∃ m b, l = (none, .heap m b) := by
      rcases places he le with g | ⟨j, p, n, w', off, v, hp, rfl, -⟩ | ⟨s, rfl⟩ | ⟨n, rfl⟩
      · exact g
      · rw [h.param_space hp] at sp; cases sp
      · rw [h.res_space t.1 (by simp) rfl] at sp; cases sp
      · rw [h.res_space t.1 (by simp) rfl] at sp; cases sp
    have room := (h.size_ok t.1).2.2.1
    have call := ends h.toHost t
    rcases he.uses le with ⟨n, s, hi, hm, b1, b2, -⟩ | @⟨q, c, w', hq, hm, b1, b2⟩ | ⟨s, hn, b1, b2, -, ⟨-, -, g⟩ | ⟨-, hm, -⟩⟩
    · exact .inl ⟨m, hm, .inl ⟨b, by have := tile_lt hi; omega, rfl⟩⟩
    · exact .inl ⟨q, hq, .inr ⟨c, w'.op.1, b - (128 * c + 4), by omega, by unfold byte; rw [hm]; congr; omega⟩⟩
    · exact (no_write he g w).elim
    · unfold isSum at s
      by_cases first : t.1.val % 24 / 8 = 0
      · unfold to_ at hm; rw [ite_eq_left first] at hm
        exact .inl ⟨m, by omega, .inl ⟨b, by omega, rfl⟩⟩
      · rw [out (j := t.1.val / 24) (r := t.1.val % 8) (by omega) (by omega)] at hm
        exact .inr ⟨t.1.val / 24, t.1.val % 8, by omega, m, b, ⟨_, h.size_get t.1, hm.symm, by omega⟩, rfl⟩

/-- **Every number is the sum of the eight.** -/
theorem results : ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds → ∀ C S, Contract C S ds → S.Admits ds →
    ∀ runs, S.prog.Runs runs → S.prog.Complete runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted → Output S C X := by
  intro ds e C S hc ha runs run done E X hx ok
  obtain rfl := Except.ok.inj (decoded.symm.trans e)
  exact Hist.output (Hist.whole ⟨C, hc, ha⟩ run.issued hx ok) hx done

end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.results
