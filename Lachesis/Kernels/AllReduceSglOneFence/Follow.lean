import Kernels.AllReduceSglOneFence.Walk
import Proofs.Kit.Flow.Arith

/-! # Each thread follows its script

The two texts, line by line (`line i` is line `i` of a text as decoded): first a sum's two waits, then its rounds, then each text from its first line to its end. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow

set_option maxRecDepth 5000

theorem unpack4 {L Q T : Type} {e : Env Nat L} {line : Nat → Flow.Line} {N W : Nat} {b : Regs} {K : State → Prop} {Ok : State → StepOut L → Prop} {P : Plan L Q T} {n pc m : Nat} {q : Q} {w x y z v : Nat} {a : Src Nat}
    (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (none, .unpack 32 [w, x, y, z] a)) (ha : opd W b a = some v)
    (cont : Go e Ok P K n (pc + 1) m ((z, bits v 96 32) :: (y, bits v 64 32) :: (x, bits v 32 32) :: (w, bits v 0 32) :: b) q) : Go e Ok P K (n + 1) pc m b q := by
  refine .silent (pc' := pc + 1) h hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, ⟨[], []⟩, ((((s.set w (bits v 0 32)).set x (bits v 32 32)).set y (bits v 64 32)).set z (bits v 96 32)).adv, by rw [Instr.step, hs.kn.opd h ha]; rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  rw [Instr.step, hs.kn.opd h ha] at hc; cases hc
  exact ⟨rfl, _, ((((hs.set _ _).set _ _).set _ _).set _ _).next, cont⟩

theorem disp {b : Regs} {r v j : Nat} (h : b.lookup r = some v) (hv : v + j < 2 ^ 64) : opd 0 b (.disp r 64 (j : Int)) = some (v + j) := by
  simp only [opd, h]; exact congrArg some (ofInt_add rfl hv)

theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by unfold ind; simp only [h]

theorem other {b : Regs} {r x v : Nat} (h : r ≠ x) : List.lookup r ((x, v) :: b) = b.lookup r := by
  rw [List.lookup_cons, beq_eq_false_iff_ne.2 h]

theorem unpacked {v : Nat} (h : v < 2 ^ 128) : cat 96 (bits v 96 32) (cat 64 (bits v 64 32) (cat 32 (bits v 32 32) (bits v 0 32))) = v := by
  simp only [cat, bits]; norm_num at h ⊢; omega

theorem first_share {N r : Nat} (hr : r < 8) : first N r + share N r ≤ N := by
  unfold first share
  have : r * (N / 8) ≤ 7 * (N / 8) := Nat.mul_le_mul_right _ (by omega)
  interval_cases r <;> split <;> omega

variable {S : Launches} (H : Host S) (t : S.Thread)

namespace Host
include H

theorem words_lt {q : Nat} (hq : q < 8) : H.C.words (t.1 % 8) q + 128 * H.C.slots < 2 ^ 64 := by
  obtain ⟨A, hA, e1, e2⟩ := (H.alloc (H.maps_word (j := t.1 / 24) (r := t.1 % 8) (n := H.size t.1) hq)).1
  rw [← e1, ← e2]; exact (H.admits t.1).below A (List.mem_of_getElem? hA)

theorem group_lt : H.C.group (t.1 % 8) + H.C.room < 2 ^ 64 := by
  have h := (H.ha.2.1 _ (List.getElem_mem t.1.isLt)).2.2.2.2.1 (H.C.group (t.1 % 8), H.C.room) (by rw [show S.launches[t.1.val].multi = _ from (H.launch t.1).1.multicast]; simp)
  exact h.below ⟨_, _, fun _ => none⟩ (by simp)

theorem ctaSize (hs : t.1.val % 24 / 8 = 1) : (S.prog.env t).ctaSize = 512 := by
  have n := H.nthreads t.1; simp only [threads, hs, ite_true] at n
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> change 32 * ((S.launches[κ].ℓ.nthreads + 31) / 32) = 512 <;> rw [n]

theorem lanes : (S.prog.env t).lanes = full := by
  have n := H.nthreads t.1; have hu := H.tid_lt t
  obtain ⟨κ, c, u⟩ := t
  have e : (S.prog.env ⟨κ, c, u⟩).lanes = (S.launches[κ].ℓ.env S.launches[κ].d c u).lanes := by simp only [Launches.prog]; split <;> rfl
  rw [e, KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    refine lt_of_lt_of_eq ?_ n.symm
    have d : threads κ = 512 ∨ threads κ = 128 := by unfold threads; split <;> simp
    dsimp only at hu ⊢; omega

theorem peers : (S.prog.env t).peers full = 32 := by rw [Env.peers, Env.mates, H.lanes t]; decide +kernel

/-- Word `c` of rank `q`, as thread `t` sees it. -/
theorem word_bytes {q c : Nat} (hq : q < 8) (hc : c < 32) :
    (S.prog.env t).bytes (.sp .global) 4 4 (H.C.words (t.1 % 8) q + (128 * c + 4)) = some (word t.1 q c) := by
  have a := H.hc.slots; have d := (H.hc.aligned.1 (t.1 % 8) q).2
  have e := H.elems t (k := 4) (m := 1) (off := 128 * c + 4) (H.maps_word hq) (by decide) (by omega) (by omega)
  rw [Env.elems_one] at e
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  rw [hx]; simpa [word] using e

end Host

/-- What a sum's thread keeps in registers from the start, and past its first wait; and in its rounds. -/
def kept (N g : Nat) : Regs :=
  let r := t.1.val % 8
  [(22, t.2.2.val), (20, t.2.1.val), (19, r), (17, g + 16 * first N r), (12, share N r), (4, 262144), (3, 32), (2, 512)]
def later (N g : Nat) : Regs := (40, 32) :: (34, 262144 + 8 * (t.1.val % 8)) :: kept t N g
def looping (N g : Nat) : Regs := (43, 49152) :: (41, 16384) :: later t N g
def telling (N g : Nat) : Regs := (120, 1) :: (112, H.C.words (t.1 % 8) (t.1 % 8)) :: later t N g

variable {n m lo N g : Nat} {s' : Script (Option Nat × Loc)}

section
variable {t} (hs : t.1.val % 24 / 8 = 1)
include hs H

theorem Host.sum_line : OfText (S.prog.env t) text.line 169 0 := H.sum_text t (by rw [H.decoded, ite_eq_left hs])

theorem Host.sum_load {pc d off X a : Nat} {b : Regs} {p : Src Nat} {s : Script (Option Nat × Loc)} (live : Nat.blt pc 169 = true) (hc : text.line pc = (none, Instr.ld .weak (.sp .param) 8 [d] p))
    (ha : opd 0 b p = some (262144 + off)) (ho : off ∈ 8 :: 160 :: (List.range 8).map (24 + 8 * ·)) (hX : (S.launches[t.1].ℓ.arg 0).field off 8 = X)
    (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (hy : ∀ o, s o = (a, arg t.1 (Host.pname t 0) 8 off (.num X)) :: s' o)
    (cont : Walk t n (pc + 1) m ((d, X) :: b) (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  obtain ⟨p, hp, hb, hz, el⟩ := sum_params
  have hq : S.launches[t.1].d.params[0]? = some p := by rw [H.decoded, ite_eq_left hs]; exact hp
  have := el off ho
  exact load (H.sum_line hs) live hc (by rw [hb]; exact ha) hq (by rw [hz]; simp at ho; omega) (Host.param t hq (by rw [H.decoded, ite_eq_left hs]; exact this)) hX hl hg hy cont

/-- The address of rank `q`'s words, loaded from the parameter; and that of one of them. -/
theorem Host.asks {pc d q a z : Nat} {b : Regs} {p : Src Nat} {s : Script (Option Nat × Loc)} (hq : q < 8) (live : Nat.blt pc 169 = true) (hc : text.line pc = (none, Instr.ld .weak (.sp .param) 8 [d] p))
    (ha : opd 0 b p = some (262144 + (24 + 8 * q))) (live' : Nat.blt (pc + 1) 169 = true) (hc' : text.line (pc + 1) = (none, .alu (.add 64) (d + 1) [.reg d, .imm z])) (hz : z = 4 ∨ z = 132)
    (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (hy : ∀ o, s o = (a, H.ask t q) :: s' o)
    (cont : Walk t n (pc + 2) m ((d + 1, H.C.words (t.1 % 8) q + z) :: (d, H.C.words (t.1 % 8) q) :: b) (a + 1) s') : Walk t (n + 2) pc m b lo s := by
  have hw := H.words_lt t hq; have sl := H.hc.slots
  refine H.sum_load hs (off := 24 + 8 * q) live hc ha (.tail _ (.tail _ (List.mem_map.2 ⟨_, List.mem_range.2 hq, rfl⟩)))
    (((H.launch t.1).2.resolve_right (by simp [hs])).2.2.words _ hq) hl hg hy ?_
  exact Go.alu (H.sum_line hs) live' hc' (ns := [H.C.words (t.1 % 8) q, z]) (by simp [vals, opd]) rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) cont

omit hs in
theorem Host.word_at {q z r : Nat} {b : Regs} (hq : q < 8) (hz : z ≤ 132) (hb : b.lookup r = some (H.C.words (t.1 % 8) q + z)) : opd 0 b (.disp r 64 0) = some (H.C.words (t.1 % 8) q + z) := by
  have hw := H.words_lt t hq; have sl := H.hc.slots
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp hb (by omega), Nat.add_zero]

omit hs H in
theorem slot_opd {b : Regs} {r q : Nat} (hq : q < 8) (hb : b.lookup r = some (262144 + 8 * q)) :
    opd 0 b (.disp r 64 24) = some (262144 + (24 + 8 * q)) := by
  rw [show (24 : Int) = ((24 : Nat) : Int) from rfl, disp hb (by omega)]; congr 1; omega

omit hs H in
theorem slot_ptr {q : Nat} (hq : q < 8) : AluOp.apply (.add 64) [262144, q * 8] = 262144 + 8 * q :=
  (a_add _ _).trans (by omega)

omit hs H in
theorem lane_cmp {u r : Nat} (hu : u < 512) (hr : r < 8) : AluOp.apply (.setp .ne 32 false) [u, r] = ind (¬u = r) := by
  rw [a_ne, Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)]

/-- **The first wait**, to the barrier. -/
theorem Host.enter_walk (hl : lo ≤ 20) (cont : ∀ lo ≤ 339, Walk t n 37 m ((34, 262144 + 8 * (t.1.val % 8)) :: kept t N g) lo s') :
    Walk t (n + 18) 19 m ((21, ind (¬t.2.1.val = 0)) :: kept t N g) lo fun o => H.enter t o ++ s' o := by
  have h := H.sum_line hs
  have hu := H.tid_lt t
  simp only [Host.threads, hs, ite_true] at hu
  have r8 : t.1.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have mid : ∀ lo ≤ 30, Walk t (n + 7) 30 m (kept t N g) lo fun o => (if t.2.2.val = t.1.val % 8 then [(30, H.ask t (t.1.val % 8)), (31, look t.1 (t.1.val % 8) 0 7 (o 31))] else []) ++ s' o := fun lo hl => by
    refine Go.alu h rfl rfl rfl rfl rfl (lane_cmp hu r8) ?_
    refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
    refine Go.alu h rfl rfl rfl rfl rfl (slot_ptr r8) ?_
    refine Go.bra (r := 32) h rfl rfl rfl (fun x => ?_) fun x => ?_
    · simp only [ind_ne.1 x, ite_false, List.nil_append]
      exact Go.mono (Go.sel (b' := (34, 262144 + 8 * (t.1.val % 8)) :: kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)
    · simp only [not_not.1 (mt ind_ne.2 (not_not.2 x)), ite_true]
      refine H.asks hs (n := n + 1) (a := 30) (s' := fun o => (31, look t.1 (t.1.val % 8) 0 7 (o 31)) :: s' o) r8 rfl rfl (slot_opd r8 rfl) rfl rfl (.inl rfl) hl (.inl (by omega)) (fun o => rfl) ?_
      refine looks (a := 31) (c := 0) h rfl rfl (H.word_at (z := 4) r8 (by omega) rfl) rfl (by simp [Src.reg?]) (by omega) (by omega) (H.word_bytes t (c := 0) r8 (by omega)) (by omega) (.inl (by omega)) (fun o => rfl) fun _ _ => ?_
      exact Go.sel (b' := (34, 262144 + 8 * (t.1.val % 8)) :: kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))
  have cut : ∀ o, H.enter t o ++ s' o = (if t.2.1.val = 0 ∧ t.2.2.val < 8 ∧ t.2.2.val ≠ t.1.val % 8 then [(20, H.ask t t.2.2), (21, add t.1 t.2.2 0 .release 1 (o 21))] else []) ++
      ((if t.2.2.val = t.1.val % 8 then [(30, H.ask t (t.1.val % 8)), (31, look t.1 (t.1.val % 8) 0 7 (o 31))] else []) ++ s' o) := fun o => List.append_assoc _ _ _
  simp only [cut]
  refine Go.alu h rfl rfl rfl rfl rfl (w := ind (7 < t.2.2.val)) ((a_gtu _ _).trans (by rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)])) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ind_or ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := ind (t.2.2.val = t.1.val % 8)) ((a_eq _ _).trans (by rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)])) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ind_or ?_
  refine Go.bra (r := 26) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have x := ind_ne.1 x
    simp only [show ¬(t.2.1.val = 0 ∧ t.2.2.val < 8 ∧ t.2.2.val ≠ t.1.val % 8) by omega, ite_false, List.nil_append]
    exact Go.mono (Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (mid _ (by omega))) (by omega)
  have x := mt ind_ne.2 (not_not.2 x)
  have u8 : t.2.2.val < 8 := by omega
  simp only [ite_eq_left (show t.2.1.val = 0 ∧ t.2.2.val < 8 ∧ t.2.2.val ≠ t.1.val % 8 by omega)]
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (slot_ptr u8) ?_
  refine H.asks hs (a := 20) (s' := fun o => (21, add t.1 t.2.2 0 .release 1 (o 21)) :: ((if t.2.2.val = t.1.val % 8 then [(30, H.ask t (t.1.val % 8)), (31, look t.1 (t.1.val % 8) 0 7 (o 31))] else []) ++ s' o))
    u8 rfl rfl (slot_opd u8 rfl) rfl rfl (.inl rfl) hl (.inl (by omega)) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine adds (a := 21) (c := 0) h rfl rfl (H.word_at (z := 4) u8 (by omega) rfl) rfl (by omega) (H.word_bytes t (c := 0) u8 (by omega)) (by omega) (.inl (by omega)) (fun o => rfl) ?_
  exact Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (mid _ (by omega))

/-! ### The rounds -/

omit hs in
/-- Another trip begins where its place is in the share. -/
theorem Host.trip_lt {i : Nat} : Host.number t + 16384 * i < AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8) ↔ i < H.rounds t := by
  unfold Host.rounds AllReduceSglOneFence.rounds Host.share; omega

omit hs in
theorem Host.share_lt : first (H.size t.1 / 16) (t.1.val % 8) + AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8) ≤ H.size t.1 / 16 ∧ H.size t.1 / 16 ≤ 2 ^ 23 ∧ H.size t.1 ≤ H.C.room ∧ H.C.group (t.1 % 8) + H.C.room < 2 ^ 64 := by
  have sz := H.size_ok t.1
  exact ⟨first_share (by omega), by omega, sz.2.2.1, H.group_lt t⟩

/-- A trip's place, from its number in the share. -/
theorem Host.trip_load {i pc r x d a : Nat} {b : Regs} {s : Script (Option Nat × Loc)} {R : Answer → Script (Option Nat × Loc)} (hi : i < H.rounds t) (live : Nat.blt (pc + 3) 169 = true)
    (l0 : text.line pc = (none, .alu (.mulWide 32 false) x [.reg r, .imm 16])) (l1 : text.line (pc + 1) = (none, .alu (.add 64) (x + 1) [.reg 17, .reg x]))
    (l2 : text.line (pc + 2) = (none, .multimem 2 8 (.disp (x + 1) 64 0) (.ldReduce .weak (.sum Float.bf16 Float.f32) (d + 4)))) (l3 : text.line (pc + 3) = (none, .unpack 32 [d, d + 1, d + 2, d + 3] (.reg (d + 4))))
    (hr : b.lookup r = some (Host.number t + 16384 * i)) (hb : b.lookup 17 = some (H.C.group (t.1 % 8) + 16 * first (H.size t.1 / 16) (t.1.val % 8))) (hx : x ≠ 17) (hl : lo ≤ a)
    (hy : ∀ o, s o = (a, gather t.1 (H.tile t i) (o a)) :: R (o a) o)
    (cont : ∀ w, Walk t n (pc + 4) m ((d + 3, bits (sums w) 96 32) :: (d + 2, bits (sums w) 64 32) :: (d + 1, bits (sums w) 32 32) :: (d, bits (sums w) 0 32) :: (d + 4, sums w) :: (x + 1, H.C.group (t.1 % 8) + H.tile t i) :: (x, (Host.number t + 16384 * i) * 16) :: b) (a + 1) (R w)) :
    Walk t (n + 4) pc m b lo s := by
  have h := H.sum_line hs
  have live := Nat.blt_eq.mp live
  have hi := H.trip_lt.2 hi
  obtain ⟨b1, b2, b3, b4⟩ := H.share_lt (t := t)
  have ht : H.tile t i = 16 * first (H.size t.1 / 16) (t.1.val % 8) + 16 * (Host.number t + 16384 * i) := by unfold Host.tile; omega
  refine Go.alu h (Nat.blt_eq.mpr (by omega)) l0 (ns := [Host.number t + 16384 * i, 16]) (by simp [vals, opd, hr]) rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h (Nat.blt_eq.mpr (by omega)) l1 (ns := [H.C.group (t.1 % 8) + 16 * first (H.size t.1 / 16) (t.1.val % 8), (Host.number t + 16384 * i) * 16]) (by simp [vals, opd, other hx.symm, hb]) rfl rfl
    ((a_add _ _).trans (show _ = H.C.group (t.1 % 8) + H.tile t i by rw [Nat.mod_eq_of_lt (by omega)]; omega)) ?_
  refine gathers (a := a) H h (Nat.blt_eq.mpr (by omega)) l2 (by rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp (v := H.C.group (t.1 % 8) + H.tile t i) (by simp) (by omega)]; rfl) (by have := H.hc.aligned.2.1 (t.1 % 8); omega) (by omega) hl hy fun w => ?_
  exact unpack4 h (Nat.blt_eq.mpr (by omega)) l3 (by simp [opd]) (cont w)

theorem Host.trip_store {i pc r p d a X : Nat} {b : Regs} {s : Script (Option Nat × Loc)} (hi : i < H.rounds t) (live : Nat.blt (pc + 4) 169 = true)
    (l0 : text.line pc = (none, .alu .mov r [.reg d])) (l1 : text.line (pc + 1) = (none, .alu (.pack 32) r [.reg r, .reg (d + 1)])) (l2 : text.line (pc + 2) = (none, .alu (.pack 64) r [.reg r, .reg (d + 2)]))
    (l3 : text.line (pc + 3) = (none, .alu (.pack 96) r [.reg r, .reg (d + 3)])) (l4 : text.line (pc + 4) = (none, .multimem 4 4 (.disp p 64 0) (.st .weak (.reg r))))
    (hX : X < 2 ^ 128) (h0 : b.lookup d = some (bits X 0 32)) (h1 : b.lookup (d + 1) = some (bits X 32 32)) (h2 : b.lookup (d + 2) = some (bits X 64 32)) (h3 : b.lookup (d + 3) = some (bits X 96 32))
    (hp : b.lookup p = some (H.C.group (t.1 % 8) + H.tile t i)) (hr : d + 3 < r ∧ p < r) (hl : lo ≤ a) (ha : 400 ≤ a ∧ a % 2 = 1)
    (hy : ∀ o, s o = (a, scatter t.1 (H.tile t i) X) :: s' o)
    (cont : Walk t n (pc + 5) m ((r, X) :: (r, cat 64 (bits X 64 32) (cat 32 (bits X 32 32) (bits X 0 32))) :: (r, cat 32 (bits X 32 32) (bits X 0 32)) :: (r, bits X 0 32) :: b) (a + 1) s') : Walk t (n + 5) pc m b lo s := by
  have h := H.sum_line hs
  have live := Nat.blt_eq.mp live
  have hi := H.trip_lt.2 hi
  obtain ⟨b1, b2, b3, b4⟩ := H.share_lt (t := t)
  have ht : H.tile t i = 16 * first (H.size t.1 / 16) (t.1.val % 8) + 16 * (Host.number t + 16384 * i) := by unfold Host.tile; omega
  have n1 : d + 1 ≠ r := by omega
  have n2 : d + 2 ≠ r := by omega
  have n3 : d + 3 ≠ r := by omega
  have np : p ≠ r := by omega
  refine Go.alu h (Nat.blt_eq.mpr (by omega)) l0 (ns := [bits X 0 32]) (by simp [vals, opd, h0]) rfl rfl (a_mov _) ?_
  refine Go.alu h (Nat.blt_eq.mpr (by omega)) l1 (w := cat 32 (bits X 32 32) (bits X 0 32)) (ns := [bits X 0 32, bits X 32 32]) (by simp [vals, opd, other n1, h1]) rfl rfl rfl ?_
  refine Go.alu h (Nat.blt_eq.mpr (by omega)) l2 (w := cat 64 (bits X 64 32) (cat 32 (bits X 32 32) (bits X 0 32))) (ns := [cat 32 (bits X 32 32) (bits X 0 32), bits X 64 32]) (by simp [vals, opd, other n2, h2]) rfl rfl rfl ?_
  refine Go.alu h (Nat.blt_eq.mpr (by omega)) l3 (ns := [cat 64 (bits X 64 32) (cat 32 (bits X 32 32) (bits X 0 32)), bits X 96 32]) (by simp [vals, opd, other n3, h3]) rfl rfl (unpacked hX) ?_
  exact scatters (a := a) (X := X) H h (Nat.blt_eq.mpr (by omega)) l4 (by rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp (v := H.C.group (t.1 % 8) + H.tile t i) (by simp [other np, hp]) (by omega)]; rfl) (by simp)
    (by have := H.hc.aligned.2.1 (t.1 % 8); omega) (by omega) hl (.inr (.inr ha.2)) hy cont

omit hs in
/-- The number of a later trip's place in the share. -/
theorem Host.next {i j : Nat} (hi : i < H.rounds t) (hj : j ≤ 4) : AluOp.apply (.add 32) [Host.number t + 16384 * i, 16384 * j] = Host.number t + 16384 * (i + j) ∧
    AluOp.apply (.add 32) [16384 * j, Host.number t + 16384 * i] = Host.number t + 16384 * (i + j) := by
  have hi := H.trip_lt.2 hi
  obtain ⟨b1, b2, b3, b4⟩ := H.share_lt (t := t)
  exact ⟨(a_add _ _).trans (by omega), (a_add _ _).trans (by omega)⟩

/-- Whether trip `i` is one. -/
theorem Host.more {i : Nat} (hi : i ≤ H.rounds t + 4) : AluOp.apply (.setp .lt 32 false) [Host.number t + 16384 * i, AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8)] = ind (i < H.rounds t) ∧
    AluOp.apply (.setp .ge 32 false) [Host.number t + 16384 * i, AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8)] = ind (H.rounds t ≤ i) := by
  have e := H.trip_lt (t := t) (i := i)
  have hr := H.rounds_le t
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  have hn : Host.number t = t.2.1.val * 512 + t.2.2.val := by simp [Host.number, Host.threads, hs]
  obtain ⟨b1, b2, b3, b4⟩ := H.share_lt (t := t)
  rw [a_ltu, a_geu, Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)]
  exact ⟨ind_congr e, ind_congr (by omega)⟩

/-- Four trips at a time. -/
theorem Host.fours : ∀ j {i lo n}, i + (j + 1) = H.rounds t / 4 → lo ≤ 400 + 64 * i → (∀ lo ≤ 400 + 64 * (H.rounds t / 4), Walk t n 89 m ((42, Host.number t + 16384 * (4 * (H.rounds t / 4))) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo s') →
    Walk t (n + 43 * (j + 1)) 46 m ((42, Host.number t + 16384 * (4 * i)) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo
      fun o => (List.range' i (j + 1)).flatMap (fun i => H.batch t (4 * i) 4 o) ++ s' o := by
  intro j i lo n hi hl cont
  have h := H.sum_line hs
  let G := fun k (o : Nat → Answer) => (400 + 16 * (4 * i) + 2 * k, gather t.1 (H.tile t (4 * i + k)) (o (400 + 16 * (4 * i) + 2 * k)))
  let P := fun k w => (409 + 16 * (4 * i) + 2 * k, scatter t.1 (H.tile t (4 * i + k)) (sums w))
  let a := fun k => 400 + 16 * (4 * i) + 2 * k
  let rest : Script (Option Nat × Loc) := fun o => (List.range' (i + 1) j).flatMap (fun i => H.batch t (4 * i) 4 o) ++ s' o
  have cut : ∀ o, (List.range' i (j + 1)).flatMap (fun i => H.batch t (4 * i) 4 o) ++ s' o = G 0 o :: G 1 o :: G 2 o :: G 3 o :: P 0 (o (a 0)) :: P 1 (o (a 1)) :: P 2 (o (a 2)) :: P 3 (o (a 3)) :: rest o := fun o => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]; rfl
  have lt : ∀ w, sums w < 2 ^ 128 := fun w => Nat.mod_lt _ (by decide)
  refine Go.mono (n := n + 43 * j + 43) ?_ (by omega)
  refine H.trip_load hs (i := 4 * i + 0) (a := a 0) (R := fun w0 o => G 1 o :: G 2 o :: G 3 o :: P 0 w0 :: P 1 (o (a 1)) :: P 2 (o (a 2)) :: P 3 (o (a 3)) :: rest o)
    (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by simp only [a]; omega) cut fun w0 => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.next (i := 4 * i) (j := 1) (by omega) (by omega)).2 ?_
  refine H.trip_load hs (i := 4 * i + 1) (a := a 1) (R := fun w1 o => G 2 o :: G 3 o :: P 0 w0 :: P 1 w1 :: P 2 (o (a 2)) :: P 3 (o (a 3)) :: rest o)
    (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by simp only [a]; omega) (fun o => rfl) fun w1 => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.next (i := 4 * i + 1) (j := 1) (by omega) (by omega)).1 ?_
  refine H.trip_load hs (i := 4 * i + 2) (a := a 2) (R := fun w2 o => G 3 o :: P 0 w0 :: P 1 w1 :: P 2 w2 :: P 3 (o (a 3)) :: rest o)
    (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by simp only [a]; omega) (fun o => rfl) fun w2 => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.next (i := 4 * i + 2) (j := 1) (by omega) (by omega)).1 ?_
  refine H.trip_load hs (i := 4 * i + 3) (a := a 3) (R := fun w3 o => P 0 w0 :: P 1 w1 :: P 2 w2 :: P 3 w3 :: rest o)
    (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by simp only [a]; omega) (fun o => rfl) fun w3 => ?_
  refine H.trip_store hs (i := 4 * i + 0) (a := 409 + 16 * (4 * i) + 2 * 0) (s' := fun o => P 1 w1 :: P 2 w2 :: P 3 w3 :: rest o) (by omega) rfl rfl rfl rfl rfl rfl (lt w0) rfl rfl rfl rfl rfl (by omega) (by simp only [a]; omega) (by omega) (fun o => rfl) ?_
  refine H.trip_store hs (i := 4 * i + 1) (a := 409 + 16 * (4 * i) + 2 * 1) (s' := fun o => P 2 w2 :: P 3 w3 :: rest o) (by omega) rfl rfl rfl rfl rfl rfl (lt w1) rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (fun o => rfl) ?_
  refine H.trip_store hs (i := 4 * i + 2) (a := 409 + 16 * (4 * i) + 2 * 2) (s' := fun o => P 3 w3 :: rest o) (by omega) rfl rfl rfl rfl rfl rfl (lt w2) rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (fun o => rfl) ?_
  refine H.trip_store hs (i := 4 * i + 3) (a := 409 + 16 * (4 * i) + 2 * 3) (s' := rest) (by omega) rfl rfl rfl rfl rfl rfl (lt w3) rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.next (i := 4 * i + 3) (j := 1) (by omega) (by omega)).1 ?_
  refine Go.sel (b' := (42, Host.number t + 16384 * (4 * (i + 1))) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := Host.number t + 16384 * (4 * (i + 1) + 3)) ((a_add _ _).trans (by have := H.trip_lt.2 (show 4 * i + 3 < H.rounds t by omega); have := H.share_lt (t := t); omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.more hs (by omega)).1 ?_
  refine Go.bra (r := 82) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have x := ind_ne.1 x
    cases j with
    | zero => omega
    | succ j => exact Go.mono (Go.sel (b' := (42, Host.number t + 16384 * (4 * (i + 1))) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (Host.fours j (i := i + 1) (n := n) (by omega) (by omega) cont)) (by omega)
  · have x := mt ind_ne.2 (not_not.2 x)
    obtain rfl : j = 0 := by omega
    rw [show i + 1 = H.rounds t / 4 by omega]
    exact Go.mono (Go.sel (b' := (42, Host.number t + 16384 * (4 * (H.rounds t / 4))) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)
/-- Two trips, if so many are left; then one. -/
theorem Host.rest (hl : lo ≤ 400 + 64 * (H.rounds t / 4)) (cont : ∀ lo ≤ far - 1, Walk t n 125 m (later t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo s') :
    Walk t (n + 36) 89 m ((42, Host.number t + 16384 * (4 * (H.rounds t / 4))) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo
      fun o => ((if 2 ≤ H.rounds t % 4 then [(H.rounds t / 4 * 4, 2)] else []) ++ if H.rounds t % 2 = 1 then [(H.rounds t - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o := by
  have h := H.sum_line hs
  have r64 := H.rounds_le t
  have f : far = 2 ^ 40 := rfl
  have lt : ∀ w, sums w < 2 ^ 128 := fun w => Nat.mod_lt _ (by decide)
  generalize hR : H.rounds t = R at *
  have one : ∀ lo ≤ 400 + 16 * (R / 2 * 2), Walk t (n + 14) 111 m ((42, Host.number t + 16384 * (R / 2 * 2)) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo
      fun o => (if R % 2 = 1 then [(R - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o := fun lo hl => by
    refine Go.alu h rfl rfl rfl rfl rfl ((H.more hs (i := R / 2 * 2) (by omega)).2.trans (by rw [hR])) ?_
    refine Go.bra (r := 101) h rfl rfl rfl (fun x => ?_) fun x => ?_
    · have x := ind_ne.1 x
      simp only [ite_eq_right (show ¬R % 2 = 1 by omega), List.flatMap_nil, List.nil_append]
      exact Go.mono (Go.sel (b' := later t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)
    have x := mt ind_ne.2 (not_not.2 x)
    have e : R / 2 * 2 = R - 1 := by omega
    simp only [ite_eq_left (show R % 2 = 1 by omega), e] at hl ⊢
    refine H.trip_load hs (i := R - 1) (a := 400 + 16 * (R - 1) + 2 * 0) (R := fun w o => (409 + 16 * (R - 1) + 2 * 0, scatter t.1 (H.tile t (R - 1)) (sums w)) :: s' o) (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (fun o => rfl) fun w => ?_
    refine H.trip_store hs (i := R - 1) (a := 409 + 16 * (R - 1) + 2 * 0) (s' := s') (by omega) rfl rfl rfl rfl rfl rfl (lt w) rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (fun o => rfl) ?_
    refine Go.alu h rfl rfl rfl rfl rfl (H.next (i := R - 1) (j := 1) (by omega) (by omega)).1 ?_
    refine Go.alu h rfl rfl rfl rfl rfl (H.more hs (i := R - 1 + 1) (by omega)).1 ?_
    refine Go.past (r := 110) h rfl rfl rfl (ind_zero (by omega)) ?_
    exact Go.sel (b' := later t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))
  simp only [List.flatMap_append, List.append_assoc]
  refine Go.alu h rfl rfl rfl rfl rfl (w := Host.number t + 16384 * (4 * (R / 4) + 1)) ?_ ?_
  · have hu := H.tid_lt t; have hc := H.cta_lt t
    simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
    have hn : Host.number t = t.2.1.val * 512 + t.2.2.val := by simp [Host.number, Host.threads, hs]
    exact (a_add _ _).trans (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl ((H.more hs (i := 4 * (R / 4) + 1) (by omega)).2.trans (by rw [hR])) ?_
  refine Go.bra (r := 84) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have x := ind_ne.1 x
    simp only [ite_eq_right (show ¬2 ≤ R % 4 by omega), List.flatMap_nil, List.nil_append]
    exact Go.mono (Go.sel (b' := (42, Host.number t + 16384 * (R / 2 * 2)) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨congrArg some (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (one _ (by omega))) (by omega)
  have x := mt ind_ne.2 (not_not.2 x)
  simp only [ite_eq_left (show 2 ≤ R % 4 by omega), show R / 4 * 4 = 4 * (R / 4) by omega]
  let i := 4 * (R / 4)
  refine H.trip_load hs (i := i) (a := 400 + 16 * i + 2 * 0) (R := fun w0 o => (400 + 16 * i + 2 * 1, gather t.1 (H.tile t (i + 1)) (o (400 + 16 * i + 2 * 1))) :: (409 + 16 * i + 2 * 0, scatter t.1 (H.tile t i) (sums w0)) ::
      (409 + 16 * i + 2 * 1, scatter t.1 (H.tile t (i + 1)) (sums (o (400 + 16 * i + 2 * 1)))) :: ((if R % 2 = 1 then [(R - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o))
    (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (fun o => rfl) fun w0 => ?_
  refine H.trip_load hs (i := i + 1) (a := 400 + 16 * i + 2 * 1) (R := fun w1 o => (409 + 16 * i + 2 * 0, scatter t.1 (H.tile t i) (sums w0)) ::
      (409 + 16 * i + 2 * 1, scatter t.1 (H.tile t (i + 1)) (sums w1)) :: ((if R % 2 = 1 then [(R - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o))
    (by omega) rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (fun o => rfl) fun w1 => ?_
  refine H.trip_store hs (i := i) (a := 409 + 16 * i + 2 * 0) (s' := fun o => (409 + 16 * i + 2 * 1, scatter t.1 (H.tile t (i + 1)) (sums w1)) :: ((if R % 2 = 1 then [(R - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o))
    (by omega) rfl rfl rfl rfl rfl rfl (lt w0) rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (fun o => rfl) ?_
  refine H.trip_store hs (i := i + 1) (a := 409 + 16 * i + 2 * 1) (s' := fun o => (if R % 2 = 1 then [(R - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o)
    (by omega) rfl rfl rfl rfl rfl rfl (lt w1) rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.next (i := i + 1) (j := 1) (by omega) (by omega)).1 ?_
  exact Go.sel (b' := (42, Host.number t + 16384 * (R / 2 * 2)) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨congrArg some (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (one _ (by omega))

/-- **The rounds**, from the barrier before them to the one after. -/
theorem Host.rounds_walk (hl : lo ≤ 400) (cont : ∀ lo ≤ far - 1, Walk t n 125 m (later t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo s') :
    Walk t (n + 43 * 16 + 44) 38 m ((34, 262144 + 8 * (t.1.val % 8)) :: kept t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo fun o => (groups (H.rounds t)).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o := by
  have h := H.sum_line hs
  have r64 := H.rounds_le t
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  have hn : Host.number t = t.2.1.val * 512 + t.2.2.val := by simp [Host.number, Host.threads, hs]
  have cut : ∀ o, (groups (H.rounds t)).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o = (List.range (H.rounds t / 4)).flatMap (fun i => H.batch t (4 * i) 4 o) ++
      (((if 2 ≤ H.rounds t % 4 then [(H.rounds t / 4 * 4, 2)] else []) ++ if H.rounds t % 2 = 1 then [(H.rounds t - 1, 1)] else []).flatMap (fun p : Nat × Nat => H.batch t p.1 p.2 o) ++ s' o) := fun o => by
    rw [groups, List.flatMap_append, List.flatMap_map, List.append_assoc]
  simp only [cut]
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := Host.number t + 16384 * (4 * 0)) ((a_mad _ _ _).trans (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := (42, Host.number t + 16384 * (4 * 0)) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := Host.number t + 16384 * 3) ((a_add _ _).trans (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (H.more hs (by omega)).2 ?_
  refine Go.bra (r := 45) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have z : H.rounds t / 4 = 0 := by have := ind_ne.1 x; omega
    simp only [show List.range (H.rounds t / 4) = [] by rw [z]; rfl, List.flatMap_nil, List.nil_append]
    refine Go.mono (Go.sel (b' := (42, Host.number t + 16384 * (4 * (H.rounds t / 4))) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨by rw [z]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (H.rest hs (n := n) (by omega) cont)) (by omega)
  · have x := mt ind_ne.2 (not_not.2 x)
    obtain ⟨j, hj⟩ : ∃ j, 0 + (j + 1) = H.rounds t / 4 := ⟨H.rounds t / 4 - 1, by omega⟩
    have w := H.fours hs j (n := n + 36) (lo := lo) hj (by omega) fun lo hl => H.rest hs (n := n) hl cont
    rw [Nat.zero_add] at hj
    rw [hj, ← List.range_eq_range'] at w
    exact Go.mono (Go.sel (b' := (42, Host.number t + 16384 * (4 * 0)) :: looping t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ w) (by omega)

/-! ### The second wait -/

omit H hs in
theorem tell_text : ∀ q < 8, 0 < q → text.line (139 + 3 * q) = (none, Instr.ld .weak (.sp .param) 8 [119 + 2 * q] (.disp 4 64 ((24 + 8 * q : Nat) : Int))) ∧
    text.line (139 + 3 * q + 1) = (none, .alu (.add 64) (119 + 2 * q + 1) [.reg (119 + 2 * q), .imm 4]) ∧
    text.line (139 + 3 * q + 2) = (none, .red (.strong (.relaxed, .relaxed) .sys) (.sp .global) 4 1 (.alu (.add 32)) (.disp (119 + 2 * q + 1) 64 0) [.reg 120]) := by
  intro q hq pos
  interval_cases q <;> exact ⟨rfl, rfl, rfl⟩

theorem Host.tells : ∀ j {q lo n}, q + j = 8 → 0 < q → lo ≤ far + 20 + 2 * q → (∀ lo ≤ far + 36, Walk t n 163 m (telling H t N g) lo s') →
    Walk t (n + 3 * j) (139 + 3 * q) m (telling H t N g) lo fun o => (List.range' q j).flatMap (fun q => [(far + 20 + 2 * q, H.ask t q), (far + 21 + 2 * q, add t.1 q 0 .relaxed 1 (o (far + 21 + 2 * q)))]) ++ s' o := by
  intro j
  induction j with
  | zero => intro q lo n e _ hl cont; obtain rfl : q = 8 := (by omega); exact cont lo hl
  | succ j ih =>
    intro q lo n e pos hl cont
    have h := H.sum_line hs
    have q8 : q < 8 := by omega
    have f : far = 2 ^ 40 := rfl
    obtain ⟨l0, l1, l2⟩ := tell_text q q8 pos
    have live : ∀ i ≤ 2, Nat.blt (139 + 3 * q + i) 169 = true := fun i hi => Nat.blt_eq.mpr (by omega)
    refine Go.mono (n := n + 3 * j + 1 + 2) ?_ (by omega)
    refine H.asks hs (a := far + 20 + 2 * q) (s' := fun o => (far + 21 + 2 * q, add t.1 q 0 .relaxed 1 (o (far + 21 + 2 * q))) :: ((List.range' (q + 1) j).flatMap (fun q => [(far + 20 + 2 * q, H.ask t q), (far + 21 + 2 * q, add t.1 q 0 .relaxed 1 (o (far + 21 + 2 * q)))]) ++ s' o))
      q8 (live 0 (by omega)) l0 (disp rfl (by omega)) (live 1 (by omega)) l1 (.inl rfl) hl (.inr (.inl (by omega))) (fun o => by rw [List.range'_succ, List.flatMap_cons, List.append_assoc]; rfl) ?_
    refine adds (a := far + 21 + 2 * q) (c := 0) h (live 2 (by omega)) l2 (H.word_at (z := 4) q8 (by omega) (by simp)) (by interval_cases q <;> rfl) (by omega) (H.word_bytes t (c := 0) q8 (by omega)) (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
    exact Go.sel (b' := telling H t N g) (by interval_cases q <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) (ih (q := q + 1) (n := n) (by omega) (by omega) (by omega) cont)

/-- **The second wait**, to the end of the text. -/
theorem Host.leave_walk (hl : lo ≤ far + 10) :
    Walk t (n + 43) 128 m ((111, ind (¬t.2.2.val = t.1.val % 8)) :: later t N g) lo fun o => H.leave t o ++ [(far + 339, one .exit)] := by
  have h := H.sum_line hs
  have hc := H.block_lt t hs
  have r8 : t.1.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have f : far = 2 ^ 40 := rfl
  have out : ∀ {n lo b}, lo ≤ far + 339 → Walk t (n + 2) 167 m b lo fun _ => [(far + 339, one .exit)] := fun hl => exits h rfl rfl hl (.inr (.inl (by omega))) fun _ => rfl
  unfold Host.leave
  refine Go.bra (r := 111) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · simp only [ite_eq_right (ind_ne.1 x), List.nil_append]
    exact (out (n := 0) (by omega)).mono (by omega)
  simp only [ite_eq_left (not_not.1 (mt ind_ne.2 (not_not.2 x))), List.cons_append]
  have w1 : ∀ {b : Regs}, b.lookup 113 = some (H.C.words (t.1 % 8) (t.1 % 8) + 132) → opd 0 b (.disp 113 64 0) = some (H.C.words (t.1 % 8) (t.1 % 8) + 132) := H.word_at r8 (by omega)
  have b1 := H.word_bytes t (c := 1) r8 (by omega)
  have b0 := H.word_bytes t (c := 0) r8 (by omega)
  refine H.asks hs (a := far + 10) (s' := fun o => (far + 11, add t.1 (t.1.val % 8) 1 .release 1 (o (far + 11))) :: ((if t.2.1.val = 0 then _ else []) ++ [(far + 339, one .exit)]))
    r8 rfl rfl (slot_opd r8 rfl) rfl rfl (.inr rfl) hl (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine adds (a := far + 11) (c := 1) h rfl rfl (w1 rfl) rfl (by omega) b1 (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := ind (¬t.2.1.val = 0)) ((a_ne _ _).trans (by rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)]; rfl)) ?_
  refine Go.bra (r := 114) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · simp only [ite_eq_right (ind_ne.1 x), List.nil_append]
    exact (out (n := 0) (by omega)).mono (by omega)
  simp only [ite_eq_left (not_not.1 (mt ind_ne.2 (not_not.2 x))), List.cons_append, List.append_assoc, List.nil_append]
  refine looks (a := far + 12) (c := 1) (θ := 32) h rfl rfl (w1 rfl) rfl (by simp [Src.reg?]) (by omega) (by omega) b1 (by omega) (.inr (.inl (by omega))) (fun o => rfl) fun _ _ => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := 4294967264) rfl ?_
  refine adds (a := far + 13) (c := 1) h rfl rfl (w1 rfl) rfl (by omega) b1 (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine say (a := far + 14) h rfl rfl (fun _ _ _ => rfl) (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  let last : Script (Option Nat × Loc) := fun o => (far + 40, look t.1 (t.1.val % 8) 0 15 (o (far + 40))) :: (far + 41, add t.1 (t.1.val % 8) 0 .relaxed 4294967281 (o (far + 41))) :: [(far + 339, one .exit)]
  refine H.asks hs (q := 0) (a := far + 20) (s' := fun o => (far + 21, add t.1 0 0 .relaxed 1 (o (far + 21))) :: ((List.range' 1 7).flatMap (fun q => [(far + 20 + 2 * q, H.ask t q), (far + 21 + 2 * q, add t.1 q 0 .relaxed 1 (o (far + 21 + 2 * q)))]) ++ last o))
    (by omega) rfl rfl (slot_opd (q := 0) (by omega) rfl) rfl rfl (.inl rfl) (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine adds (a := far + 21) (q := 0) (c := 0) h rfl rfl (H.word_at (z := 4) (by omega) (by omega) rfl) rfl (by omega) (H.word_bytes t (c := 0) (by omega) (by omega)) (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine Go.mono (n := n + 6 + 3 * 7) ?_ (by omega)
  refine Go.sel (b' := telling H t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (H.tells hs 7 (q := 1) (n := n + 6) rfl (by omega) (by omega) fun lo hl => ?_)
  have hw := H.words_lt t r8; have sl := H.hc.slots
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  have w0 : ∀ {b : Regs}, b.lookup 135 = some (H.C.words (t.1 % 8) (t.1 % 8) + 4) → opd 0 b (.disp 135 64 0) = some (H.C.words (t.1 % 8) (t.1 % 8) + 4) := H.word_at r8 (by omega)
  refine looks (a := far + 40) (c := 0) (θ := 15) h rfl rfl (w0 rfl) rfl (by simp [Src.reg?]) (by omega) (by omega) b0 (by omega) (.inr (.inl (by omega))) (fun o => rfl) fun _ _ => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  exact adds (a := far + 41) (c := 0) h rfl rfl (w0 rfl) rfl (by omega) b0 (by omega) (.inr (.inl (by omega))) (fun o => rfl) (out (by omega))

/-- **A sum's text**, from its first line to its end. -/
theorem Host.sum_walk (hl : lo ≤ 2) : Walk t 1000 0 0 (entry t) lo fun o => (H.sumActs t o).drop (begin t).length := by
  have h := H.sum_line hs
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  have sz := H.size_ok t.1
  have hg := H.group_lt t
  have fs := first_share (N := H.size t.1 / 16) (r := t.1.val % 8) (by omega)
  have sum := ((H.launch t.1).2.resolve_right (by simp [hs])).2.2
  have f : far = 2 ^ 40 := rfl
  have cnt : (S.prog.env t).barCount 0 true = some 512 := by simp [Env.barCount, H.ctaSize t hs]
  have two : (S.launches[t.1].ℓ.arg 0).field 8 8 = H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8) := by
    obtain ⟨a, b⟩ := sum.shape
    rw [← a, ← b]; simp only [Nat.field]; norm_num; omega
  simp only [Host.sumActs, List.drop_left, Host.entry, hs, ite_true]
  refine Go.mono (n := (48 + 43 * 16 + 44 + 1) + 18 + 19) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine H.sum_load hs (off := 8) (d := 5) (a := 2) rfl rfl rfl (.head _) two hl (.inl (by omega)) (fun o => rfl) ?_
  refine Go.unpack h rfl rfl rfl ?_
  rw [show bits (H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8)) 0 32 = H.size t.1 / 16 by simp only [bits]; omega, show bits (H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8)) 32 32 = t.1.val % 8 by simp only [bits]; omega]
  refine Go.alu h rfl rfl rfl rfl rfl ((a_shr_div (P := 8) rfl).trans (by rw [Nat.mod_eq_of_lt (by omega)])) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := H.size t.1 / 16 % 8) (a_low (k := 3) rfl (by decide)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_ltu _ _).trans (by rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)])) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_sel_ind _ _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8)) ((a_add _ _).trans (Nat.mod_eq_of_lt (by change AllReduceSglOneFence.share _ _ < _; omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_min (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := first (H.size t.1 / 16) (t.1.val % 8)) ((a_mad _ _ _).trans (by rw [Nat.min_comm]; exact Nat.mod_eq_of_lt (by change first _ _ < _; omega))) ?_
  refine H.sum_load hs (off := 160) (d := 15) (a := 3) rfl rfl rfl (.tail _ (.head _)) sum.group (by omega) (.inl (by omega)) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine say (a := 10) h rfl rfl (fun _ _ _ => rfl) (by omega) (.inl (by omega)) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := t.1.val % 8) ((a_shr_div (P := 2 ^ 32) rfl).trans (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := t.1.val % 8) ((a_cvt _).trans (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := ind (¬t.2.1.val = 0)) ((a_ne _ _).trans (by rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)]; rfl)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.sel (b' := (21, ind (¬t.2.1.val = 0)) :: kept t (H.size t.1 / 16) (H.C.group (t.1.val % 8))) ⟨rfl, rfl, rfl, rfl, congrArg some (by omega), rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine H.enter_walk hs (by omega) fun lo hl => ?_
  refine meets (a := 339) h rfl rfl cnt (H.peers t) hl (.inl (by omega)) (fun o => rfl) ?_
  refine H.rounds_walk hs (n := 48) (s' := fun o => (far - 1, letGo (o (far - 1))) :: (far, bar (S.prog.env t) 127 1 (o far)) :: (H.leave t o ++ [(far + 339, one .exit)])) (by omega) fun lo hl => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (lane_cmp hu (Nat.mod_lt _ (by decide))) ?_
  refine act (a := far - 1) (f := letGo) (regs := fun _ => _) (R := fun _ o => (far, bar (S.prog.env t) 127 1 (o far)) :: (H.leave t o ++ [(far + 339, one .exit)]))
    h rfl rfl (fun z hz _ _ => ⟨_, rfl, hz.next⟩) hl (fair (.inr (.inr (by decide)))) (fun o => rfl) fun _ => ?_
  refine meets (a := far) h rfl rfl cnt (H.peers t) (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  exact (H.leave_walk hs (n := 0) (by omega)).mono (by omega)
end

/-! ## A copy -/

section
variable {t} (hs : ¬t.1.val % 24 / 8 = 1)
include H

/-- Where a copy reads and writes. -/
theorem Host.copy_places {off : Nat} (ho : off + 32 ≤ H.size t.1) (al : 32 ∣ off) :
    (S.prog.env t).elems (.sp .global) 8 4 (H.src t.1 + off) = some ((List.range 4).map fun i => mem t.1 (Host.source t) 8 (off + i * 8)) ∧
      (S.prog.env t).elems (.sp .global) 8 4 (H.dst t.1 + off) = some ((List.range 4).map fun i => mem t.1 (Host.target t) 8 (off + i * 8)) := by
  have sz := H.size_ok t.1
  have a1 := (H.hc.aligned.1 (t.1.val % 8) (t.1.val % 8)).1
  have a2 := H.hc.aligned.2.2
  have r8 : t.1.val % 8 < 8 := by omega
  have w := H.elems t (k := 8) (m := 4) (off := off) (H.maps_work r8) (by decide) (by omega) (by omega)
  have x := H.elems t (k := 8) (m := 4) (off := off) H.maps_in (by decide) ((Nat.dvd_add_right (a2 _)).2 al) (by omega)
  have y := H.elems t (k := 8) (m := 4) (off := off) H.maps_out (by decide) ((Nat.dvd_add_right (a2 _)).2 al) (by omega)
  unfold Host.src Host.dst Host.source Host.target
  split
  · exact ⟨x, w⟩
  · exact ⟨w, y⟩

theorem Host.copy_lt : H.src t.1 + H.size t.1 < 2 ^ 64 ∧ H.dst t.1 + H.size t.1 < 2 ^ 64 := by
  have sz := H.size_ok t.1
  have b : ∀ {a m b z}, (maps H.C (t.1 / 24) (t.1 % 8) (H.size t.1))[a]? = some (m, b, z) → b + z < 2 ^ 64 := fun h => by
    obtain ⟨A, hA, e1, e2⟩ := (H.alloc h).1
    rw [← e1, ← e2]; exact (H.admits t.1).below A (List.mem_of_getElem? hA)
  have w := b (H.maps_work (show t.1.val % 8 < 8 by omega)); have x := b H.maps_in; have y := b H.maps_out
  unfold Host.src Host.dst
  split <;> constructor <;> omega

include hs

/-- A copy's parameters. -/
theorem Host.copy_load {j w pc d B X a : Nat} {b : Regs} {s : Script (Option Nat × Loc)} (m' : (j, w, B) ∈ [(0, 8, 262144), (1, 8, 524288), (2, 4, 786432)]) (live : Nat.blt pc 20 = true)
    (hc : copyText.line pc = (none, Instr.ld .weak (.sp .param) w [d] (.imm B))) (hX : (S.launches[t.1].ℓ.arg j).field 0 w = X) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hy : ∀ o, s o = (a, arg t.1 (Host.pname t j) w 0 (.num X)) :: s' o) (cont : Walk t n (pc + 1) m ((d, X) :: b) (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  obtain ⟨p, hp, hb, hz, el⟩ := copy_params j w B m'
  have hq : S.launches[t.1].d.params[j]? = some p := by rw [H.decoded, ite_eq_right hs]; exact hp
  exact load (H.copy_text t (by rw [H.decoded, ite_eq_right hs])) live hc (by rw [hb]; rfl) hq (by omega) (Host.param t hq (by rw [H.decoded, ite_eq_right hs]; exact el)) hX hl hg hy cont

/-- **A copy's text**, from its first line to its end. -/
theorem Host.copy_walk (hl : lo ≤ 2) : Walk t 30 0 0 (entry t) lo fun o => (H.copyActs t o).drop (begin t).length := by
  have h := H.copy_text t (by rw [H.decoded, ite_eq_right hs])
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_false] at hu hc
  have sz := H.size_ok t.1
  have lt := H.copy_lt (t := t)
  have hn : Host.number t = t.2.1.val * 128 + t.2.2.val := by simp [Host.number, Host.threads, hs]
  obtain ⟨g1, g2, g3⟩ := ((H.launch t.1).2.resolve_left (by simp [hs])).2.2.arguments
  have full : ∀ {x w : Nat}, x < 256 ^ w → x.field 0 w = x := fun h => by simp [Nat.field, Nat.mod_eq_of_lt h]
  simp only [Host.copyActs, List.drop_left, Host.entry, hs, ite_false]
  refine Go.mono (n := 10 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine H.copy_load hs (a := 2) (d := 3) (List.mem_cons_self) rfl rfl (by rw [g1]; exact full (by omega)) hl (.inl (by omega)) (fun o => rfl) ?_
  refine H.copy_load hs (a := 3) (d := 4) (j := 1) (.tail _ List.mem_cons_self) rfl rfl (by rw [g2]; exact full (by omega)) (by omega) (.inl (by omega)) (fun o => rfl) ?_
  refine H.copy_load hs (a := 4) (d := 5) (j := 2) (.tail _ (.tail _ List.mem_cons_self)) rfl rfl (by rw [g3]; exact full (by omega)) (by omega) (.inl (by omega)) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := Host.number t) ((a_mad _ _ _).trans (by omega)) ?_
  refine say (a := 10) h rfl rfl (fun _ _ _ => rfl) (by omega) (.inl (by omega)) (fun o => rfl) ?_
  refine act (a := 11) (f := letGo) (regs := fun _ => _) (R := fun _ o => (if Host.number t < H.size t.1 / 32 then [(12, fetch t.1 (Host.source t) (32 * Host.number t) (o 12)), (13, put t.1 (Host.target t) (32 * Host.number t) (o 12))] else []) ++ [(14, one .exit)])
    h rfl rfl (fun z hz _ _ => ⟨_, rfl, hz.next⟩) (by omega) (fair (.inl (by omega))) (fun o => rfl) fun _ => ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_geu _ _) ?_
  refine Go.bra (r := 10) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · rw [ind_ne, Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)] at x
    exact exits (n := 8) (a := 14) h rfl rfl (by omega) (.inl (by omega)) fun o => by simp [show ¬Host.number t < H.size t.1 / 32 by omega]
  have x := mt ind_ne.2 (not_not.2 x)
  rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)] at x
  simp only [show Host.number t < H.size t.1 / 32 by omega, ite_true]
  obtain ⟨e1, e2⟩ := H.copy_places (t := t) (off := 32 * Host.number t) (by omega) (Nat.dvd_mul_right _ _)
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine fetches (a := 12) (R := fun w _ => [(13, put t.1 (Host.target t) (32 * Host.number t) w), (14, one .exit)]) h rfl rfl
    (by rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp (v := H.src t.1 + Host.number t * 32) rfl (by omega)]; congr 1; exact congrArg _ (Nat.mul_comm _ _)) e1 (by omega) (.inl (by omega)) (fun o => rfl) fun w => ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine puts (a := 13) (w := w) h rfl rfl (by rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp (v := H.dst t.1 + Host.number t * 32) rfl (by omega)]; congr 1; exact congrArg _ (Nat.mul_comm _ _)) rfl e2 (by omega) (.inl (by omega)) (fun o => rfl) ?_
  exact exits (n := 1) (a := 14) h rfl rfl (by omega) (.inl (by omega)) fun o => rfl
end

/-! ## From the start -/

theorem Host.begins {M : Nat} (len : S.launches[t.1].d.body.length = M) (split : ∀ o, H.script t o = begin t ++ (H.script t o).drop (begin t).length)
    (walk : ∀ lo ≤ 2, Walk t n 0 0 (entry t) lo fun o => (H.script t o).drop (begin t).length) :
    Sim (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) Fair (Refused t) Fails) (n + 2) (S.prog.env t).start (some (0, H.script t)) := by
  have st := H.at_start t
  have code := H.code t
  by_cases k : t.1.val < 8
  · simp only [k, ite_true] at st
    have e : begin t = [] := by simp [begin, k]
    have w := walk 0 (by omega)
    simp only [e, List.length_nil, List.drop_zero] at w
    exact (w _ st).mono (by omega)
  · simp only [k, ite_false, len] at st code
    have cl : (S.prog.env t).code.length = M + 2 := by rw [code, List.length_append, len]; rfl
    let line := fun i : Nat => ((S.prog.env t).code[i]?).getD (none, .exit)
    have h : OfText (S.prog.env t) line (M + 2) 0 := by
      refine ⟨fun {i} hi => ?_, H.window t⟩
      have lt : i < (S.prog.env t).code.length := by rw [cl]; exact Nat.blt_eq.mp hi
      change _ = some (((S.prog.env t).code[i]?).getD _)
      rw [List.getElem?_eq_getElem lt]; rfl
    have wait : line M = (none, .asyncWait .start) := by
      change ((S.prog.env t).code[M]?).getD _ = _
      rw [code, List.getElem?_append_right (by omega), len, Nat.sub_self]; rfl
    have jump : line (M + 1) = (none, .bra 0) := by
      change ((S.prog.env t).code[M + 1]?).getD _ = _
      rw [code, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]; rfl
    exact (say (t := t) (a := 0) (s := H.script t) (s' := fun o => (H.script t o).drop (begin t).length) h (Nat.blt_eq.mpr (by omega)) wait (fun _ _ _ => rfl) (by omega) (.inl (by omega))
      (fun o => (split o).trans (by simp [begin, k])) (Go.jump h (Nat.blt_eq.mpr (by omega)) jump (walk 1 (by omega)))) _ st

/-- **Each thread follows its script.** -/
theorem Host.follows : Sim (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) Fair (Refused t) Fails) (1002) (S.prog.env t).start (some (0, H.script t)) := by
  by_cases hs : t.1.val % 24 / 8 = 1
  · refine H.begins t (M := 169) (by rw [H.decoded, ite_eq_left hs, text.body]; simp) (fun o => ?_) fun lo hl => ?_ <;> simp only [Host.script, hs, ite_true]
    · simp only [Host.sumActs, List.drop_left]
    · exact H.sum_walk hs hl
  · refine H.begins t (M := 20) (by rw [H.decoded, ite_eq_right hs, copyText.body]; simp) (fun o => ?_) fun lo hl => ?_ <;> simp only [Host.script, hs, ite_false]
    · simp only [Host.copyActs, List.drop_left]
    · exact (H.copy_walk hs hl).mono (by omega)
end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.Host.follows
