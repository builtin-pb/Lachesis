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

/-- The semaphore of block `c` on rank `q`, as seen by thread `t`. -/
theorem word_bytes {c q : Nat} (hc : c < 32) (hq : q < 8) :
    (S.prog.env t).bytes (.sp .global) 4 4 (H.C.words (t.1 % 8) q + (128 * c + 4)) = some (word t.1 c q) := by
  have a := H.hc.slots; have d := (H.hc.aligned.1 (t.1 % 8) q).2
  have e := H.elems t (k := 4) (m := 1) (off := 128 * c + 4) (H.maps_word hq) (by decide) (by omega) (by omega)
  rw [Env.elems_one] at e
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  rw [hx]; simpa [word] using e

end Host

/-- What the two waits and the rounds keep in registers. -/
def kept (N g : Nat) : Regs :=
  let c := t.2.1.val; let u := t.2.2.val; let r := t.1.val % 8
  [(21, u), (20, c), (19, r), (17, g + 16 * first N r), (12, share N r), (4, 262144), (3, 512), (2, 32)]

variable {n m lo N g : Nat} {s' : Script (Option Nat × Loc)}

section
variable {t} (hs : t.1.val % 24 / 8 = 1)
include hs H

theorem Host.sum_line : OfText (S.prog.env t) text.line 93 0 := H.sum_text t (by rw [H.decoded, ite_eq_left hs])

/-- A word's address, loaded from the parameter. -/
theorem Host.sum_load {pc d off X a : Nat} {b : Regs} {p : Src Nat} {s : Script (Option Nat × Loc)} (live : Nat.blt pc 93 = true) (hc : text.line pc = (none, Instr.ld .weak (.sp .param) 8 [d] p))
    (ha : opd 0 b p = some (262144 + off)) (ho : off ∈ 8 :: 160 :: (List.range 8).map (24 + 8 * ·)) (hX : (S.launches[t.1].ℓ.arg 0).field off 8 = X)
    (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (hy : ∀ o, s o = (a, arg t.1 (Host.pname t 0) 8 off (.num X)) :: s' o)
    (cont : Walk t n (pc + 1) m ((d, X) :: b) (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  obtain ⟨p, hp, hb, hz, el⟩ := sum_params
  have hq : S.launches[t.1].d.params[0]? = some p := by rw [H.decoded, ite_eq_left hs]; exact hp
  have := el off ho
  exact load (H.sum_line hs) live hc (by rw [hb]; exact ha) hq (by rw [hz]; simp at ho; omega) (Host.param t hq (by rw [H.decoded, ite_eq_left hs]; exact this)) hX hl hg hy cont

omit hs H in
theorem slot_opd {b : Regs} {r q : Nat} (hq : q < 8) (hb : b.lookup r = some (262144 + 8 * q)) :
    opd 0 b (.disp r 64 24) = some (262144 + (24 + 8 * q)) := by
  rw [show (24 : Int) = ((24 : Nat) : Int) from rfl, disp hb (by omega)]; congr 1; omega

omit hs H in
theorem slot_ptr {q : Nat} (hq : q < 8) : AluOp.apply (.add 64) [262144, q * 8] = 262144 + 8 * q :=
  (a_add _ _).trans (by omega)

/-- The inner loop issues exactly one increment per block. The signed loop
counter starts at −32. The final address increment need not fit in 64 bits. -/
theorem Host.send_walk {q : Nat} (hq : q < 8) : ∀ j {c lo n}, c + (j + 1) = 32 → lo ≤ startAt q + c + 1 →
    (∀ lo ≤ startAt (q + 1), Walk t n 35 m ((26, q) :: (25, 4294967264) :: kept t N g) lo s') →
    Walk t (n + 6 * (j + 1)) 29 m ((31, 4294967264 + c) :: (30, H.C.words (t.1 % 8) q + (128 * c + 4)) :: (26, q) :: (25, 4294967264) :: kept t N g) lo
      fun o => (List.range' c (j + 1)).flatMap (fun b => send t.1 q b o) ++ s' o := by
  intro j c lo n hc hl cont
  have h := H.sum_line hs
  have hw := H.words_lt t hq
  have sl := H.hc.slots
  have cut : ∀ o, (List.range' c (j + 1)).flatMap (fun b => send t.1 q b o) ++ s' o =
      send t.1 q c o ++ ((List.range' (c + 1) j).flatMap (fun b => send t.1 q b o) ++ s' o) := fun o => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
  refine Go.mono (n := n + 6 * j + 6) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  have ad : ∀ {b : Regs}, b.lookup 30 = some (H.C.words (t.1 % 8) q + (128 * c + 4)) → opd 0 b (.disp 30 64 0) = some (H.C.words (t.1 % 8) q + (128 * c + 4)) := fun hb => by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp hb (by omega), Nat.add_zero]
  refine arrives (ord := .relaxed) (a := startAt q + c + 1) (s' := fun o => (List.range' (c + 1) j).flatMap (fun b => send t.1 q b o) ++ s' o)
    h rfl rfl (ad rfl) rfl (H.word_bytes t (by omega : c < 32) hq) hl (.inl (by unfold startAt; omega)) cut ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_add _ _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_add _ _) ?_
  refine Go.bra (r := 33) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have x := ind_ne.1 x
    cases j with
    | zero => omega
    | succ j =>
      refine Go.mono (Go.sel ?_ (Host.send_walk hq j (c := c + 1) (n := n) (by omega) (by omega) cont)) (by omega)
      exact ⟨congrArg some (by omega), congrArg some (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · have x := mt ind_ne.2 (not_not.2 x)
    obtain rfl : j = 0 := by omega
    exact Go.mono (Go.sel (b' := (26, q) :: (25, 4294967264) :: kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by unfold startAt; omega))) (by omega)

/-- One pointer load and 32 sends per rank. -/
theorem Host.sends_walk : ∀ i {q lo n}, q + (i + 1) = 8 → lo ≤ startAt q → (∀ lo ≤ 320, Walk t n 38 m (kept t N g) lo s') →
    Walk t (n + 200 * (i + 1)) 24 m ((26, q) :: (25, 4294967264) :: kept t N g) lo
      fun o => (List.range' q (i + 1)).flatMap (fun r => H.sends t r o) ++ s' o := by
  intro i q lo n hi hl cont
  have h := H.sum_line hs
  have hq : q < 8 := by omega
  have hw := H.words_lt t hq
  have sl := H.hc.slots
  have cut : ∀ o, (List.range' q (i + 1)).flatMap (fun r => H.sends t r o) ++ s' o =
      H.sends t q o ++ ((List.range' (q + 1) i).flatMap (fun r => H.sends t r o) ++ s' o) := fun o => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
  refine Go.mono (n := (n + 200 * i + 3) + 6 * (31 + 1) + 5) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (slot_ptr hq) ?_
  refine H.sum_load hs (off := 24 + 8 * q) (d := 29) (X := H.C.words (t.1 % 8) q) (a := startAt q)
    (s' := fun o => (List.range 32).flatMap (fun c => send t.1 q c o) ++ ((List.range' (q + 1) i).flatMap (fun r => H.sends t r o) ++ s' o)) rfl rfl
    (slot_opd hq rfl) (.tail _ (.tail _ (List.mem_map.2 ⟨_, List.mem_range.2 hq, rfl⟩)))
    (((H.launch t.1).2.resolve_right (by simp [hs])).2.2.words _ hq) hl (.inl (by unfold startAt; omega)) cut ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  simp only [List.range_eq_range']
  refine Go.sel ?_ (H.send_walk hs hq 31 (n := n + 200 * i + 3) (c := 0) (N := N) (g := g) rfl (by omega) fun lo hl => ?_)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.bra (r := 34) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have x := ind_ne.1 x
    cases i with
    | zero => omega
    | succ i =>
      exact Go.mono (Go.sel (b' := (26, q + 1) :: (25, 4294967264) :: kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (Host.sends_walk i (q := q + 1) (n := n) (by omega) hl cont)) (by omega)
  · have x := mt ind_ne.2 (not_not.2 x)
    obtain rfl : i = 0 := by omega
    exact Go.mono (Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by unfold startAt at hl; omega))) (by omega)

/-- Only CTA 0's thread 0 executes the fence and both loops. -/
theorem Host.publish_walk (hl : lo ≤ 11) (cont : ∀ lo ≤ 320, Walk t n 38 m (kept t N g) lo s') :
    Walk t (n + 1607) 17 m (kept t N g) lo fun o => H.publish t o ++ s' o := by
  have h := H.sum_line hs
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [threads, blocks, hs, ite_true] at hu hc
  have lt : t.2.1.val ||| t.2.2.val < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
  have test : t.2.1.val ||| t.2.2.val = 0 ↔ leader t := Nat.or_eq_zero_iff
  unfold publish
  refine Go.mono (n := n + 200 * (7 + 1) + 7) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (w := t.2.1.val ||| t.2.2.val) (Nat.mod_eq_of_lt lt) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.bra (r := 23) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · rw [ind_ne, Nat.mod_eq_of_lt lt, Nat.zero_mod, test] at x
    simp only [x, ite_false, List.nil_append]
    exact Go.mono (Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)
  rw [← not_ne_iff, ind_ne, Nat.mod_eq_of_lt lt, Nat.zero_mod, test, not_not] at x
  simp only [x, ite_true, List.cons_append]
  refine say (a := 11) h rfl rfl (fun _ _ _ => rfl) hl (.inl (by omega)) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := 4294967264) rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  simp only [List.range_eq_range']
  exact Go.sel (b' := (26, 0) :: (25, 4294967264) :: kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (H.sends_walk hs 7 (q := 0) (n := n) rfl (by decide) cont)

/-- The first debit and its optional spin. -/
theorem Host.debit (x : t.2.2.val < 8) (cont : ∀ lo ≤ 339, Walk t n 52 m (kept t N g) lo s') :
    Walk t (n + 5) 47 m ((42, 4294967288) :: (41, H.C.words (t.1 % 8) t.2.2.val + t.2.1.val * 128 + 4) :: kept t N g) 321
      fun o => (322, take (word t.1 t.2.1 t.2.2) (o 322)) :: ((if ready (o 322) then [] else [(323, look (word t.1 t.2.1 t.2.2) (o 323))]) ++ s' o) := by
  have h := H.sum_line hs
  have hw := H.words_lt t x
  have sl := H.hc.slots
  have hc := H.block_lt t hs
  have at_word : ∀ {b : Regs}, b.lookup 41 = some (H.C.words (t.1 % 8) t.2.2.val + t.2.1.val * 128 + 4) → opd 0 b (.disp 41 64 0) = some (H.C.words (t.1 % 8) t.2.2.val + (128 * t.2.1.val + 4)) := fun hb => by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp hb (by omega)]; congr 1; omega
  have hb := H.word_bytes t hc x
  refine takes (a := 322) (R := fun w o => (if ready w then [] else [(323, look (word t.1 t.2.1 t.2.2) (o 323))]) ++ s' o) h rfl rfl (at_word rfl) rfl hb (by omega) (.inl (by omega)) (fun o => rfl) fun w => ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (r := 45) h rfl rfl rfl (fun z => ?_) fun z => ?_
  · simp only [ite_eq_left (show ready w from z), List.nil_append]
    exact Go.mono (Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)
  · simp only [ite_eq_right (show ¬ready w from not_not.2 z)]
    refine looks (a := 323) h rfl rfl (at_word rfl) hb (by omega) (.inl (by omega)) (fun o => rfl) fun _ _ => ?_
    exact Go.mono (Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)

omit hs H in
theorem lane_cmp {u r : Nat} (hu : u < 512) (hr : r < 8) : AluOp.apply (.setp .ne 32 false) [u, r] = ind (¬u = r) := by
  rw [a_ne, Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)]

omit hs H in
/-- Only the thread whose lane equals the rank takes from the word. -/
theorem debit_branch {pc r j u v : Nat} {b : Regs} {s : Script (Option Nat × Loc)}
    (h : OfText (S.prog.env t) text.line 93 0) (hp : Nat.blt pc 93 = true)
    (hc : text.line pc = (some (r, true), .bra j)) (hr : b.lookup r = some (ind (¬u = v)))
    (yes : Walk t n j m b lo s') (no : u = v → Walk t n (pc+1) m b lo fun o => s o ++ s' o) :
    Walk t (n+1) pc m b lo fun o => (if u = v then s o else []) ++ s' o := by
  refine Go.bra h hp hc hr (fun y => ?_) fun y => ?_
  · rw [ind_ne] at y
    simp only [y, ite_false, List.nil_append]
    exact yes
  rw [ind_eq, not_not] at y
  simp only [ite_eq_left y]
  exact no y

/-- **The first wait**, from its first line to the barrier. -/
theorem Host.await_first (hl : lo ≤ 320) (cont : ∀ lo ≤ 339, Walk t n 52 m (kept t N g) lo s') : Walk t (n + 14) 38 m (kept t N g) lo fun o => H.enterWait t o ++ s' o := by
  have h := H.sum_line hs
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  unfold Host.enterWait
  refine Go.alu h rfl rfl rfl rfl rfl (lane_cmp hu (Nat.mod_lt _ (by decide))) ?_
  refine debit_branch (r := 35) (u := t.2.2.val) (v := t.1.val % 8) h rfl rfl rfl ?_ fun y => ?_
  · exact Go.mono (Go.sel (b' := kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)
  have x : t.2.2.val < 8 := by omega
  have hw := H.words_lt t x
  have sl := H.hc.slots
  refine Go.alu h rfl rfl rfl rfl rfl (w := t.2.2.val * 8) ((a_wide (by omega) (by omega)).trans (by rw [y])) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (slot_ptr x) ?_
  refine H.sum_load hs (off := 24 + 8 * t.2.2.val) (d := 38) (X := H.C.words (t.1 % 8) t.2.2.val) (s' := fun o => (322, take (word t.1 t.2.1 t.2.2) (o 322)) :: ((if ready (o 322) then [] else [(323, look (word t.1 t.2.1 t.2.2) (o 323))]) ++ s' o)) (a := 320) rfl rfl
    (slot_opd x rfl) (.tail _ (.tail _ (List.mem_map.2 ⟨_, List.mem_range.2 x, rfl⟩)))
    (((H.launch t.1).2.resolve_right (by simp [hs])).2.2.words _ x) hl (.inl (by omega)) (fun o => by rw [List.cons_append, List.cons_append]) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  exact Go.sel (b' := (42, 4294967288) :: (41, H.C.words (t.1 % 8) t.2.2.val + t.2.1.val * 128 + 4) :: kept t N g) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (H.debit hs x cont)

/-- **The second wait**, to the end of the text. -/
theorem Host.await_second (hl : lo ≤ far + 20) :
    Walk t (n + 20) 73 m (kept t N g) lo fun o => H.await t (far + 20) o ++ [(far + 339, one .exit)] := by
  have h := H.sum_line hs
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  unfold Host.await
  refine Go.alu h rfl rfl rfl rfl rfl (w := ind (7 < t.2.2.val)) ((a_gtu _ _).trans (by rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)])) ?_
  refine Go.bra (r := 62) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · have x := ind_ne.1 x
    simp only [show ¬t.2.2.val < 8 by omega, ite_false, List.nil_append]
    exact (exits (n := 0) (a := far + 339) h rfl rfl (by omega) (.inr (.inl (by omega))) fun _ => rfl).mono (by omega)
  have x : t.2.2.val < 8 := by have := mt ind_ne.2 (not_not.2 x); omega
  simp only [x, ite_true]
  have hw := H.words_lt t x
  have sl := H.hc.slots
  refine Go.alu h rfl rfl rfl rfl rfl (lane_cmp hu (Nat.mod_lt _ (by decide))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (slot_ptr x) ?_
  refine H.sum_load hs (off := 24 + 8 * t.2.2.val) (d := 66) (X := H.C.words (t.1 % 8) t.2.2.val) (a := far + 20) rfl rfl
    (slot_opd x rfl) (.tail _ (.tail _ (List.mem_map.2 ⟨_, List.mem_range.2 x, rfl⟩)))
    (((H.launch t.1).2.resolve_right (by simp [hs])).2.2.words _ x) hl (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  have at_word : ∀ {b : Regs}, b.lookup 69 = some (H.C.words (t.1 % 8) t.2.2.val + t.2.1.val * 128 + 4) → opd 0 b (.disp 69 64 0) = some (H.C.words (t.1 % 8) t.2.2.val + (128 * t.2.1.val + 4)) := fun hb => by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp hb (by omega)]; congr 1; omega
  have hb := H.word_bytes t hc x
  refine arrives (a := far + 21) h rfl rfl (at_word rfl) rfl hb (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
  refine debit_branch (r := 63) (u := t.2.2.val) (v := t.1.val % 8) h rfl rfl rfl ?_ fun y => ?_
  · exact (exits (n := 0) (a := far + 339) h rfl rfl (by omega) (.inr (.inl (by omega))) fun _ => rfl).mono (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine takes (a := far + 22) (R := fun w o => (if ready w then [] else [(far + 23, look (word t.1 t.2.1 t.2.2) (o (far + 23)))]) ++ [(far + 339, one .exit)])
    h rfl rfl (at_word rfl) rfl hb (by omega) (.inr (.inl (by omega))) (fun o => List.cons_append) fun w => ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (r := 74) h rfl rfl rfl (fun z => ?_) fun z => ?_
  · simp only [ite_eq_left (show ready w from z), List.nil_append]
    exact (exits (n := 0) (a := far + 339) h rfl rfl (by omega) (.inr (.inl (by omega))) fun _ => rfl).mono (by omega)
  · simp only [ite_eq_right (show ¬ready w from not_not.2 z)]
    refine looks (a := far + 23) h rfl rfl (at_word rfl) hb (by omega) (.inr (.inl (by omega))) (fun o => rfl) fun _ _ => ?_
    exact (exits (n := 0) (a := far + 339) h rfl rfl (by omega) (.inr (.inl (by omega))) fun _ => rfl).mono (by omega)

/-- **The rounds**, from the loop's first line to its last. -/
theorem Host.loop : ∀ j {i lo n}, i + (j + 1) = H.rounds t → lo ≤ 400 + 2 * i → (∀ lo ≤ far - 1, Walk t n 71 m (kept t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo s') →
    Walk t (n + 12 * (j + 1)) 59 m ((49, Host.number t + 16384 * i) :: (52, 16384) :: kept t (H.size t.1 / 16) (H.C.group (t.1 % 8))) lo
      fun o => (List.range' i (j + 1)).flatMap (fun i => H.round t i o) ++ s' o := by
  intro j i lo n hi hl cont
  have h := H.sum_line hs
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  have sz := H.size_ok t.1
  have hg := H.group_lt t
  have fs := first_share (N := H.size t.1 / 16) (r := t.1.val % 8) (by omega)
  have hr := H.rounds_le t
  have f : far = 2 ^ 40 := rfl
  have hn : Host.number t = t.2.1.val * 512 + t.2.2.val := by simp [Host.number, Host.threads, hs]
  have he : Host.number t + 16384 * i < AllReduceSglOneFence.share (H.size t.1 / 16) (t.1.val % 8) := by unfold Host.rounds AllReduceSglOneFence.rounds Host.share at hi; omega
  have ht : H.tile t i = 16 * first (H.size t.1 / 16) (t.1.val % 8) + 16 * (Host.number t + 16384 * i) := by unfold Host.tile; omega
  have cut : ∀ k o, (List.range' i (k + 1)).flatMap (fun i => H.round t i o) ++ s' o = H.round t i o ++ ((List.range' (i + 1) k).flatMap (fun i => H.round t i o) ++ s' o) := fun k o => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
  refine Go.mono (n := n + 12 * j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_wide (by omega) (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  have ad : ∀ {b : Regs}, b.lookup 54 = some (H.C.group (t.1 % 8) + 16 * first (H.size t.1 / 16) (t.1.val % 8) + (Host.number t + 16384 * i) * 16) → opd 0 b (.disp 54 64 0) = some (H.C.group (t.1 % 8) + H.tile t i) := fun hb => by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp hb (by omega)]; congr 1; omega
  have al : 16 ∣ H.C.group (t.1 % 8) + H.tile t i := by have := H.hc.aligned.2.1 (t.1 % 8); omega
  refine gathers (a := 400 + 2 * i) (d := 59) H h rfl rfl (ad rfl) al (by omega) hl (R := fun w o => (401 + 2 * i, scatter t.1 (H.tile t i) (sums w)) :: ((List.range' (i + 1) _).flatMap (fun i => H.round t i o) ++ s' o)) (cut _) fun w => ?_
  have lt : sums w < 2 ^ 128 := Nat.mod_lt _ (by decide)
  refine unpack4 h rfl rfl rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h rfl rfl rfl rfl rfl (unpacked lt) ?_
  refine scatters (a := 401 + 2 * i) (X := sums w) H h rfl rfl (ad rfl) rfl al (by omega) (by omega) (.inr (.inr (by omega))) (fun o => rfl) ?_
  refine Go.alu h rfl rfl rfl rfl rfl ((a_add _ _).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_ltu _ _) ?_
  refine Go.bra (r := 61) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · rw [ind_ne, Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)] at x
    have hi' := hi
    unfold Host.rounds AllReduceSglOneFence.rounds Host.share at hi'
    cases j with
    | zero => omega
    | succ j => exact Go.mono (Go.sel (b' := (49, Host.number t + 16384 * (i + 1)) :: (52, 16384) :: kept t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨congrArg some (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (Host.loop j (i := i + 1) (n := n) (by omega) (by omega) cont)) (by omega)
  · have x := mt ind_ne.2 (not_not.2 x)
    rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)] at x
    have hi' := hi
    unfold Host.rounds AllReduceSglOneFence.rounds Host.share at hi'
    obtain rfl : j = 0 := by omega
    exact Go.mono (Go.sel (b' := kept t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (cont _ (by omega))) (by omega)

/-- **A sum's text**, from its first line to its end. -/
theorem Host.sum_walk (hl : lo ≤ 2) : Walk t (12 * 2 ^ 20 + 90) 0 0 (entry t) lo fun o => (H.sumActs t o).drop (begin t).length := by
  have h := H.sum_line hs
  have hu := H.tid_lt t; have hc := H.cta_lt t
  simp only [Host.threads, Host.blocks, hs, ite_true] at hu hc
  have sz := H.size_ok t.1
  have hg := H.group_lt t
  have fs := first_share (N := H.size t.1 / 16) (r := t.1.val % 8) (by omega)
  have hr := H.rounds_le t
  have hn : Host.number t = t.2.1.val * 512 + t.2.2.val := by simp [Host.number, Host.threads, hs]
  have sum := ((H.launch t.1).2.resolve_right (by simp [hs])).2.2
  have f : far = 2 ^ 40 := rfl
  have cnt : (S.prog.env t).barCount 0 true = some 512 := by simp [Env.barCount, H.ctaSize t hs]
  have two : (S.launches[t.1].ℓ.arg 0).field 8 8 = H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8) := by
    obtain ⟨a, b⟩ := sum.shape
    rw [← a, ← b]; simp only [Nat.field]; norm_num; omega
  simp only [Host.sumActs, List.drop_left, Host.entry, hs, ite_true]
  refine Go.mono (n := (12 * H.rounds t + 29) + 14 + 1607 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine H.sum_load hs (off := 8) (d := 5) (a := 2) rfl rfl rfl (.head _) two hl (.inl (by omega)) (fun o => rfl) ?_
  refine Go.unpack h rfl rfl rfl ?_
  have e6 : bits (H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8)) 0 32 = H.size t.1 / 16 := by simp only [bits]; omega
  have e7 : bits (H.size t.1 / 16 + 2 ^ 32 * (t.1.val % 8)) 32 32 = t.1.val % 8 := by simp only [bits]; omega
  rw [e6, e7]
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
  refine Go.unpack h rfl rfl rfl ?_
  rw [e6, e7]
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.sel (b' := kept t (H.size t.1 / 16) (H.C.group (t.1.val % 8))) ⟨rfl, rfl, rfl, congrArg some (by omega), rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine H.publish_walk hs (by omega) fun lo hl => ?_
  refine H.await_first hs (by omega) fun lo hl => ?_
  refine meets (a := 339) h rfl rfl cnt (H.peers t) hl (.inl (by omega)) (fun o => rfl) ?_
  -- after the rounds
  have rest : ∀ lo ≤ far - 1, Walk t 22 71 1 (kept t (H.size t.1 / 16) (H.C.group (t.1.val % 8))) lo fun o => (far - 1, letGo (o (far - 1))) :: (far, bar (S.prog.env t) 72 1 (o far)) :: (H.await t (far + 20) o ++ [(far + 339, one .exit)]) := fun lo hl => by
    refine act (a := far - 1) (f := letGo) (regs := fun _ => _) (R := fun _ o => (far, bar (S.prog.env t) 72 1 (o far)) :: (H.await t (far + 20) o ++ [(far + 339, one .exit)]))
      h rfl rfl (fun z hz _ _ => ⟨_, rfl, hz.next⟩) hl (fair (.inr (.inr (by decide)))) (fun o => rfl) fun _ => ?_
    refine meets (n := 19) (a := far) h rfl rfl cnt (H.peers t) (by omega) (.inr (.inl (by omega))) (fun o => rfl) ?_
    exact H.await_second hs (n := 0) (N := H.size t.1 / 16) (g := H.C.group (t.1.val % 8)) (by omega)
  refine Go.mono (n := (22 + 12 * H.rounds t) + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (w := Host.number t) ((a_mad _ _ _).trans (by omega)) ?_
  refine Go.alu h rfl rfl rfl rfl rfl (a_geu _ _) ?_
  refine Go.bra (r := 50) h rfl rfl rfl (fun x => ?_) fun x => ?_
  · rw [ind_ne, Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)] at x
    have z : H.rounds t = 0 := by unfold Host.rounds AllReduceSglOneFence.rounds Host.share; omega
    simp only [z, List.range_zero, List.flatMap_nil, List.nil_append]
    exact Go.mono (Go.sel (b' := kept t (H.size t.1 / 16) (H.C.group (t.1.val % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (rest _ (by omega))) (by omega)
  · have x := mt ind_ne.2 (not_not.2 x)
    rw [Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 32) (by omega)] at x
    obtain ⟨j, hj⟩ : ∃ j, 0 + (j + 1) = H.rounds t := ⟨H.rounds t - 1, by unfold Host.rounds AllReduceSglOneFence.rounds Host.share; omega⟩
    refine Go.alu h rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
    have w := H.loop hs j (n := 22) (lo := 340) hj (by omega) rest
    rw [Nat.zero_add] at hj
    rw [hj, ← List.range_eq_range'] at w
    exact Go.sel (b' := (49, Host.number t + 16384 * 0) :: (52, 16384) :: kept t (H.size t.1 / 16) (H.C.group (t.1 % 8))) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ w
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

theorem Host.enter {M : Nat} (len : S.launches[t.1].d.body.length = M) (split : ∀ o, H.script t o = begin t ++ (H.script t o).drop (begin t).length)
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
theorem Host.follows : Sim (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) Fair (Refused t) Fails) (12 * 2 ^ 20 + 92) (S.prog.env t).start (some (0, H.script t)) := by
  by_cases hs : t.1.val % 24 / 8 = 1
  · refine H.enter t (M := 93) (by rw [H.decoded, ite_eq_left hs, text.body]; simp) (fun o => ?_) fun lo hl => ?_ <;> simp only [Host.script, hs, ite_true]
    · simp only [Host.sumActs, List.drop_left]
    · exact H.sum_walk hs hl
  · refine H.enter t (M := 20) (by rw [H.decoded, ite_eq_right hs, copyText.body]; simp) (fun o => ?_) fun lo hl => ?_ <;> simp only [Host.script, hs, ite_false]
    · simp only [Host.copyActs, List.drop_left]
    · exact (H.copy_walk hs hl).mono (by omega)
end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.Host.follows
