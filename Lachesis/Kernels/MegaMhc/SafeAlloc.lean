import Kernels.MegaMhc.SafeWords
import Kernels.MegaMhc.Halted
import Kernels.MegaMhc.Stored
import Kernels.MegaMhc.Lines
import Kernels.MegaMhc.Lasts
import Kernels.MegaMhc.CellEnds

/-! # The word of a block's allocator is safe

Two operations come to it, both of warp 3's first lane: the allocation, which finds all columns free, and the free, which finds that allocation. So each is defined, and a run that ends leaves nothing held. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem free_items : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 4183 || (match t with | .out3 => true | _ => false) && it.on.isNone && it.args == [.var 4, .lit 256] && t.log.items.all fun it' => !Nat.beq it'.pc 4183 || Nat.beq it'.o it.o) = true := by decide +kernel
private theorem first_there : (Tag.first 3 true).log.items.any (fun it => Nat.beq it.pc 53) = true := by decide +kernel
private theorem free_there : Tag.out3.log.items.any (fun it => Nat.beq it.pc 4183) = true := by decide +kernel
private theorem line_53 : lines 53 = (none, .alloc (.disp 40 32 0) (.reg 41)) := by decide +kernel
private theorem line_4183 : ∃ a b, (lines 4183).2 = .dealloc a b := by
  have : (match (lines 4183).2 with | .dealloc .. => true | _ => false) = true := by decide +kernel
  split at this
  · next h => exact ⟨_, _, h⟩
  · cases this

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

abbrev _root_.Lachesis.MegaMhc.allocOf (κ c : Nat) : Loc := (some κ, .alloc c 1)

/-- The allocation of a block, by its thread's step `i`: at unit `b`. -/
def Allocs (u : Threads S) (i b : Nat) (e : X.E) : Prop :=
  (W.st u i).pc = 53 ∧ (∃ m, X.H.ev e = .own u (u, i) 2 (.acc ⟨[allocOf u.1.val u.2.1.val], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) m⟩)) ∧
    ownAt X.all u i 4 0 = some (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩) ∧ ∀ j a, ownAt X.all u i 2 j = some (.acc a) → allocOf u.1.val u.2.1.val ∈ a.fp → j = 0
/-- Its free. -/
def Frees (u : Threads S) (i : Nat) (e : X.E) : Prop :=
  (W.st u i).pc = 4183 ∧ (∃ m, X.H.ev e = .own u (u, i) 2 (.acc ⟨[allocOf u.1.val u.2.1.val], .rmw .weak (.dealloc 0 (W.who u).base 8) none m⟩)) ∧ ∀ j a, ownAt X.all u i 2 j = some (.acc a) → allocOf u.1.val u.2.1.val ∈ a.fp → j = 0

theorem lone_alloc {k : Job} {t : Thread k} {s : State} {x : Nat} {ord : Bool} {ins : Offers} {u v : Val} {y z : Ev Loc} {j : Nat} {rest rest' : List (List (Ev Loc))}
    (h : ((met k t s x ord ins u v ++ ([y] :: rest ++ rest'))[2]?).bind (·[j]?) = some z) : j = 0 := by
  rcases j with _ | j
  · rfl
  · simp [met] at h
theorem lone_free {k : Job} {t : Thread k} {s : State} {x : Nat} {ord : Bool} {ins : Offers} {u v : Val} {o o' : Op Empty .thread} {b n j : Nat} {a : Access Loc Empty .thread}
    (h : ((met k t s x ord ins u v ++ [[.acc ⟨[k.own (.alloc t.1 1)], o⟩, .acc ⟨cols k t.1 b n, o'⟩]])[2]?).bind (·[j]?) = some (.acc a)) (hl : (k.own (.alloc t.1 1) : Loc) ∈ a.fp) : j = 0 := by
  rcases j with _ | _ | j
  · rfl
  · simp [met] at h; subst h
    obtain ⟨_, -, _, -, h⟩ := cols_mem hl; cases h
  · simp [met] at h

theorem free_at {u : Threads S} {i : Nat} (hi : i < (X.all u).length) (hp : W.Paid u i) (hne : (X.all u)[i] ≠ ⟨[], []⟩) (h : (W.st u i).pc = 4183) :
    ∃ j x it, W.tag u j = some x ∧ x.1 = .out3 ∧ it ∈ x.1.log.items ∧ i = W.base u j + it.o ∧ it.pc = 4183 ∧ (∀ it' ∈ x.1.log.items, it'.pc = 4183 → it'.o = it.o) ∧ j + (W.who u).skip = 7 + (W.who u).turns ∧ (W.who u).w = 3 ∧
      ∃ a b, MegaMhc.At (S.prog.env u) (W.st u i) (.dealloc a b) [(W.who u).base, 256] (X.all u)[i] (W.st u (i + 1)) := by
  obtain ⟨j, x, it, h1, h2, h3, hI⟩ := W.item_of hi hp hne
  have h4 := hI.pc.symm.trans h
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 free_items _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
  rw [h4, show Nat.beq 4183 4183 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h5
  obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h5
  have hx : x.1 = .out3 := by revert h5; cases x.1 <;> simp
  have ha := Who.at_of ((W.fits u).w) h1
  obtain ⟨t, a⟩ := x
  subst hx
  obtain ⟨h9, h10, -⟩ := ha
  obtain ⟨b, c, h11⟩ := line_4183
  have A := hI.at_ (W.coded u) (W.next u hi) h6
  rw [h4, h11, h7] at A
  have hB : W.val u j 4 = (W.who u).base := W.val_low u h1 rfl
  refine ⟨j, _, it, h1, rfl, h2, h3, h4, fun it' hit' hp' => ?_, h10, h9, b, c, by rw [← hB]; exact A⟩
  have := List.all_eq_true.1 h8 it' hit'
  rwa [hp', show Nat.beq 4183 4183 = true from rfl, Bool.not_true, Bool.false_or, Nat.beq_eq] at this

/-- **What touches the word**: the allocation or the free. -/
theorem alloc_use (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {e : X.E} {κ : Fin S.launches.length} {c : Nat} (hl : X.H.In e (allocOf κ c)) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ u i, u.1 = κ ∧ u.2.1.val = c ∧ u.2.2.val = 96 ∧ i < (X.all u).length ∧ W.Paid u i ∧ ((∃ b, W.Allocs u i b e) ∨ W.Frees u i e) := by
  obtain ⟨u, i, j, b, he, ⟨up, use, v, rfl, -⟩, h1, h2, hpc⟩ := W.alloc_ev hT hl hi hm
  obtain ⟨r, n, hr, hx⟩ := Run.own_pos he
  have hlt := (List.getElem?_eq_some_iff.1 hr).1
  have hp := W.paid u _ hlt.le (Run.here he)
  have hrr : (X.all u)[i] = r := (List.getElem?_eq_some_iff.1 hr).2
  have hne : (X.all u)[i] ≠ ⟨[], []⟩ := by rintro h; rw [hrr] at h; rw [h] at hx; simp at hx
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hx
  have hn : ∀ {m : Nat}, allocOf κ c ≠ (Job.own ⟨S, u.1⟩ (.meet u.2.1.val (u.2.2.val / 32) full m) : Loc) := fun h => by simp [Job.own] at h
  have wide : ∀ {w : Nat}, (W.who u).w = w → u.2.2.val / 32 = w := fun h => (W.isW u).symm.trans h
  have lane : (W.who u).w = 3 → u.2.2.val % 32 = 0 → u.2.2.val = 96 := fun h h' => by have := wide h; omega
  have still : ∀ {l : List (List (Ev Loc))}, (∀ st ∈ l, ∀ y ∈ st, y.fp = [] ∨ y.fp = [(Job.own ⟨S, u.1⟩ (.meet u.2.1.val (u.2.2.val / 32) full (W.st u i).meets) : Loc)]) → (l[j]?).bind (·[n]?) = some (.acc ⟨[allocOf κ c], .rmw .weak up use v⟩) → False := fun h h' => by
    obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 h'
    have := h st (List.mem_of_getElem? h3) _ (List.mem_of_getElem? h4)
    simp [Ev.fp, Job.own] at this
  subst h1 h2
  rcases hpc with h53 | hf
  · obtain ⟨x, it, -, -, -, -, hw, A⟩ := W.at_alloc hlt hp hne h53
    rw [hrr] at A
    obtain ⟨-, ins, ⟨-, p, q, rest, rfl, rest', v', rfl, hg⟩ | ⟨-, rfl⟩⟩ := MegaMhc.At.alloc (X.setup u.1) A (by decide) (by decide)
    · split at hg
      · next h0 =>
        obtain ⟨b0, l, u0, v0, w0, h5, -, -, rfl⟩ := hg
        rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [met] at h3 <;> subst h3 <;> rcases n with _ | n <;> simp at h4
        · have := List.mem_of_getElem? h4; simp [Job.own] at this
        · obtain ⟨rfl, rfl, rfl⟩ := h4
          exact ⟨u, i, rfl, rfl, lane hw h0, hlt, hp, .inl ⟨b0, h53, ⟨_, he⟩, by rw [Guide.own_rec hlt, hrr]; rfl, fun j a h _ => by rw [Guide.own_rec hlt, hrr] at h; exact lone_alloc h⟩⟩
        · have := (span_len h5)
          rw [h4.1] at this; simp [tmemLanes] at this
      · subst hg
        exact (still (by simp [met, Ev.fp]) hx).elim
    · exact (still (by simp [missed, Ev.fp]) hx).elim
  · obtain ⟨_, x, it, -, -, -, -, -, -, -, hw, _, _, A⟩ := W.free_at hlt hp hne hf
    rw [hrr] at A
    have hB := W.based u
    obtain ⟨-, ins, ⟨-, p, q, rest, rfl, hg⟩ | ⟨-, rfl⟩⟩ := MegaMhc.At.dealloc (X.setup u.1) A (by omega)
    · split at hg
      · next h0 =>
        obtain ⟨p', q', rfl⟩ := hg
        rcases j with _ | _ | _ | j <;> simp [met] at h3 <;> subst h3 <;> rcases n with _ | _ | n <;> simp at h4
        · obtain ⟨rfl, rfl, rfl⟩ := h4
          exact ⟨u, i, rfl, rfl, lane hw h0, hlt, hp, .inr ⟨hf, ⟨_, he⟩, fun j a h hl => by rw [Guide.own_rec hlt, hrr] at h; exact lone_free h hl⟩⟩
        · have := congrArg List.length h4.1; simp [cols] at this
      · subst hg
        exact (still (by simp [met, Ev.fp]) hx).elim
    · exact (still (by simp [missed, Ev.fp]) hx).elim

variable (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (hF : ∀ u, (W.who u).base = X.first u.1 u.2.1.val) (hall : ∀ v i, X.Here v i)
variable {W} in
theorem Allocs.reads {u : Threads S} {i b : Nat} {e : X.E} (h : W.Allocs u i b e) : X.H.Reads e ∧ X.H.Writes e ∧ X.H.obj e = true := by
  obtain ⟨-, ⟨m, h⟩, -, -⟩ := h; simp [Exec.Reads, Exec.Writes, Exec.obj, acc?, h, Op.reads, Op.writes, Op.obj, Upd.obj]
variable {W} in
theorem Frees.reads {u : Threads S} {i : Nat} {e : X.E} (h : W.Frees u i e) : X.H.Reads e ∧ X.H.Writes e ∧ X.H.obj e = true := by
  obtain ⟨-, ⟨m, h⟩, -⟩ := h; simp [Exec.Reads, Exec.Writes, Exec.obj, acc?, h, Op.reads, Op.writes, Op.obj, Upd.obj]

include hT hF hall

/-- A block that frees has allocated, before. -/
theorem frees_after {u : Threads S} {i : Nat} {d : X.E} (h : W.Frees u i d) (hi : i < (X.all u).length) (hu : u.2.2.val = 96) :
    ∃ i' < i, ∃ a, W.Allocs u i' ((W.who u).base / 32) a ∧ (W.who u).base % 32 = 0 ∧ (W.who u).base / 32 + 8 ≤ 16 := by
  obtain ⟨hf, ⟨m, hd⟩, -⟩ := h
  have hp := W.paid u i hi.le (hall u i)
  have hne : ∀ {i : Nat} (hi : i < (X.all u).length) {e : X.E} {k : Nat} {z : Ev Loc}, X.H.ev e = .own u (u, i) k z → (X.all u)[i] ≠ ⟨[], []⟩ := fun {i} hi {e k z} he h => by
    obtain ⟨r, n, hr, hx⟩ := Run.own_pos he
    rw [(List.getElem?_eq_some_iff.1 hr).2.symm.trans h] at hx; simp at hx
  obtain ⟨j, x, it, hx, -, hit, rfl, -, -, hj, hw, -⟩ := W.free_at hi hp (hne hi hd) hf
  have hs := W.skip_le u
  have hg := W.gate_first (v := u) (j := j) (by omega)
  have h0 : 0 < crossed (W.st u) (W.base u j + it.o) := Nat.zero_lt_of_lt (crossed_lt (W.gate_meets (by omega) (hall _ _)) (show W.gate u < W.base u j + it.o by omega))
  -- the step of the allocation
  have hy : W.tag u (1 - (W.who u).skip) = some (.first 3 true, (W.who u).start) := by
    unfold Guide.tag; rw [show 1 - (W.who u).skip + (W.who u).skip = 1 by omega]
    change some ((W.who u).early 1, _) = _
    unfold Who.early; rw [hw]; rfl
  obtain ⟨a, h6, h7⟩ := List.any_eq_true.1 first_there
  rw [Nat.beq_eq] at h7
  have h8 := W.base_lt u hy (j' := j) (by omega)
  have h9 := Tag.item_lt (W.tag_ok u hy) h6
  dsimp only at h8 h9
  have hi' : W.base u (1 - (W.who u).skip) + a.o < (X.all u).length := by omega
  have hp' := W.paid u _ hi'.le (hall u _)
  have h53 := ((W.leg u hy (m := a.o) (by omega) hp').item a h6 (Nat.le_refl _) hi').pc.trans h7
  refine ⟨W.base u (1 - (W.who u).skip) + a.o, by omega, ?_⟩
  have hne' : (X.all u)[W.base u (1 - (W.who u).skip) + a.o] ≠ ⟨[], []⟩ := fun he => by
    obtain ⟨-, -, h10, h11, -⟩ := W.alloc_item hy h6 h7
    have A := ((W.leg u hy (m := a.o) (by omega) hp').item a h6 (Nat.le_refl _) hi').at_ (W.coded u) (W.next u hi') h10
    rw [h7, line_53, h11] at A
    obtain ⟨ins0, h0⟩ := (MegaMhc.At.alloc (X.setup u.1) A (by decide) (by decide)).first (X.setup u.1)
    rw [he] at h0; simp at h0
  generalize W.base u (1 - (W.who u).skip) + a.o = i' at hi' hp' h53 hne' ⊢
  obtain ⟨ins, _, _, rest, v, hrec, hG⟩ := W.allocs hT hi' (hall u _) hp' hne' h53
  rw [ite_eq_left (by omega)] at hG
  obtain ⟨b, l, u0, v0, w0, -, -, hfit, rfl⟩ := hG
  have o1 : ownAt X.all u i' 2 0 = some (.acc ⟨[allocOf u.1.val u.2.1.val], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) u0⟩) := by rw [Guide.own_rec hi', hrec]; rfl
  have o2 : ownAt X.all u i' 4 0 = some (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩) := by rw [Guide.own_rec hi', hrec]; rfl
  obtain ⟨e, he⟩ := Guide.own_ev (hall u _) o1
  have hb := W.in_room hT he hfit
  obtain ⟨-, -, -, -, b1, -, -, one, -⟩ := W.stored hT hd h0
  have hB : (W.who u).base = 32 * b := by
    rw [hF u]
    have hS : ∃ b, X.Stored u.1 u.2.1.val b := ⟨b, hb, u, rfl, rfl, i', 4, 0, o2⟩
    unfold Run.first
    rw [dite_eq_left hS]
    obtain ⟨-, u', g1, g2, n, k, j', g3⟩ := hS.choose_spec
    rw [one u' g1 g2 n k j' _ g3, one u rfl rfl _ _ _ _ o2]
  rw [hB, Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨e, ⟨h53, ⟨_, he⟩, o2, fun j a h _ => by rw [Guide.own_rec hi', hrec] at h; exact lone_alloc h⟩, by omega, hb⟩

/-- A thread that ends has freed what its block has allocated. -/
theorem left_frees {u : Threads S} (hL : X.Left u) (hu : u.2.2.val = 96) : ∃ i d, i < (X.all u).length ∧ W.Frees u i d := by
  have hw : (W.who u).w = 3 := by rw [W.isW]; omega
  have hs := W.skip_le u
  have hy : W.tag u (7 + (W.who u).turns - (W.who u).skip) = some (.out3, (W.who u).done) := by
    unfold Guide.tag Who.sched; rw [show 7 + (W.who u).turns - (W.who u).skip + (W.who u).skip = 7 + (W.who u).turns by omega, ite_eq_right (by omega), ite_eq_right (by omega), show 7 + (W.who u).turns - 7 - (W.who u).turns = 0 by omega]
    unfold Who.tail; rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left hw]
  obtain ⟨n, h1, h2, -⟩ := W.whole_leg hL hy (by simp)
  obtain ⟨a, h6, h7⟩ := List.any_eq_true.1 free_there
  rw [Nat.beq_eq] at h7
  have h9 := Tag.item_lt (W.tag_ok u hy) h6
  dsimp only at h1 h9
  have hi : W.base u (7 + (W.who u).turns - (W.who u).skip) + a.o < (X.all u).length := by omega
  have hp := W.paid u _ hi.le (hall u _)
  have hpc := ((W.leg u hy (m := a.o) (by omega) hp).item a h6 (Nat.le_refl _) hi).pc.trans h7
  have hc := W.no_fail hall hi
  have hne : (X.all u)[W.base u (7 + (W.who u).turns - (W.who u).skip) + a.o] ≠ ⟨[], []⟩ := fun he => by
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 free_items _ (Tag.mem_all _ (W.tag_ok u hy))) a h6
    rw [h7, show Nat.beq 4183 4183 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h5
    obtain ⟨b, c, h11⟩ := line_4183
    have A := ((W.leg u hy (m := a.o) (by omega) hp).item a h6 (Nat.le_refl _) hi).at_ (W.coded u) (W.next u hi) h5.1.1.2
    have hB := W.based u
    rw [h7, h11, h5.1.2, List.map_cons, show Term.eval (W.val u _) (.var 4) = (W.who u).base from W.val_low u hy rfl] at A
    obtain ⟨ins0, h0⟩ := (MegaMhc.At.dealloc (X.setup u.1) A (by omega)).first (X.setup u.1)
    rw [he] at h0; simp at h0
  generalize W.base u (7 + (W.who u).turns - (W.who u).skip) + a.o = i at hi hp hpc hc hne
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, _, _, A⟩ := W.free_at hi hp hne hpc
  have hB := W.based u
  obtain ⟨-, ins, ⟨-, p, q, rest, hr, hg⟩ | ⟨-, hr⟩⟩ := MegaMhc.At.dealloc (X.setup u.1) A (by omega)
  · rw [ite_eq_left (by omega)] at hg
    obtain ⟨p', q', rfl⟩ := hg
    obtain ⟨d, hd⟩ := Guide.own_ev (hall u (i + 1)) (k := 2) (j := 0) (by rw [Guide.own_rec hi, hr]; rfl)
    exact ⟨i, d, hi, hpc, ⟨_, hd⟩, fun j a h hl => by rw [Guide.own_rec hi, hr] at h; exact lone_free h hl⟩
  · rw [hr] at hc; exact (hc _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (List.mem_singleton_self _)).elim

/-- **The word of the allocator.** -/
theorem safe_alloc (κ : Fin S.launches.length) (c : Nat) {done : Prop} (hd : done → ∀ u, X.Left u) : X.H.Protected (allocOf κ c) done := by
  have lone : (sid S).Lone (allocOf κ c) := Launches.lone nofun
  have use {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (allocOf κ c)) := W.alloc_use hT hl hi hm
  have fp {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (allocOf κ c)) : X.H.Reads e ∧ X.H.obj e = true ∧ X.H.fp e = [allocOf κ c] := by
    refine ⟨?_, ?_, W.alloc_fp hT hm hl⟩ <;> obtain ⟨u, i, -, -, -, -, -, ⟨b, h⟩ | h⟩ := use hi hm hl
    exacts [h.reads.1, h.reads.1, h.reads.2.2, h.reads.2.2]
  have atom {a b : X.E} (ha : X.H.IsMemOp a) (hb : X.H.IsMemOp b) (ia : ¬X.H.IsInit a) (ib : ¬X.H.IsInit b) (la : X.H.In a (allocOf κ c)) (lb : X.H.In b (allocOf κ c)) : X.H.AtomicWith a b :=
    .inr ⟨(fp ia ha la).2.1, (fp ib hb lb).2.1, fun l => by rw [Exec.In, Exec.In, (fp ia ha la).2.2, (fp ib hb lb).2.2]⟩
  have same {u v : Threads S} (h1 : u.1 = v.1) (h2 : u.2.1.val = v.2.1.val) (h3 : u.2.2.val = v.2.2.val) : u = v := by
    obtain ⟨κ1, c1, t1⟩ := u; obtain ⟨κ2, c2, t2⟩ := v
    dsimp only at h1; subst h1
    obtain rfl := Fin.ext h2; obtain rfl := Fin.ext h3; rfl
  have at_ {u : Threads S} {i : Nat} {a : X.E} {o : Op Empty .thread} (h1 : u.1 = κ) (h2 : u.2.1.val = c) (h : X.H.ev a = .own u (u, i) 2 (.acc ⟨[allocOf u.1.val u.2.1.val], o⟩)) : X.H.In a (allocOf κ c) := by
    subst h1 h2; unfold Exec.In; rw [fp_own h]; simp [Ev.fp, lone.byte]
  -- what each finds
  have start : ∀ {w : X.E}, X.H.IsInit w → X.H.In w (allocOf κ c) → X.H.wv w = .tmem [TmemState.init] := by
    rintro w ⟨l', v, he⟩ hl
    obtain rfl : allocOf κ c = l' := by simpa [Exec.In, Exec.fp, he] using hl
    rw [show X.H.wv w = v by simp [Exec.wv, he], X.he.initial_value he]
    change ((some κ.val).bind (S.launches[·]?)).elim Val.leftover (fun g => g.ℓ.init g.d (.alloc c 1)) = _
    rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
  have one {u : Threads S} {i : Nat} {a a' : X.E} {o o' : Op Empty .thread} (hs : ∀ j a, ownAt X.all u i 2 j = some (.acc a) → allocOf u.1.val u.2.1.val ∈ a.fp → j = 0) (ha : X.H.ev a = .own u (u, i) 2 (.acc ⟨[allocOf u.1.val u.2.1.val], o⟩)) (hb : X.H.ev a' = .own u (u, i) 2 (.acc ⟨[allocOf u.1.val u.2.1.val], o'⟩)) : a = a' := by
    obtain ⟨name, inj, -, hn, -⟩ := X.he
    have key {e o} (he : X.H.ev e = .own u (u, i) 2 (.acc ⟨[allocOf u.1.val u.2.1.val], o⟩)) : name e = .own u i 2 0 := by
      obtain ⟨n, j, eq, hname, ho⟩ := Prog.own_name hn he
      obtain rfl : i = n := congrArg Prod.snd eq
      rw [hname, hs j _ ho (by simp)]
    exact inj ((key ha).trans (key hb).symm)
  have self {u : Threads S} {i i' : Nat} {b b' : Nat} {a a' : X.E} (h : W.Allocs u i b a) (h' : W.Allocs u i' b' a') (hi : i < (X.all u).length) (hi' : i' < (X.all u).length) : a = a' ∧ i = i' ∧ b = b' := by
    obtain ⟨h1, ⟨m, h2⟩, h3, h4⟩ := h
    obtain ⟨g1, ⟨m', g2⟩, g3, -⟩ := h'
    have ne : ∀ {i : Nat} (hi : i < (X.all u).length) {z}, ownAt X.all u i 4 0 = some z → (X.all u)[i] ≠ ⟨[], []⟩ := fun hi z h he => by rw [Guide.own_rec hi, he] at h; simp at h
    obtain rfl := W.one_alloc hi (W.paid u _ hi.le (hall _ _)) (ne hi h3) h1 hi' (W.paid u _ hi'.le (hall _ _)) (ne hi' g3) g1
    refine ⟨one h4 h2 g2, rfl, ?_⟩
    have := h3.symm.trans g3
    simp at this; exact this
  have selfF {u : Threads S} {i i' : Nat} {a a' : X.E} (h : W.Frees u i a) (h' : W.Frees u i' a') (hi : i < (X.all u).length) (hi' : i' < (X.all u).length) : a = a' := by
    obtain ⟨h1, ⟨m, h2⟩, h4⟩ := h
    obtain ⟨g1, ⟨m', g2⟩, -⟩ := h'
    have ne : ∀ {i : Nat} (hi : i < (X.all u).length) {e m}, X.H.ev e = .own u (u, i) 2 (.acc m) → (X.all u)[i] ≠ ⟨[], []⟩ := fun hi e m h he => by
      obtain ⟨r, n, hr, hx⟩ := Run.own_pos h
      rw [(List.getElem?_eq_some_iff.1 hr).2.symm.trans he] at hx; simp at hx
    obtain ⟨j, x, it, k1, -, k2, rfl, -, k3, k4, -⟩ := W.free_at hi (W.paid u _ hi.le (hall _ _)) (ne hi h2) h1
    obtain ⟨j', x', it', k1', -, k2', rfl, k5, -, k4', -⟩ := W.free_at hi' (W.paid u _ hi'.le (hall _ _)) (ne hi' g2) g1
    obtain rfl : j = j' := by omega
    cases k1.symm.trans k1'
    have k6 := k3 it' k2' k5
    rw [k6] at g2
    exact one h4 h2 g2
  have after {u : Threads S} {i i' b : Nat} {a d : X.E} (h1 : u.1 = κ) (h2 : u.2.1.val = c) (h : W.Allocs u i b a) (h' : W.Frees u i' d) (hi : i < i') : X.H.co a d := by
    have la := at_ h1 h2 h.2.1.choose_spec
    have ld := at_ h1 h2 h'.2.1.choose_spec
    obtain ⟨-, wa, -⟩ := h.reads
    obtain ⟨-, wd, -⟩ := h'.reads
    obtain ⟨-, ⟨m, h1⟩, -⟩ := h
    obtain ⟨-, ⟨m', h2⟩, -⟩ := h'
    have ia : ¬X.H.IsInit a := not_init_own h1
    have id : ¬X.H.IsInit d := not_init_own h2
    have po : X.H.po a d := Guide.po_of h1 h2 (.inl hi)
    refine (X.ha.wf.co_total a d wa wd ⟨_, la, ld⟩ (X.ha.po_ne po)).resolve_right fun hc => ?_
    refine X.ha.scPerLoc {a, d} ?_ ⟨a, .inl rfl⟩ (.tail (b := ⟨d, .inr rfl⟩) (.single (.inl po)) (.inr (.inr (.inl hc))))
    rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩
    exacts [atom (.inr wa) (.inr wa) ia ia la la, atom (.inr wa) (.inr wd) ia id la ld, atom (.inr wd) (.inr wa) id ia ld la, atom (.inr wd) (.inr wd) id id ld ld]
  have found {u : Threads S} {i b : Nat} {a : X.E} (h1 : u.1 = κ) (h2 : u.2.1.val = c) (h : W.Allocs u i b a) (hi : i < (X.all u).length) (hu : u.2.2.val = 96) : X.H.rv a = .tmem [TmemState.init] := by
    have la := at_ h1 h2 h.2.1.choose_spec
    obtain ⟨hr, hw, -⟩ := h.reads
    obtain ⟨w, hrf⟩ := X.ha.wf.rf_total a _ hr la
    obtain ⟨ww, -, lw, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
    by_cases iw : X.H.IsInit w
    · exact W.alloc_rv hT hrf (start iw lw)
    have hco := (X.ha.rmw_source hrf hw).1
    obtain ⟨v, i', g1, g2, g3, g4, -, g⟩ := use iw (.inr ww) lw
    obtain rfl := same (g1.trans h1.symm) (g2.trans h2.symm) (g3.trans hu.symm)
    rcases g with ⟨b', g⟩ | g
    · obtain ⟨rfl, -⟩ := self g h g4 hi
      exact (X.ha.wf.co_irrefl _ hco).elim
    · obtain ⟨i2, h2', a2, h3, -⟩ := W.frees_after hT hF hall g g4 g3
      obtain ⟨rfl, -⟩ := self h3 h (h2'.trans g4) hi
      exact (X.ha.co_cycle hco (after h1 h2 h3 g h2')).elim
  have found' {u : Threads S} {i : Nat} {d : X.E} (h1 : u.1 = κ) (h2 : u.2.1.val = c) (h : W.Frees u i d) (hi : i < (X.all u).length) (hu : u.2.2.val = 96) : ∃ b < 16, (W.who u).base = 32 * b ∧ X.H.rv d = .tmem [⟨TmemState.init.sizes.set b 8, 8⟩] := by
    have ld := at_ h1 h2 h.2.1.choose_spec
    obtain ⟨hr, hw, -⟩ := h.reads
    obtain ⟨i2, h2', a, h3, h4, h5⟩ := W.frees_after hT hF hall h hi hu
    have la := at_ h1 h2 h3.2.1.choose_spec
    refine ⟨(W.who u).base / 32, by omega, by omega, ?_⟩
    obtain ⟨w, hrf⟩ := X.ha.wf.rf_total d _ hr ld
    obtain ⟨ww, -, lw, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
    have ca := after h1 h2 h3 h h2'
    have hco := (X.ha.rmw_source hrf hw).1
    have hwa : w = a := by
      by_contra hne
      have := X.ha.wf.co_total w a ww h3.reads.2.1 ⟨_, lw, la⟩ hne
      have id : ¬X.H.IsInit d := by obtain ⟨-, ⟨m, h1⟩, -⟩ := h; exact not_init_own h1
      have ia : ¬X.H.IsInit a := by obtain ⟨-, ⟨m, h1⟩, -⟩ := h3; exact not_init_own h1
      have h6 := X.ha.atomic hrf (atom (.inr hw) (.inr h3.reads.2.1) id ia ld la) (.inl ca)
      have h7 := this.resolve_left h6
      by_cases iw : X.H.IsInit w
      · exact X.ha.co_cycle h7 (X.ha.wf.co_init _ _ iw h3.reads.2.1 ⟨_, lw, la⟩ hne)
      obtain ⟨v, i', g1, g2, g3, g4, -, g⟩ := use iw (.inr ww) lw
      obtain rfl := same (g1.trans h1.symm) (g2.trans h2.symm) (g3.trans hu.symm)
      rcases g with ⟨b', g⟩ | g
      · exact hne (self g h3 g4 (h2'.trans hi)).1
      · obtain rfl := selfF g h g4 hi
        exact X.ha.wf.co_irrefl _ hco
    subst hwa
    refine W.alloc_rv hT hrf ?_
    have h8 := found h1 h2 h3 (h2'.trans hi) hu
    obtain ⟨-, ⟨m, he⟩, -⟩ := h3
    simp only [Exec.rv, acc?, he, Op.mapR, Op.rv?] at h8
    have h8 : m = .tmem [TmemState.init] := h8
    subst h8
    simp only [Exec.wv, he, acc?, Op.mapR]; rfl
  refine .resource (by rw [X.own_space]; rfl) (fun hm hi hl => ⟨(fp hi hm hl).1, (fp hi hm hl).2.1⟩) atom (fun {a} hi hl op hop => ?_) fun dn a hw hi hl hlast => ?_
  · obtain ⟨u, i, h1, h2, h3, h4, -, ⟨b, h⟩ | h⟩ := use hi (acc_mem hop).2 hl
    · have hr := found h1 h2 h h4 h3
      obtain ⟨-, ⟨m, he⟩, -⟩ := h
      simp only [Exec.rv, acc?, he, Op.mapR, Op.rv?] at hr
      simp only [acc?, he, Option.mem_def, Option.some.injEq, Op.mapR] at hop
      subst hop
      have hr : m = .tmem [TmemState.init] := hr
      subst hr; rfl
    · obtain ⟨b, hb, h5, hr⟩ := found' h1 h2 h h4 h3
      obtain ⟨-, ⟨m, he⟩, -⟩ := h
      simp only [Exec.rv, acc?, he, Op.mapR, Op.rv?] at hr
      simp only [acc?, he, Option.mem_def, Option.some.injEq, Op.mapR] at hop
      subst hop
      have hr : m = .tmem [⟨TmemState.init.sizes.set b 8, 8⟩] := hr
      subst hr; rw [h5]
      exact (by decide : ∀ b < 16, ((Upd.dealloc 0 (32 * b) 8).eval (.tmem [⟨TmemState.init.sizes.set b 8, 8⟩])).isSome = true) b hb
  · obtain ⟨u, i, h1, h2, h3, h4, -, ⟨b, h⟩ | h⟩ := use hi (.inr hw) hl
    · obtain ⟨i', d, h5, h6⟩ := W.left_frees hT hF hall (hd dn u) h3
      obtain ⟨i2, h7, a2, h8, -⟩ := W.frees_after hT hF hall h6 h5 h3
      obtain ⟨rfl, -⟩ := self h8 h (h7.trans h5) h4
      exact (hlast d (after h1 h2 h8 h6 h7)).elim
    · obtain ⟨b, hb, h5, hr⟩ := found' h1 h2 h h4 h3
      obtain ⟨-, ⟨m, he⟩, -⟩ := h
      simp only [Exec.rv, acc?, he, Op.mapR, Op.rv?] at hr
      have hr : m = .tmem [⟨TmemState.init.sizes.set b 8, 8⟩] := hr
      subst hr
      simp only [Exec.wv, he, acc?, Op.mapR]; rw [h5]
      exact (by decide : ∀ b < 16, (((Upd.dealloc 0 (32 * b) 8).eval (.tmem [⟨TmemState.init.sizes.set b 8, 8⟩])).getD (.tmem [⟨TmemState.init.sizes.set b 8, 8⟩])).owed = false) b hb
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.safe_alloc
