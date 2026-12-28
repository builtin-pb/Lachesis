import Kernels.MegaMhc.Products
import Kernels.MegaMhc.SafeAlloc
import Kernels.MegaMhc.Guarded

/-! # The cells of Tensor Memory are used well

A cell is unheld until its block's allocation, which is before every use, holds numbers while it is used, and is unheld again after the free, which is after every use. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem held_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some .alloc => Nat.beq it.pc 53 | some .dealloc => Nat.beq it.pc 4183 | _ => true) = true := by decide +kernel

theorem cols_there {k : Job} {c b q j : Nat} (hq : q < 128) (hj : j < 256) : cl k c q (b + j) ∈ cols k c b 256 :=
  List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- **The block of a thread that has passed the first barrier has its cells**: the 256 columns from its base. -/
theorem block_grant (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (hF : ∀ u, (W.who u).base = X.first u.1 u.2.1.val)
    {u' : Threads S} {e' : X.E} {i' k' : Nat} {z' : Ev Loc} (h : X.H.ev e' = .own u' (u', i') k' z') (hi : W.gate u' < i') :
    ∃ (u : Threads S) (i : Nat) (a : X.E) (b : Nat) (v : Val), u.1 = u'.1 ∧ u.2.1.val = u'.2.1.val ∧ X.H.ev a = .own u (u, i) 3 (.acc ⟨cols ⟨S, u'.1⟩ u'.2.1 (W.who u').base 256, .rmw .weak (.alloc b 8) none v⟩) := by
  obtain ⟨_, _, _, _, _, ho⟩ := Ways.opened (W := W) h hi
  obtain ⟨r1, -, hr1, -⟩ := Run.own_pos h
  have hlen := (List.getElem?_eq_some_iff.1 hr1).1
  have h0 : 0 < crossed (W.st u') i' := Nat.zero_lt_of_lt (crossed_lt (W.gate_meets (by omega) ((Run.here h).mono hi.le)) hi)
  obtain ⟨-, -, -, -, b1, -, -, one, -⟩ := W.stored hT h h0
  let u : Threads S := ⟨u'.1, u'.2.1, ⟨96, by rw [(X.setup u'.1).nthreads]; decide⟩⟩
  obtain ⟨⟨hgl, hgh⟩, -⟩ := ho u rfl rfl
  have hw : (W.who u).w = 3 := (W.isW u).trans (by change 96 / 32 = 3; rfl)
  have hs := W.skip_le u
  have hy : W.tag u (1 - (W.who u).skip) = some (.first 3 true, (W.who u).start) := by
    unfold Guide.tag; rw [show 1 - (W.who u).skip + (W.who u).skip = 1 by omega]
    change some ((W.who u).early 1, _) = _
    unfold Who.early; rw [hw]; rfl
  obtain ⟨x, it, hx, hit, hpc⟩ : ∃ x it, W.tag u (1 - (W.who u).skip) = some x ∧ it ∈ x.1.log.items ∧ it.pc = 53 := by
    have : (Tag.first 3 true).log.items.any (fun it => Nat.beq it.pc 53) = true := by decide +kernel
    obtain ⟨it, h6, h7⟩ := List.any_eq_true.1 this
    exact ⟨_, it, hy, h6, by simpa using h7⟩
  have h8 := W.base_lt u hx (j' := 6 - (W.who u).skip) (by omega)
  have h9 := Tag.item_lt (W.tag_ok u hx) hit
  have h10 : W.base u (1 - (W.who u).skip) + it.o < W.gate u := by unfold gate; omega
  have hi1 : W.base u (1 - (W.who u).skip) + it.o < (X.all u).length := by omega
  have hh : X.Here u (W.base u (1 - (W.who u).skip) + it.o + 1) := hgh.mono (by omega)
  have hp1 := W.paid u _ hi1.le (hh.mono (by omega))
  have h53 := ((W.leg u hx (m := it.o) (by omega) hp1).item it hit (Nat.le_refl _) hi1).pc.trans hpc
  have hne : (X.all u)[W.base u (1 - (W.who u).skip) + it.o] ≠ ⟨[], []⟩ := fun he => by
    obtain ⟨-, -, h10, h11, -⟩ := W.alloc_item hx hit hpc
    have A := ((W.leg u hx (m := it.o) (by omega) hp1).item it hit (Nat.le_refl _) hi1).at_ (W.coded u) (W.next u hi1) h10
    rw [hpc, show lines 53 = (none, .alloc (.disp 40 32 0) (.reg 41)) by decide +kernel, h11] at A
    obtain ⟨ins0, h0⟩ := (MegaMhc.At.alloc (X.setup u.1) A (by decide) (by decide)).first (X.setup u.1)
    rw [he] at h0; simp at h0
  generalize W.base u (1 - (W.who u).skip) + it.o = i at hi1 hh hp1 h53 hne h10
  obtain ⟨ins, _, _, rest, v, hrec, hG⟩ := W.allocs hT hi1 hh hp1 hne h53
  rw [ite_eq_left (by change 96 % 32 = 0; rfl)] at hG
  obtain ⟨b, l, u0, v0, w0, -, hl, hfit, rfl⟩ := hG
  obtain ⟨e, he⟩ := Guide.own_ev (k := 2) (j := 0) (z := .acc ⟨[allocOf u.1.val u.2.1.val], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) u0⟩) hh (by rw [Guide.own_rec hi1, hrec]; rfl)
  have hb := W.in_room hT he hfit
  have o2 : ownAt X.all u i 4 0 = some (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩) := by rw [Guide.own_rec hi1, hrec]; rfl
  have hB : (W.who u').base = 32 * b := by
    rw [hF u']
    have hS : ∃ b, X.Stored u'.1 u'.2.1.val b := ⟨b, hb, u, rfl, rfl, i, 4, 0, o2⟩
    unfold Run.first
    rw [dite_eq_left hS]
    obtain ⟨-, u1, g1, g2, n, k, j', g3⟩ := hS.choose_spec
    rw [one u1 g1 g2 n k j' _ g3, one u rfl rfl _ _ _ _ o2]
  obtain ⟨a, ha⟩ := Guide.own_ev (k := 3) (j := 0) (z := .acc ⟨cols ⟨S, u.1⟩ u.2.1 (32 * b) 256, .rmw .weak (.alloc b 8) none v0⟩) hh (by rw [Guide.own_rec hi1, hrec, ← hl hb]; rfl)
  exact ⟨u, i, a, b, v0, rfl, rfl, by rw [hB]; exact ha⟩

variable {W} {κ : Fin S.launches.length} {c r0 n : Nat} {a e w : X.E}

variable (W) in
/-- What the use `e` of the block's memory is. -/
def Did (κ : Fin S.launches.length) (c : Nat) (e : X.E) (p : Place) : Prop := ¬X.H.IsInit e ∧ X.H.IsMemOp e ∧ ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ j x it p wr

/-- All that is known of it at a cell. -/
theorem Did.at_ {p : Place} (h : W.Did κ c e p) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) (B : W.Begun) : ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ j x it p wr ∧ CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 n ∧ Bare X e ∧
    ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j) t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base wr l' := by
  obtain ⟨hi, hm, _, _, _, _, _, -, U⟩ := h
  obtain ⟨t, j, x, it, p', wr, hc, U', D, hits⟩ := W.cells_all hi hm hl
  obtain ⟨-, -, -, -, rfl, -⟩ := U.one U'
  exact ⟨t, j, x, it, wr, hc, U', D, U'.bared B hi hm hl hc D hits, hits⟩

theorem did (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) : W.Did κ c e .alloc ∨ W.Did κ c e .dealloc ∨ ∃ p, p.data = true ∧ W.Did κ c e p := by
  obtain ⟨t, j, x, it, p, wr, hc, U, D, -⟩ := W.cells_all hi hm hl
  have : W.Did κ c e p := ⟨hi, hm, t, j, x, it, wr, hc, U⟩
  rcases D.kinds with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
  exacts [.inl this, .inr (.inl this), .inr (.inr ⟨p, h, this⟩)]

/-- The allocations and frees of a block are its lane 96's. -/
theorem held_lane {t : Thread ⟨S, κ⟩} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (U : W.Use e ⟨κ, t⟩ j x it p wr) (D : CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 n) (hp : p = .alloc ∨ p = .dealloc) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) : t.2.val = 96 := by
  obtain ⟨l1, -⟩ := U.held rfl hp hm hl
  have hw := U.who; unfold Who.At at hw
  have h3 := W.isW ⟨κ, t⟩
  dsimp only at l1 h3
  rcases D.kinds with ⟨-, -, _, h⟩ | ⟨-, h⟩ | h
  · rw [h] at hw; have := hw.2.1; omega
  · rw [h] at hw; have := hw.1; omega
  · rcases hp with rfl | rfl <;> cases h

/-- What the record of either is at a cell. -/
theorem Use.held_op {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (U : W.Use e u j x it p wr) (hu : u.1 = κ) (hp : p = .alloc ∨ p = .dealloc) (hm : X.H.IsMemOp e) (hl : X.H.In e (cl ⟨S, κ⟩ c r0 n)) :
    ∃ f v, (p = .alloc ∧ ∃ b, X.H.ev e = .own u (u, W.base u j + it.o) 3 (.acc ⟨f, .rmw .weak (.alloc b 8) none v⟩)) ∨ (p = .dealloc ∧ ∃ b, X.H.ev e = .own u (u, W.base u j + it.o) 2 (.acc ⟨f, .rmw .weak (.dealloc 0 b 8) none v⟩)) := by
  obtain ⟨-, k, b, he, -⟩ := U.held hu hp hm hl
  have hcl : ∃ c' q j, (cl ⟨S, u.1⟩ c' q j : Loc) ∈ b.fp := by
    have h := hl
    unfold Exec.In at h
    rw [Exec.fp_own he] at h
    subst hu
    exact ⟨_, _, _, (Launches.lone nofun : (sid S).Lone (cl ⟨S, u.1⟩ c r0 n)).mem.1 h⟩
  obtain ⟨r, m, hr, hz⟩ := Run.own_pos he
  have hlt := (List.getElem?_eq_some_iff.1 hr).1
  have hrr : (X.all u)[W.base u j + it.o] = r := (List.getElem?_eq_some_iff.1 hr).2
  have hpd := W.paid u _ hlt.le (Run.here he)
  have hne : (X.all u)[W.base u j + it.o] ≠ ⟨[], []⟩ := by rintro h; rw [hrr] at h; rw [h] at hz; simp at hz
  have hpc := ((W.leg u U.tag (m := it.o) (by omega) hpd).item it U.item (Nat.le_refl _) hlt).pc
  have T := List.all_eq_true.1 (List.all_eq_true.1 held_all _ (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
  rw [U.place] at T
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨c', q, j', hcl⟩ := hcl
  have still : ∀ {l : List (List (Ev Loc))}, (∀ st ∈ l, ∀ y ∈ st, y.fp = [] ∨ y.fp = [(Job.own ⟨S, u.1⟩ (.meet u.2.1.val (u.2.2.val / 32) full (W.st u (W.base u j + it.o)).meets) : Loc)]) → (l[k]?).bind (·[m]?) = some (.acc b) → False := fun h h' => by
    obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 h'
    rcases h st (List.mem_of_getElem? h3) _ (List.mem_of_getElem? h4) with h | h <;> rw [show (Ev.acc b : Ev Loc).fp = b.fp from rfl] at h <;> rw [h] at hcl <;> simp [Job.own] at hcl
  rcases hp with rfl | rfl
  · obtain ⟨_, _, -, -, -, -, hw, A⟩ := W.at_alloc hlt hpd hne (hpc.trans (by simpa using T))
    rw [hrr] at A
    obtain ⟨-, ins, ⟨-, _, _, rest, rfl, rest', v', rfl, hg⟩ | ⟨-, rfl⟩⟩ := MegaMhc.At.alloc (X.setup u.1) A (by decide) (by decide)
    · split at hg
      · obtain ⟨b0, l, u0, v0, w0, -, -, -, rfl⟩ := hg
        rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [met] at h3 <;> subst h3 <;> rcases m with _ | m <;> simp at h4 <;> try first | (subst h4; simp [Job.own, smw, MegaMhc.sm] at hcl; done) | (have := List.mem_of_getElem? h4; simp at this; subst this; simp [Job.own] at hcl; done)
        subst h4; exact ⟨_, _, .inl ⟨rfl, b0, he⟩⟩
      · subst hg
        exact (still (by simp [met, Ev.fp]) hz).elim
    · exact (still (by simp [missed, Ev.fp]) hz).elim
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, hw, _, _, A⟩ := W.free_at hlt hpd hne (hpc.trans (by simpa using T))
    rw [hrr] at A
    have hB := W.based u
    obtain ⟨-, ins, ⟨-, _, _, rest, rfl, hg⟩ | ⟨-, rfl⟩⟩ := MegaMhc.At.dealloc (X.setup u.1) A (by omega)
    · split at hg
      · obtain ⟨p', q', rfl⟩ := hg
        rcases k with _ | _ | _ | k <;> simp [met] at h3 <;> subst h3 <;> rcases m with _ | _ | m <;> simp at h4 <;> try (subst h4; simp [Job.own] at hcl; done)
        subst h4; exact ⟨_, _, .inr ⟨rfl, _, he⟩⟩
      · subst hg
        exact (still (by simp [met, Ev.fp]) hz).elim
    · exact (still (by simp [missed, Ev.fp]) hz).elim

/-- **A block allocates once and frees once.** -/
theorem held_one (B : W.Begun) {p : Place} (hp : p = .alloc ∨ p = .dealloc) (ha : W.Did κ c a p) (he : W.Did κ c e p) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (le : X.H.In e (cl ⟨S, κ⟩ c r0 n)) : a = e := by
  obtain ⟨t, j, x, it, wr, hc, U, D, -⟩ := ha.at_ la B
  obtain ⟨t', j', x', it', wr', hc', U', D', -⟩ := he.at_ le B
  obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext ((held_lane U D hp ha.2.1 la).trans (held_lane U' D' hp he.2.1 le).symm))
  have T := List.all_eq_true.1 (List.all_eq_true.1 held_all _ (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
  have T' := List.all_eq_true.1 (List.all_eq_true.1 held_all _ (Tag.mem_all _ (W.tag_ok _ U'.tag))) it' U'.item
  rw [U.place] at T; rw [U'.place] at T'
  obtain ⟨-, k, b, -, -, -, u1⟩ := U.held rfl hp ha.2.1 la
  obtain ⟨-, k1, b1, e1, -⟩ := U.held rfl hp ha.2.1 la
  have key : ∀ {k k' b b'}, X.H.ev a = .own ⟨κ, t⟩ (⟨κ, t⟩, W.base ⟨κ, t⟩ j + it.o) k (.acc b) → X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, W.base ⟨κ, t⟩ j' + it'.o) k' (.acc b') → k = k' → W.base ⟨κ, t⟩ j + it.o = W.base ⟨κ, t⟩ j' + it'.o → a = e := by
    intro k k' b b' h h' hk hi
    obtain ⟨-, k2, b2, h2, -, -, u2⟩ := U.held rfl hp ha.2.1 la
    rw [h] at h2
    injection h2 with _ _ h2 _
    subst h2 hk
    rw [← hi] at h'
    exact u2 h' ⟨_, _, _, le⟩
  have w1 := U.who; have w2 := U'.who; unfold Who.At at w1 w2
  rcases hp with rfl | rfl
  · obtain ⟨f, v, ⟨-, b, h⟩ | ⟨h, -⟩⟩ := U.held_op rfl (.inl rfl) ha.2.1 la
    · obtain ⟨f', v', ⟨-, b', h'⟩ | ⟨h', -⟩⟩ := U'.held_op rfl (.inl rfl) he.2.1 le
      · obtain ⟨g1, -, -, -, g2⟩ := W.alloc_item U.tag U.item (by simpa using T)
        obtain ⟨g3, -⟩ := W.alloc_item U'.tag U'.item (by simpa using T')
        obtain rfl : j = j' := by omega
        obtain rfl := Option.some.inj (U.tag.symm.trans U'.tag)
        exact key h h' rfl (by rw [g2 it' U'.item (by simpa using T')])
      · cases h'
    · cases h
  · obtain ⟨f, v, ⟨h, -⟩ | ⟨-, b, h⟩⟩ := U.held_op rfl (.inr rfl) ha.2.1 la
    · cases h
    · obtain ⟨f', v', ⟨h', -⟩ | ⟨-, b', h'⟩⟩ := U'.held_op rfl (.inr rfl) he.2.1 le
      · cases h'
      · have at_ : ∀ {j : Nat} {x : Tag × Spot} {it : Item} {k : Nat} {z : Ev Loc} {y : X.E}, W.tag ⟨κ, t⟩ j = some x → it ∈ x.1.log.items → it.pc = 4183 → X.H.ev y = .own ⟨κ, t⟩ (⟨κ, t⟩, W.base ⟨κ, t⟩ j + it.o) k z →
            j + (W.who ⟨κ, t⟩).skip = 7 + (W.who ⟨κ, t⟩).turns ∧ ∀ it' ∈ x.1.log.items, it'.pc = 4183 → it'.o = it.o := by
          intro j x it k z y hx hit hpc hy
          obtain ⟨r, m, hr, hz⟩ := Run.own_pos hy
          have hlt := (List.getElem?_eq_some_iff.1 hr).1
          have hpd := W.paid _ _ hlt.le (Run.here hy)
          obtain ⟨j1, x1, it1, g1, -, g2, g3, -, g4, g5, -⟩ := W.free_at hlt hpd (by rintro h; rw [(List.getElem?_eq_some_iff.1 hr).2] at h; rw [h] at hz; simp at hz) (((W.leg _ hx (m := it.o) (by omega) hpd).item it hit (Nat.le_refl _) hlt).pc.trans hpc)
          obtain ⟨rfl, ho⟩ := W.leg_one _ hx g1 (Tag.item_lt (W.tag_ok _ hx) hit) (Tag.item_lt (W.tag_ok _ g1) g2) g3
          obtain rfl := Option.some.inj (hx.symm.trans g1)
          exact ⟨g5, fun it' h1 h2 => (g4 it' h1 h2).trans ho.symm⟩
        obtain ⟨g1, g2⟩ := at_ U.tag U.item (by simpa using T) h
        obtain ⟨g3, -⟩ := at_ U'.tag U'.item (by simpa using T') h'
        obtain rfl : j = j' := by omega
        obtain rfl := Option.some.inj (U.tag.symm.trans U'.tag)
        exact key h h' rfl (by rw [g2 it' U'.item (by simpa using T')])

/-- **The allocation is before all else at a cell.** -/
theorem grant_first (B : W.Begun) (ha : W.Did κ c a .alloc) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (le : X.H.In e (cl ⟨S, κ⟩ c r0 n)) (hne : e ≠ a) : X.H.Cause a e := by
  obtain ⟨t, j, x, it, wr, hc, U, D, ba, -⟩ := ha.at_ la B
  have hf : x.1.isFirst = true := by rcases D.kinds with ⟨-, h, -⟩ | ⟨h, -⟩ | h <;> first | exact h | cases h
  rcases did hi hm le with he | he | ⟨p, hp, he⟩ <;> obtain ⟨t', j', x', it', wr', hc', U', D', be, -⟩ := he.at_ le B
  · exact (hne (held_one B (.inl rfl) he ha le la)).elim
  · obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext ((held_lane U D (.inl rfl) ha.2.1 la).trans (held_lane U' D' (.inr rfl) hm le).symm))
    obtain ⟨-, k, b, e1, o1, -⟩ := U.held rfl (.inl rfl) ha.2.1 la
    obtain ⟨-, k', b', e2, -⟩ := U'.held rfl (.inr rfl) hm le
    have g1 := (W.who ⟨κ, t⟩).first_one U.tag hf
    have g2 : j < j' := by
      have w2 := U'.who; unfold Who.At at w2
      rcases D'.kinds with ⟨h, -⟩ | ⟨-, h⟩ | h
      · cases h
      · rw [h] at w2; have := w2.2.1; omega
      · cases h
    have g3 := W.base_lt _ U.tag g2
    have g4 := Tag.item_lt (W.tag_ok _ U.tag) U.item
    exact ba.cause be la le hne.symm (BaseCause.of_allocator (Guide.po_of e1 e2 (.inl (by omega))) (held_alloc e1 o1))
  · exact ba.cause be la le hne.symm (granted_before U hf ha.2.1 la U' hp hm le rfl rfl (hc.trans hc'.symm))

/-- **And the free after.** -/
theorem free_last (B : W.Begun) (ha : W.Did κ c a .dealloc) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (le : X.H.In e (cl ⟨S, κ⟩ c r0 n)) (hne : e ≠ a) : X.H.Cause e a := by
  rcases did hi hm le with he | he | ⟨p, hp, he⟩
  · exact grant_first B he ha.1 ha.2.1 le la hne.symm
  · exact (hne (held_one B (.inr rfl) he ha le la)).elim
  · obtain ⟨t, j, x, it, wr, hc, U, D, ba, -⟩ := ha.at_ la B
    obtain ⟨t', j', x', it', wr', rfl, U', D', be, -⟩ := he.at_ le B
    have hf : x.1 = .out3 := by rcases D.kinds with ⟨h, -⟩ | ⟨-, h⟩ | h <;> first | exact h | cases h
    exact be.cause ba le la hne (freed_after B U hf ha.2.1 la U' D' hp hm le rfl rfl hc.symm)

/-- The record of either, all of it cells of the block. -/
theorem Did.op {p : Place} (hp : p = .alloc ∨ p = .dealloc) (ha : W.Did κ c a p) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) (B : W.Begun) : (∀ l, X.H.In a l → ∃ q j, l = cl ⟨S, κ⟩ c q j) ∧
    ∃ (u : Threads S) (k : Nat × Nat) (f : List Loc) (v : Val) (up : Upd), X.H.ev a = .own u (u, k.1) k.2 (.acc ⟨f, .rmw .weak up none v⟩) ∧ ((p = .alloc ∧ ∃ b, up = .alloc b 8) ∨ (p = .dealloc ∧ ∃ b, up = .dealloc 0 b 8)) := by
  obtain ⟨t, j, x, it, wr, rfl, U, -⟩ := ha.at_ la B
  obtain ⟨-, k, b, e1, -, hf, -⟩ := U.held rfl hp ha.2.1 la
  refine ⟨fun l hl => ?_, ?_⟩
  · unfold Exec.In at hl
    rw [Exec.fp_own e1] at hl
    obtain ⟨l1, h3, h4⟩ := List.mem_map.1 hl
    obtain ⟨q, j, rfl⟩ := hf l1 h3
    exact ⟨q, j, by rw [← h4, Launches.byte_own (by rintro _ _ ⟨⟩)]⟩
  · obtain ⟨f, v, ⟨h, b, e2⟩ | ⟨h, b, e2⟩⟩ := U.held_op rfl hp ha.2.1 la
    exacts [⟨_, (_, _), f, v, _, e2, .inl ⟨h, b, rfl⟩⟩, ⟨_, (_, _), f, v, _, e2, .inr ⟨h, b, rfl⟩⟩]

/-- What is allocated was held by none, and holds no number yet. -/
theorem grant_value (B : W.Begun) (ha : W.Did κ c a .alloc) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) : X.H.wv a = .leftover ∧ X.H.Writes a ∧ ∀ op ∈ X.H.acc? a, op.2.defined := by
  obtain ⟨hc, u, k, f, v, up, he, h⟩ := ha.op (.inl rfl) la B
  obtain ⟨-, b, rfl⟩ : Place.alloc = .alloc ∧ ∃ b, up = .alloc b 8 := h.resolve_right (by rintro ⟨h, -⟩; cases h)
  have rd : X.H.Reads a := by simp [Exec.Reads, acc?, he, Op.reads]
  have src : ∀ {y l}, X.H.rf y l a → X.H.wv y = .unheld := fun {y l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := X.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨q, j, rfl⟩ := hc l hl'
    by_cases hy : X.H.IsInit y
    · obtain ⟨l', v, h1⟩ := id hy
      obtain rfl : l' = _ := by have : _ ∈ X.H.fp y := hl; simpa [Exec.fp, h1, eq_comm] using this
      rw [show X.H.wv y = v by simp [Exec.wv, h1], X.he.initial_value h1]
      change ((some κ.val).bind (S.launches[·]?)).elim Val.leftover (fun g => g.ℓ.init g.d (.cell c q j)) = _
      rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
    · exact (X.ha.not_cause_rf hrf (grant_first B ha hy (.inr hw) hl' hl (by rintro rfl; exact X.ha.rf_self hrf hy))).elim
  have hr : X.H.rv a = .unheld := by
    obtain ⟨y, hy⟩ := X.ha.wf.rf_total a _ rd la
    have ret := X.ha.wf.rv_wf a rd
    obtain ⟨z, l, hz, e⟩ := ret.object_source (ret.obj_of hy (by rw [src hy]; rfl))
    exact e.symm.trans (src hz)
  have hr : v = .unheld := by simpa [Exec.rv, acc?, he, Op.mapR, Op.rv?] using hr
  subst hr
  exact ⟨by simp only [Exec.wv, acc?, he]; rfl, by simp [Exec.Writes, acc?, he, Op.writes], fun op hop => by simp [acc?, he, Op.mapR] at hop; subst hop; rfl⟩

/-- A use of data is defined where it reads a number. -/
theorem Celled.defined {u : Threads S} {r pos : Nat} {i0 : X.E} {b : Access Loc X.E .unit} {o : AsyncOp} {b0 : Op Nat .unit} (C : W.Celled n r0 e u r i0 b pos o b0) (hv : X.H.Reads e → ∃ m, X.H.rv e = .num m) : ∀ op ∈ X.H.acc? e, op.2.defined := by
  obtain ⟨-, h1, -, -, ⟨f, h2⟩, h3, -⟩ := C
  obtain ⟨fp, op⟩ := b
  intro op' hop
  cases h3 <;> cases op <;> simp_all [Exec.acc?, Exec.Reads, Op.reads, Op.mapR, Exec.rv, Op.rv?, Op.defined] <;> (subst hop; first | rfl | (obtain ⟨m, rfl⟩ := hv; rfl))

/-- What is written while a cell is held is a number. -/
theorem data_num (B : W.Begun) {p : Place} (hp : p.data = true) (he : W.Did κ c e p) (le : X.H.In e (cl ⟨S, κ⟩ c r0 n)) (hw : X.H.Writes e) : ∃ m, X.H.wv e = .num m := by
  obtain ⟨t, j, x, it, wr, rfl, U, D, -, hits⟩ := he.at_ le B
  obtain ⟨-, _, _, _, _, _, _, C⟩ := celled B he.2.1 he.1 U D le hits (by rintro rfl; cases hp) (by rintro rfl; cases hp)
  exact C.num hw

/-- **A cell that is used has been allocated.** -/
theorem granted (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (hF : ∀ u, (W.who u).base = X.first u.1 u.2.1.val)
    (B : W.Begun) {p : Place} (hp : p = .dealloc ∨ p.data = true) (he : W.Did κ c e p) (le : X.H.In e (cl ⟨S, κ⟩ c r0 n)) : ∃ a, W.Did κ c a .alloc ∧ X.H.In a (cl ⟨S, κ⟩ c r0 n) := by
  obtain ⟨t, j, x, it, wr, rfl, U, D, -⟩ := he.at_ le B
  have hL := (W.fits ⟨κ, t⟩).l
  have w1 := U.who; unfold Who.At at w1
  have h7 : 7 ≤ j + (W.who ⟨κ, t⟩).skip := by
    rcases hp with rfl | hp
    · rcases D.kinds with ⟨h, -⟩ | ⟨-, h⟩ | h
      · cases h
      · rw [h] at w1; have := w1.2.1; omega
      · cases h
    · exact (U.held_data rfl hp he.2.1 le).1
  have hg := W.gate_first h7
  obtain ⟨hr, m, hm, rfl⟩ : r0 < 128 ∧ ∃ m < 256, n = (W.who ⟨κ, t⟩).base + m := by
    cases D with
    | alloc _ h => subst h; rcases hp with h | h <;> cases h
    | free _ _ _ _ hr hi hj => exact ⟨hr, _, hi, hj⟩
    | @store g q k c' i el ht hc _ _ hi hr hj => rw [ht] at w1; have := w1.2.2.1; exact ⟨by omega, 32 * (2 * c' + g) + (8 * (i / 4) + 2 * ((W.who ⟨κ, t⟩).l % 4) + i % 2), by omega, by omega⟩
    | @mulA q k o x' i s v z acc ht hk _ _ hv hz hr hj => exact ⟨by unfold rowAt at hr; omega, 8 * (4 * i + s) + z, by omega, by omega⟩
    | @mulD q k n o x' v z acc ht _ _ hv hz hr hj => rw [ht] at w1; obtain ⟨-, -, -, s, -, -, hq, -⟩ := w1; exact ⟨by unfold rowAt at hr; omega, 128 + 24 * q + z, by omega, by omega⟩
    | @load w12 el h last more q i ht _ _ hi hr hj => exact ⟨by cases more <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hi <;> omega, 128 + 24 * (q % 2) + (if more then 16 else 0) + (8 * (i / 4) + 2 * ((W.who ⟨κ, t⟩).l % 4) + i % 2), by cases more <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hi ⊢ <;> omega, by omega⟩
  obtain ⟨k0, z0, i0, h0⟩ : ∃ k0 z0 i0, X.H.ev i0 = .own ⟨κ, t⟩ (⟨κ, t⟩, W.base ⟨κ, t⟩ j + it.o) k0 z0 := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
  obtain ⟨u, i, a, b, v, -, -, ha⟩ := W.block_grant hT hF h0 (by omega)
  have la : X.H.In a (cl ⟨S, κ⟩ t.1.val r0 ((W.who ⟨κ, t⟩).base + m)) := by
    unfold Exec.In; rw [Exec.fp_own ha]
    exact List.mem_map.2 ⟨_, cols_there hr hm, Launches.byte_own (by rintro _ _ ⟨⟩)⟩
  have ia : ¬X.H.IsInit a := not_init_own ha
  have ma : X.H.IsMemOp a := .inr (by simp [Exec.Writes, acc?, ha, Op.writes])
  refine ⟨a, ?_, la⟩
  rcases did ia ma la with h | h | ⟨p, hp, h⟩
  · exact h
  · obtain ⟨-, _, _, _, _, _, e1, ⟨h1, -⟩ | ⟨-, _, rfl⟩⟩ := h.op (.inr rfl) la B
    · cases h1
    · rw [ha] at e1; simp at e1
  · obtain ⟨t', j', x', it', wr', -, U', -⟩ := h.at_ la B
    obtain ⟨o, ho⟩ : ∃ o, p.issue (W.who ⟨κ, t'⟩).base = some o := by cases p <;> first | (cases hp; done) | exact ⟨_, rfl⟩
    obtain ⟨_, _, e1, -⟩ := U'.unit ho ma la (np_cl X rfl)
    rw [ha] at e1; cases e1

variable (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (hF : ∀ u, (W.who u).base = X.first u.1 u.2.1.val)
include hT hF

/-- What is freed is a number, and nothing holds the cell then. -/
theorem free_value (B : W.Begun) (ha : W.Did κ c a .dealloc) (la : X.H.In a (cl ⟨S, κ⟩ c r0 n)) : X.H.wv a = .unheld ∧ X.H.Writes a ∧ ∀ op ∈ X.H.acc? a, op.2.defined := by
  obtain ⟨hc, u, k, f, v, up, he, h⟩ := ha.op (.inr rfl) la B
  obtain ⟨-, b, rfl⟩ : Place.dealloc = .dealloc ∧ ∃ b, up = .dealloc 0 b 8 := h.resolve_left (by rintro ⟨h, -⟩; cases h)
  have hr : ∃ m, X.H.rv a = .num m := by
    refine (X.ha.wf.rv_wf a (by simp [Exec.Reads, acc?, he, Op.reads])).number fun y l hrf => ?_
    obtain ⟨hw, -, hyl, hl⟩ := X.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨q, j, rfl⟩ := hc l hl
    obtain ⟨g, hg, lg⟩ := granted hT hF B (.inl rfl) ha hl
    have hne : a ≠ g := by
      rintro rfl
      obtain ⟨-, _, _, _, _, _, e1, ⟨-, _, rfl⟩ | ⟨h1, -⟩⟩ := hg.op (.inl rfl) lg B
      · rw [he] at e1; simp at e1
      · cases h1
    by_cases hi : X.H.IsInit y
    · exact (X.ha.no_read_init hrf hi (grant_value B hg lg).2.1 lg hg.1 hne.symm (grant_first B hg ha.1 ha.2.1 lg hl hne)).elim
    rcases did hi (.inr hw) hyl with h | h | ⟨p, hp, h⟩
    · rw [(grant_value B h hyl).1]; rfl
    · obtain rfl := held_one B (.inr rfl) h ha hyl hl
      exact (X.ha.rf_self hrf hi).elim
    · obtain ⟨m, hm⟩ := data_num B hp h hyl hw
      rw [hm]; rfl
  obtain ⟨m, hr⟩ := hr
  have hr : v = .num m := by simpa [Exec.rv, acc?, he, Op.mapR, Op.rv?] using hr
  subst hr
  exact ⟨by simp only [Exec.wv, acc?, he]; rfl, by simp [Exec.Writes, acc?, he, Op.writes], fun op hop => by simp [acc?, he, Op.mapR] at hop; subst hop; rfl⟩

/-- **Every cell of Tensor Memory is used well.** -/
theorem cell_protected (B : W.Begun) (κ : Fin S.launches.length) (c r0 n : Nat) {done : Prop} : X.H.Protected (cl ⟨S, κ⟩ c r0 n) done := by
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' hu => ?_, cells_fed B κ c r0 n, fun hf {e} hi hm hl op hop => ?_, fun {a b} hco hadj hob hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [cell_space]; nofun, fun _ {e} hr => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · by_contra h
    simp only [not_or] at h
    exact cells_safe B κ c r0 n ⟨a, b, hw, hm, hi, hi', hl, hl', hu, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · rcases did hi hm hl with h | h | ⟨p, hp, h⟩
    · exact (grant_value B h hl).2.2 op hop
    · exact (free_value hT hF B h hl).2.2 op hop
    · obtain ⟨t, j, x, it, wr, rfl, U, D, -, hits⟩ := h.at_ hl B
      obtain ⟨-, _, _, _, _, _, _, C⟩ := celled B hm hi U D hl hits (by rintro rfl; cases hp) (by rintro rfl; cases hp)
      exact C.defined (fun hr => hf.value X.ha hr C.plain.2.2.2) op hop
  · have ib : X.H.IsMemOp b := .inr hwo.1
    have wa := (X.ha.wf.co_wf _ _ hco).1
    have hab : a ≠ b := by rintro rfl; exact X.ha.wf.co_irrefl _ hco
    have held : ∀ {p : Place}, (p = .alloc ∨ p = .dealloc) → W.Did κ c b p → False := fun hp h => by
      obtain ⟨-, _, _, _, _, _, e1, -⟩ := h.op hp hl' B
      exact hwo.2 (by simp [Exec.Reads, acc?, e1, Op.reads])
    obtain ⟨p, hp, h⟩ := ((did hi ib hl').resolve_left (held (.inl rfl))).resolve_left (held (.inr rfl))
    by_cases ia : X.H.IsInit a
    · obtain ⟨g, hg, lg⟩ := granted hT hF B (.inr hp) h hl'
      have wg := (grant_value B hg lg).2.1
      have hgb : b ≠ g := by rintro rfl; exact held (.inl rfl) hg
      exact hadj g (X.ha.wf.co_init _ _ ia wg ⟨_, hl, lg⟩ (by rintro rfl; exact hg.1 ia)) (X.ha.co_of_cause wg hwo.1 ⟨_, lg, hl'⟩ hgb.symm (grant_first B hg hi ib lg hl' hgb))
    rcases did ia (.inr wa) hl with g | g | ⟨p', hp', g⟩
    · rw [(grant_value B g hl).1] at hob; cases hob
    · exact X.ha.co_cycle hco (X.ha.co_of_cause hwo.1 wa ⟨_, hl', hl⟩ hab.symm (free_last B g hi ib hl hl' hab.symm))
    · obtain ⟨m, hm⟩ := data_num B hp' g hl wa
      rw [hm] at hob; cases hob
  · obtain ⟨t, j, x, it, p, wr, rfl, U, -⟩ := W.cells_all hr.not_init hr.1 hr.2.1
    refine (hr.2.2.2 (U.origin.trans ?_)).elim
    obtain ⟨name, -, -, -, -, -, -, hs, hh, -⟩ := id X.he
    rw [hh]; rfl
  · rcases did hi (.inr hw) hl with h | h | ⟨p, hp, h⟩
    · rw [(grant_value B h hl).1]; rfl
    · rw [(free_value hT hF B h hl).1]; rfl
    · obtain ⟨m, hm⟩ := data_num B hp h hl hw
      rw [hm]; rfl
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.cell_protected
