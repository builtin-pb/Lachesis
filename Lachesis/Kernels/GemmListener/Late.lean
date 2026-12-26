import Kernels.GemmListener.Ring.Loose
import Kernels.GemmListener.Ring.Plan

/-! # Nobody uses a slot of answers anew before all have read it

Two barriers go with a slot: at one of them (`back`) every reader arrives when it has read; the asking lanes wait there before they ask again. At the other, one in each block, the asking lanes arm the next answer (`arm`), and the readers wait there. Whether the threads are told the same is not known here, nor who signals how often; only which events stand in whose list, use after use.
-/

namespace Lachesis.GemmListener
open Exec Ring

/-- One slot's use, over and over: `T` its readers, `A` the asking lanes, `m` the number of the use. `zb` set up the barrier `back`, `zr t` the one at which reader `t` waits. -/
structure Slot {I : Ids} [I.One] {E : Type} (G : Exec I E) (T A : Type) [Fintype T] where
  zb : E
  zr : T → E
  ask : A → Nat → E → Prop
  arm : E → Nat → E → Prop
  got : T → Nat → E → Prop
  ret : T → Nat → E → Prop
  back : Loose G zb (Fintype.card T)
  ans : ∀ t, Loose G (zr t) 1
  /-- Who arrives. -/
  ret_all : ∀ {a}, MbUpdate G zb a → Ring.arrivals G a ≠ 0 → Ring.arrivals G a = 1 ∧ ∃ t m, ret t m a
  ret_one : ∀ {t m a b}, ret t m a → ret t m b → a = b
  arm_all : ∀ {t a}, MbUpdate G (zr t) a → Ring.arrivals G a ≠ 0 → Ring.arrivals G a = 1 ∧ ∃ m, arm (zr t) m a
  arm_one : ∀ {z m a b}, arm z m a → arm z m b → a = b
  /-- Who waits, and for what: the asking lanes for `m` phases, the readers for `m + 1`; and each has waited there before. -/
  ask_wait : ∀ {l m q}, ask l m q → Plan.Reading G zb q ∧ G.obj q ∧ ¬G.Writes q ∧ Waits G q (.parity (m % 2 == 0)) ∧ (0 < m → ∃ q', ask l (m - 1) q' ∧ G.po q' q)
  got_wait : ∀ {t m q}, got t m q → Plan.Reading G (zr t) q ∧ G.obj q ∧ ¬G.Writes q ∧ Waits G q (.parity ((m + 1) % 2 == 0)) ∧ (0 < m → ∃ q', got t (m - 1) q' ∧ G.po q' q)
  /-- What precedes what in a thread. -/
  ret_after : ∀ {t m a}, ret t m a → ∃ q, got t m q ∧ G.Before q a
  arm_after : ∀ {z m a}, arm z m a → ∃ l q, ask l m q ∧ G.Before q a
  got_after : ∀ {t m m' q}, got t m q → m' < m → ∃ q', got t m' q' ∧ G.Before q' q
  ask_after : ∀ {l m m' q}, ask l m q → m' < m → ∃ t q', got t m' q' ∧ G.Before q' q

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {T A : Type} [Fintype T]

/-- The waits of one thread on one word read at least the phase they wait for: the wait before read at least one less, and the parity excludes that. -/
theorem Ring.Loose.floor {z : E} {c k : Nat} (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hk : k ≤ 1) {w : Nat → E → Prop}
    (hw : ∀ {m q}, w m q → Plan.Reading G z q ∧ G.obj q ∧ ¬G.Writes q ∧ Waits G q (.parity ((m + k) % 2 == 0)) ∧ (0 < m → ∃ q', w (m - 1) q' ∧ G.po q' q))
    {m : Nat} {q : E} (hq : w m q) : m + k ≤ (G.rv q).phase := by
  induction m generalizing q
  all_goals
    obtain ⟨hr, ho, hn, ht, hp⟩ := hw hq
    have hans := (ht.returns h).answers
  · generalize G.rv q = v at hans
    cases v <;> simp [Cond.eval, Val.phase] at hans ⊢
    split at hans <;> omega
  · rename_i ih
    obtain ⟨q', hq', hpo⟩ := hp (Nat.succ_pos _)
    obtain ⟨hr', ho', -⟩ := hw hq'
    have hm := (ih hq').trans (L.mono h finite hr' hr ho' ho hpo hn)
    generalize G.rv q = v at hans hm
    cases v <;> simp [Cond.eval, Val.phase] at hans hm ⊢
    split at hans <;> omega

/-- The arrivals before a read, when each signals once: as many as the phases it has seen need. -/
theorem Ring.Loose.came {z r : E} {c : Nat} (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r)
    (one : ∀ {a}, MbUpdate G z a → Ring.arrivals G a ≠ 0 → Ring.arrivals G a = 1) :
    ∃ S : Finset E, (∀ a ∈ S, MbUpdate G z a ∧ Ring.arrivals G a ≠ 0 ∧ G.Before a r) ∧ (G.rv r).phase * c ≤ S.card := by
  classical
  obtain ⟨S, hS, hle⟩ := L.count h finite hr
  have upd {a} (ha : a ∈ S) : MbUpdate G z a := by
    obtain ⟨hne, hi, hw, hf, -⟩ := hS a ha
    obtain ⟨l, hl⟩ := L.byte
    exact ((L.cover a hw ⟨l, (hf l).mpr hl, hl⟩).resolve_left fun h => hi h.1).resolve_left hne
  refine ⟨S.filter (Ring.arrivals G · ≠ 0), fun a ha => ?_, hle.trans ?_⟩
  · obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    exact ⟨upd ha, hn, (hS a ha).2.2.2.2⟩
  · rw [← Finset.sum_filter_ne_zero, Finset.card_eq_sum_ones]
    refine (Finset.sum_congr rfl fun a ha => ?_).le
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    exact one (upd ha) hn

/-- Any event of a use is one of that use's waits or comes after one, and after one of every earlier use. -/
theorem Slot.waited (S : Slot G T A) {m m' : Nat} (hm : m ≤ m') {e : E}
    (he : (∃ l, S.ask l m' e) ∨ (∃ t, S.got t m' e) ∨ (∃ t, S.ret t m' e) ∨ ∃ z, S.arm z m' e) :
    ∃ x, ((∃ l, S.ask l m x) ∨ ∃ t, S.got t m x) ∧ (x = e ∨ G.Before x e) := by
  obtain ⟨q, hq, hqe⟩ : ∃ q, ((∃ l, S.ask l m' q) ∨ ∃ t, S.got t m' q) ∧ (q = e ∨ G.Before q e) := by
    rcases he with he | he | ⟨t, he⟩ | ⟨z, he⟩
    · exact ⟨e, .inl he, .inl rfl⟩
    · exact ⟨e, .inr he, .inl rfl⟩
    · obtain ⟨q, hq, hb⟩ := S.ret_after he
      exact ⟨q, .inr ⟨t, hq⟩, .inr hb⟩
    · obtain ⟨l, q, hq, hb⟩ := S.arm_after he
      exact ⟨q, .inl ⟨l, hq⟩, .inr hb⟩
  rcases hm.eq_or_lt with rfl | hm
  · exact ⟨q, hq, hqe⟩
  obtain ⟨t, x, hx, hb⟩ : ∃ t x, S.got t m x ∧ G.Before x q := hq.elim (fun ⟨_, hq⟩ => S.ask_after hq hm) fun ⟨t, hq⟩ => ⟨t, S.got_after hq hm⟩
  exact ⟨x, .inr ⟨t, hx⟩, .inr (hqe.elim (· ▸ hb) hb.trans)⟩

/-- **Whatever is done in a later use comes after every reader's return of this one.** A first wait of the next use would need an arrival of that use, unless it asks and all have returned. -/
theorem Slot.late (S : Slot G T A) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) {m m' : Nat} (hm : m < m') {e : E}
    (he : (∃ l, S.ask l m' e) ∨ (∃ t, S.got t m' e) ∨ (∃ t, S.ret t m' e) ∨ ∃ z, S.arm z m' e) (t : T) : ∃ b, S.ret t m b ∧ G.Before b e := by
  classical
  obtain ⟨x, hx, hxe⟩ := S.waited hm he
  suffices ∃ b, S.ret t m b ∧ G.Before b x by
    obtain ⟨b, hb, hbx⟩ := this
    exact ⟨b, hb, hxe.elim (· ▸ hbx) hbx.trans⟩
  clear he hxe
  induction x using before_induction h finite
  rename_i x ih
  -- an arrival of a later use before `x` settles it
  have again {n a} (hn : m < n) (ha : (∃ t, S.ret t n a) ∨ ∃ z, S.arm z n a) (hb : G.Before a x) : ∃ b, S.ret t m b ∧ G.Before b x := by
    obtain ⟨y, hy, hya⟩ := S.waited hn (.inr (.inr ha))
    have hyx : G.Before y x := hya.elim (· ▸ hb) (·.trans hb)
    have hi : ¬G.IsInit y := hy.elim (fun ⟨_, hy⟩ => (S.ask_wait hy).1.ni) fun ⟨_, hy⟩ => (S.got_wait hy).1.ni
    obtain ⟨b, hb, hby⟩ := ih y hyx hi hy
    exact ⟨b, hb, hby.trans hyx⟩
  by_contra no
  rcases hx with ⟨l, hx⟩ | ⟨t', hx⟩
  · have hf := S.back.floor h finite (k := 0) (Nat.zero_le _) (w := S.ask l) S.ask_wait hx
    obtain ⟨B, hB, hc⟩ := S.back.came h finite (S.ask_wait hx).1 fun ha hn => (S.ret_all ha hn).1
    have : Nonempty T := ⟨t⟩
    have ex a (ha : a ∈ B) : ∃ p : T × Nat, S.ret p.1 p.2 a := by
      obtain ⟨-, t, n, hr⟩ := S.ret_all (hB a ha).1 (hB a ha).2.1
      exact ⟨(t, n), hr⟩
    choose! p hp using ex
    have hlt : B.card < ((Finset.univ ×ˢ Finset.range (m + 1)).erase (t, m) : Finset (T × Nat)).card + 1 := by
      refine Nat.lt_succ_of_le (Finset.card_le_card_of_injOn p (fun a ha => ?_) fun a ha b hb hab => S.ret_one (hp a ha) (hab ▸ hp b hb))
      refine Finset.mem_erase.mpr ⟨fun e => no ⟨a, ?_, (hB a ha).2.2⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩⟩
      · simpa [e] using hp a ha
      · by_contra hn
        exact no (again (by omega) (.inl ⟨_, hp a ha⟩) (hB a ha).2.2)
    rw [Finset.card_erase_add_one (by simp), Finset.card_product, Finset.card_range, Finset.card_univ, Nat.mul_comm] at hlt
    exact absurd (Nat.mul_le_mul_right _ hf) (by simpa using lt_of_le_of_lt hc hlt)
  · have hf := (S.ans t').floor h finite le_rfl (w := S.got t') S.got_wait hx
    obtain ⟨B, hB, hc⟩ := (S.ans t').came h finite (S.got_wait hx).1 fun ha hn => (S.arm_all ha hn).1
    have ex a (ha : a ∈ B) := (S.arm_all (hB a ha).1 (hB a ha).2.1).2
    choose! p hp using ex
    have := Finset.card_le_card_of_injOn (t := Finset.range (m + 1)) p (fun a ha => Finset.mem_range.mpr <| by
      by_contra hn
      exact no (again (by omega) (.inr ⟨_, hp a ha⟩) (hB a ha).2.2)) fun a ha b hb hab => S.arm_one (hp a ha) (hab ▸ hp b hb)
    rw [Finset.card_range] at this
    omega

end Lachesis.GemmListener
