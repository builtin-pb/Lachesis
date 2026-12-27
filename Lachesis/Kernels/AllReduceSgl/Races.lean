import Kernels.AllReduceSgl.Rounds

/-! # No two uses of a byte race

Two rounds of one call use different tiles, whoever makes them (`tile_inj`). All else that shares a byte of a workspace or a tensor is in different calls or launches, and then one is before the other: by `before_rounds` and `after_rounds` where a round is one of the two, by the rank's own order where both are copies. The words' operations are atomic. -/

namespace Lachesis.AllReduceSgl
open Front Flow Exec

theorem first_next {N r r' : Nat} (lt : r < r') (hr : r' < 8) : first N r + share N r ≤ first N r' := by
  unfold first share
  have := Nat.div_add_mod N 8
  have m : r * (N / 8) + N / 8 ≤ r' * (N / 8) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
  split <;> omega

/-- The shares of the ranks do not meet. -/
theorem share_inj {N r r' j j' : Nat} (hr : r < 8) (hr' : r' < 8) (h1 : j < share N r) (h2 : j' < share N r') (e : first N r + j = first N r' + j') : r = r' ∧ j = j' := by
  rcases Nat.lt_trichotomy r r' with lt | rfl | lt
  · have := first_next (N := N) lt hr'; omega
  · exact ⟨rfl, by omega⟩
  · have := first_next (N := N) lt hr; omega

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n m i j : Nat} {x y : Ev (Option Nat × Loc)}

theorem number_lt (h : Hist S) (s : isSum t) : Host.number t < 16384 ∧ Host.number t = t.2.1.val * 512 + t.2.2.val ∧ t.2.2.val < 512 := by
  have b := block_lt h s
  have u := (h.tid_lt t).trans_eq (ite_eq_left s)
  have e : Host.number t = t.2.1.val * 512 + t.2.2.val := by unfold Host.number Host.threads; rw [show (if t.1.val % 24 / 8 = 1 then 512 else 128) = 512 from ite_eq_left s]
  omega

theorem in_share (hi : i < h.rounds t) : Host.number t + 16384 * i < h.share t := by
  unfold Host.rounds AllReduceSgl.rounds at hi; omega

/-- **Two rounds of a call on one byte are one round of one thread.** -/
theorem tile_inj (s : isSum t) (s' : isSum u) (call : t.1.val / 24 = u.1.val / 24) (hi : i < h.rounds t) (hj : j < h.rounds u) (h1 : h.tile t i ≤ b) (h2 : b < h.tile t i + 16) (h3 : h.tile u j ≤ b) (h4 : b < h.tile u j + 16) : t = u ∧ i = j := by
  have l1 := in_share hi; have l2 := in_share hj
  obtain ⟨n1, n2, n3⟩ := number_lt h s; obtain ⟨m1, m2, m3⟩ := number_lt h s'
  unfold Host.tile at h1 h2 h3 h4
  unfold Host.share at l1 l2
  have sz : h.size t.1 = h.size u.1 := by unfold Host.size; rw [call]
  rw [sz] at h1 h2 l1
  obtain ⟨r, e⟩ := share_inj (by omega) (by omega) l1 l2 (by omega)
  unfold Host.isSum at s s'
  exact ⟨same_thread (Fin.ext (by omega)) (by omega) (by omega), by omega⟩

/-- A round's tile lies within the call's bytes. -/
theorem tile_lt (hi : i < h.rounds t) : h.tile t i + 16 ≤ h.size t.1 := by
  have l := in_share hi
  have f := first_share (N := h.size t.1 / 16) (r := t.1.val % 8) (by omega)
  unfold Host.share at l; unfold Host.tile; omega

theorem mem_inj {κ i i' w off off' : Nat} (hw : 0 < w) (e : mem κ i w off = mem κ i' w off') : i = i' ∧ off = off' := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simp only [mem, List.range_succ_eq_map, List.map_cons, List.cons.injEq, Prod.mk.injEq, Loc.heap.injEq] at e
  omega

/-- **An action has one access at a byte.** -/
theorem single (he : h.At e t a k x) (he' : h.At e' t a k x) (hl : h.X.In e (none, .heap m b)) (no : ¬IsWord t a k x) : e = e' := by
  refine he.same he' fun r m' st hs => ?_
  have go : ∀ {n w : Nat} {f : Nat → Ev (Option Nat × Loc)} {i off : Nat → Nat}, 0 < w → (∀ j, (f j).fp = mem t.1 (i j) w (off j)) → (∀ j j', i j = i j' → off j = off j' → j = j') → ((List.range n).map f).Nodup := fun hw hf inj =>
    List.nodup_range.map fun j j' e => let c := mem_inj hw ((hf j).symm.trans ((congrArg Ev.fp e).trans (hf j'))); inj _ _ c.1 c.2
  have U := he.uses hl
  have L := h.toHost.line t m'
  have f : far = 2 ^ 40 := rfl
  rcases U with ⟨i, s, hi, -, -, -, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨W, -⟩ | ⟨s, hn, -, -, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · obtain rfl := unique m' ((Host.Line.gather s hi).mem _ _ (by have := h.rounds_le t; simp; omega))
    rw [gather_eq] at hs; obtain rfl := Option.some.inj hs
    exact go (by decide) (fun _ => rfl) fun j j' _ _ => by omega
  · obtain rfl := unique m' ((Host.Line.scatter s hi).mem _ _ (by have := h.rounds_le t; simp; omega))
    rw [scatter_eq] at hs; obtain rfl := Option.some.inj hs
    exact go (by decide) (fun _ => rfl) fun j j' _ _ => by omega
  · exact (no W).elim
  · obtain rfl := unique m' ((Host.Line.fetch s hn).mem _ _ (by simp [far]))
    obtain rfl := Option.some.inj hs
    exact go (by decide) (fun _ => rfl) fun j j' _ _ => by omega
  · obtain rfl := unique m' ((Host.Line.put s hn).mem _ _ (by simp [far]))
    obtain rfl := Option.some.inj hs
    exact go (by decide) (fun _ => rfl) fun j j' _ _ => by omega

/-- A copy is between two memories, each a workspace or a tensor of its own rank. -/
theorem ends (H : Host S) (t : S.Thread) : (from_ H t % 8 = t.1.val % 8 ∧ (from_ H t < 8 ∨ 16 ≤ from_ H t)) ∧ (to_ H t % 8 = t.1.val % 8 ∧ (to_ H t < 8 ∨ 16 ≤ to_ H t)) ∧ from_ H t ≠ to_ H t := by
  obtain ⟨T, -⟩ := H.hc.tensors _ (H.call_lt t.1) (t.1.val % 8) (by omega)
  have a := T _ (.head _); have b := T _ (.tail _ (.head _))
  unfold from_ to_
  split <;> omega

theorem no_write {i w off : Nat} {v : Nat → Val} (he : h.At e t a k x) (l : Loads t i w off b v x) : ¬h.X.Writes e := by
  rw [Loads] at l; subst l; have := he.ev; simp [Writes, acc?, this, Op.writes]

theorem address_mem {κ i w off w' off' : Nat} (hw : 0 < w) (hw' : 0 < w') : S.host.address (mem κ i w off) = S.host.address (mem κ i w' off') := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'; obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw'.ne'
  simp only [HostProgram.address, mem, List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.map_some]
  simp only [Launches.host, Option.bind_some]
  split <;> rfl

/-- **When a byte of a workspace or a tensor is used**: eight launches after eight, and in each first the loads. -/
def time (t : S.Thread) (a : Nat) : Nat := 2 * (t.1.val / 8) + a % 2

/-- **An earlier access to a byte of a workspace or a tensor is before a later one.** -/
theorem timed (he : h.At e t a k x) (he' : h.At e' u n j y) (hl : h.X.In e (none, .heap m b)) (hl' : h.X.In e' (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (lt : time t a < time u n) : h.X.Cause e e' := by
  have f : far = 2 ^ 40 := rfl
  have B := h.toHost.rounds_le t
  have r1 := ends h.toHost t; have r2 := ends h.toHost u
  unfold time at lt
  rcases he.uses hl with ⟨i, s, hi, hm, b1, b2, rfl, l⟩ | ⟨⟨_, _, ⟨-, hu⟩, -⟩, hm, -⟩ | ⟨s, hn, b1, b2, rfl, l⟩ <;>
    rcases he'.uses hl' with ⟨i', s', hi', hm', c1, c2, rfl, l'⟩ | ⟨⟨_, _, ⟨-, hu'⟩, -⟩, hm', -⟩ | ⟨s', hn', c1, c2, rfl, l'⟩
  any_goals omega
  all_goals unfold isSum at s s'
  · by_cases call : t.1.val / 24 = u.1.val / 24
    · obtain ⟨rfl, rfl⟩ := tile_inj s s' call hi hi' b1 b2 c1 c2
      rcases l with ⟨rfl, l⟩ | ⟨rfl, -⟩ <;> rcases l' with ⟨rfl, -⟩ | ⟨rfl, l'⟩
      any_goals omega
      refine h.ok.base_cause (he.path he' (.inl (by omega))) he.plain.2 he'.plain.2 ?_
      rw [address_own he.ev, address_own he'.ev, l, l']; exact address_mem (by decide) (by decide)
    · exact before_rounds he he' s' (by omega) (by omega)
  · exact after_rounds he s (by omega) he' (by omega) (by omega)
  · exact before_rounds he he' s' (by omega) (by omega)
  · by_cases eq : t.1.val = u.1.val
    · obtain eq : t.1 = u.1 := Fin.ext eq
      have : from_ h.toHost t = from_ h.toHost u ∧ to_ h.toHost t = to_ h.toHost u := by unfold from_ to_; rw [eq]; exact ⟨rfl, rfl⟩
      omega
    · exact seen he.thOf he' (by omega) (by omega) (by omega)

/-- What a thread does to such a byte: it loads by an even label, stores by an odd one. -/
theorem parity (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (hw : h.X.Writes e) : a % 2 = 1 := by
  rcases he.uses hl with ⟨i, s, hi, hm, b1, b2, rfl, ⟨-, l⟩ | ⟨rfl, -⟩⟩ | ⟨⟨_, _, ⟨-, hu⟩, -⟩, hm, -⟩ | ⟨s, hn, b1, b2, rfl, ⟨-, -, l⟩ | ⟨rfl, -⟩⟩
  any_goals omega
  all_goals exact (no_write he l hw).elim

/-- **There is one store at a time.** -/
theorem alone (he : h.At e t a k x) (he' : h.At e' u n j y) (hl : h.X.In e (none, .heap m b)) (hl' : h.X.In e' (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (hw : h.X.Writes e) (eq : time t a = time u n) : e = e' := by
  have odd := parity he hl data hw
  have f : far = 2 ^ 40 := rfl
  have B := h.toHost.rounds_le t
  have r1 := ends h.toHost t; have r2 := ends h.toHost u
  unfold time at eq
  rcases he.uses hl with ⟨i, s, hi, hm, b1, b2, rfl, l⟩ | ⟨⟨_, _, ⟨-, hu⟩, -⟩, hm, -⟩ | ⟨s, hn, b1, b2, rfl, l⟩ <;>
    rcases he'.uses hl' with ⟨i', s', hi', hm', c1, c2, rfl, l'⟩ | ⟨⟨_, _, ⟨-, hu'⟩, -⟩, hm', -⟩ | ⟨s', hn', c1, c2, rfl, l'⟩
  any_goals omega
  all_goals unfold isSum at s s'
  any_goals omega
  · obtain ⟨rfl, rfl⟩ := tile_inj s s' (by omega) hi hi' b1 b2 c1 c2
    rcases l with ⟨rfl, -⟩ | ⟨rfl, l⟩ <;> rcases l' with ⟨rfl, -⟩ | ⟨rfl, l'⟩
    any_goals omega
    obtain rfl : x = y := l.trans l'.symm
    exact single he he' hl (by rintro ⟨_, _, _, ⟨_, h0, _⟩ | ⟨_, ⟨_, h0, _⟩ | ⟨h0, _⟩⟩⟩ <;> unfold base at h0 <;> split at h0 <;> omega)
  · have e1 : t.1 = u.1 := Fin.ext (by omega)
    have nu : Host.number t = Host.number u := by omega
    have p := h.tid_lt t; have p' := h.tid_lt u
    unfold Host.number at nu; unfold Host.threads at nu p p'
    rw [ite_eq_right s] at p; rw [ite_eq_right s'] at p'; rw [ite_eq_right s, ite_eq_right s'] at nu
    obtain rfl := same_thread e1 (by omega) (by omega)
    rcases l with ⟨rfl, -⟩ | ⟨rfl, _, l⟩ <;> rcases l' with ⟨rfl, -⟩ | ⟨rfl, -, l'⟩
    any_goals omega
    obtain rfl : x = y := l.trans l'.symm
    exact single he he' hl (fun ⟨_, _, A, _⟩ => s A.1)

/-- **Two accesses to such a byte, one of them a store, are one or in order.** -/
theorem apart (he : h.At e t a k x) (he' : h.At e' u n j y) (hl : h.X.In e (none, .heap m b)) (hl' : h.X.In e' (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (hw : h.X.Writes e) :
    e = e' ∨ h.X.Cause e e' ∨ h.X.Cause e' e := by
  rcases Nat.lt_trichotomy (time t a) (time u n) with lt | eq | lt
  · exact .inr (.inl (timed he he' hl hl' data lt))
  · exact .inl (alone he he' hl hl' data hw eq)
  · exact .inr (.inr (timed he' he hl' hl data lt))

end Hist
end Lachesis.AllReduceSgl
