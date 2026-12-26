import Kernels.MegaMoeEightGpus.BetweenCalls

/-!
# Two launches at one byte that ranks share: the tokens and the results

Which of two launches of different ranks comes first is told in one of two ways. Whoever has heard rank `s` announce in a call comes after all that `s` did in earlier calls, and after its writer of this one (`heard`). Whoever is in a later call comes after all that any rank did before it left the earlier (`passed`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {κ κ' : Fin S.launches.length} {i j n q r : Nat} {a b p x y : X.E} {l : Loc}

/-- `e` is behind `p`: a generic access that `p` comes before, or one past a proxy fence of its own. -/
def Past (X : Run S C) (p e : X.E) : Prop := X.H.proxy e = .generic ∧ X.H.BasePath p e ∨ ∃ g, X.H.BasePath p g ∧ X.H.ProxyFence g g e ∧ X.H.BasePath g e

/-- **Who has heard rank `s` announce comes after all that it did in earlier calls.** -/
theorem heard (L : X.Lone) {d s : Fin 8} {e : Fin 48} (hp : X.ranks.poll j d e p) (h : X.Past p y) (hx : X.Of n x) (hn : callOf n < j ∧ rankOf n = s) (ne : x ≠ y) : X.H.Cause x y := by
  obtain ⟨a, ha, -, he⟩ := (L.total hp).2 s
  have hk := kernel_call (j := j) s.isLt
  have E : Earlier n (kernel j s) := ⟨by omega, by omega⟩
  rcases h with ⟨gy, h⟩ | ⟨g, h1, h2, h3⟩
  · exact .inl (preserved_on hx ha.1.of E ha.1.plain (.head he h.to_reflTransGen) gy ne)
  · exact .inl (preserved_fenced hx ha.1.of E ha.1.plain (.head he h1.to_reflTransGen) h2 h3.to_reflTransGen ne)

/-- and after what its writer stored for this one. -/
theorem heard_tokens (L : X.Lone) (F : X.Fenced) {d s : Fin 8} {e : Fin 48} (hp : X.ranks.poll j d e p) (h : X.Past p y) (hx : X.Of (writer j s) x) (gx : X.H.proxy x = .generic) (ne : x ≠ y) : X.H.Cause x y := by
  rcases h with ⟨gy, h⟩ | ⟨g, h1, h2, h3⟩
  · exact L.tokens F hx gx hp h gy ne
  · exact L.tokens_copy F hx gx hp h1 h2 h3 ne

/-- **What rank `s` did before it left a call comes before all later calls of every rank.** -/
theorem passed (L : X.Lone) {s r : Fin 8} (hx : ∀ {a}, X.ranks.leave i s r a → X.H.BaseCause x a) (tx : X.H.proxy x ≠ .texture) (hy : X.Of n y) (hn : callOf n = j ∧ rankOf n = r) (h : i < j)
    (ns : ¬X.H.IsStart y) (py : X.H.Plain y) (ty : X.H.proxy y ≠ .tensormap) (ne : x ≠ y) : X.H.Cause x y := by
  have hk := kernel_call (j := i) r.isLt
  obtain ⟨b, hb⟩ := L.ended (j := i) (r := r) (hy.there ⟨by omega, by omega⟩) fun t ht => Run.ended (t := t) hy (by rw [ht]; exact ⟨by omega, by omega⟩)
  obtain ⟨a, ha, -⟩ := L.passed (s := s) hb
  exact .inl (L.over ha (hx ha) tx hy hn h ns py ty ne)

/-! ## The tokens -/

/-- A kernel's use of the tokens of rank `q`, as `Rooms.tokens` tells it. -/
theorem token_use {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel i r) (hr : r < 8) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (hb : X.Of κ.val b) (mb : X.H.IsMemOp b) {o : Nat} (hq : q < 8) (h1 : At.token ≤ o) (h2 : o < At.sharedInner) (hl : X.H.In b (none, .heap q o)) :
    ¬X.H.Writes b ∧ X.H.proxy b ≠ .tensormap ∧ X.H.proxy b ≠ .texture ∧ X.H.obj b = false ∧ (∀ op ∈ X.H.acc? b, (X.H.Reads b → ∃ n, X.H.rv b = .num n) → op.2.defined) ∧
      (q = r ∧ (∃ w, ∃ t : Threads S, ∃ n k, t.1.val = kernel i r ∧ X.H.ev w = .own t (t, n) k (.asyncWait .grid) ∧ X.H.Later w b) ∨
        ∃ (d : Fin 8) (x : Fin 48) (p : X.E), d.val = r ∧ X.ranks.poll i d x p ∧ X.Past p b ∧ ∀ {s d' : Fin 8} {a}, s.val = r → X.ranks.leave i s d' a → X.H.BaseCause b a) := by
  obtain ⟨hj, hr'⟩ := job_kernel hk hr
  obtain ⟨⟨h3, h4⟩, h5, h6, h7⟩ := R.tokens (mine_iff.2 hb) mb hq h1 h2 hl
  refine ⟨h4, h5, h6, h3.1, h3.2.2, ?_⟩
  rw [hj, hr'] at h7
  rcases h7 with ⟨e, w, t, n, k, hw, l⟩ | ⟨d, x, p, e, hp, hb, hl⟩
  · exact .inl ⟨e, w, ⟨κ, t⟩, n, k, hk, hw, l⟩
  · exact .inr ⟨d, x, p, e, hp, hb, hl⟩

/-- **A load of the tokens and a writer's store there**: the store of this call or an earlier one comes first, that of a later one after. -/
theorem tokens_order (L : X.Lone) (F : X.Fenced) {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel i r) (hr : r < 8) (U : Uses (X.at (k := ⟨S, κ⟩) h)) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (hb : X.Of κ.val b) (mb : X.H.IsMemOp b)
    {o : Nat} (hq : q < 8) (ha : X.Of (writer j q) a) (wa : X.H.Writes a) (la : X.H.In a (none, .heap q o)) (lb : X.H.In b (none, .heap q o)) : (j ≤ i → X.H.Cause a b) ∧ (i < j → X.H.Cause b a) := by
  obtain ⟨-, h1, h2⟩ := writer_region hq ha wa la
  obtain ⟨pb, tb, gb⟩ := U.plain (mine_iff.2 hb) mb lb
  obtain ⟨-, -, xb, -, -, h3⟩ := token_use hk hr R hb mb hq h1 h2 lb
  obtain ⟨κa, hκa⟩ := ha.fin
  obtain ⟨t, n, hs⟩ := writer_write hκa hq (hκa ▸ ha) wa
  obtain ⟨-, -, -, pa, ga, -⟩ := stores_facts hκa hq t hs
  have hwa := writer_call (j := j) hq
  have hkb := kernel_call (j := i) hr
  rw [hk] at hb
  have ne : a ≠ b := ne_of ha hb (by unfold writer kernel; omega)
  constructor
  · intro le
    rcases h3 with ⟨rfl, w, t, n, k, ht, hw, l⟩ | ⟨d, x, p, -, hp, hh, -⟩
    · rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact Run.cause ha hb ⟨by omega, by omega⟩ (no_start lb) pb tb
      · exact seen hw ht hr ha (past_wait hw (.inr rfl) l pb) (launchAt_unit hb gb) ⟨tb, xb⟩
    · rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact heard L (s := ⟨q, hq⟩) hp hh ha ⟨by omega, hwa.2⟩ ne
      · exact heard_tokens L F (s := ⟨q, hq⟩) hp hh ha ga ne
  · intro lt
    rcases h3 with ⟨rfl, -⟩ | ⟨d, x, p, -, -, -, hl⟩
    · exact Run.cause hb ha ⟨by omega, by omega⟩ (no_start la) pa (by rw [ga]; simp)
    · exact passed L (s := ⟨r, hr⟩) (r := ⟨q, hq⟩) (fun h => hl rfl h) xb ha hwa lt (no_start la) pa (by rw [ga]; simp) ne.symm

/-! ## The results -/

theorem resultAt_inj {p i b p' i' b' : Nat} (h : resultAt p i b = resultAt p' i' b') (hi : i < 17280) (hi' : i' < 17280) (hb : b < 14336) (hb' : b' < 14336) : p = p' ∧ i = i' ∧ b = b' := by
  unfold resultAt at h; omega

/-- A kernel has at most 2,048 rows. -/
theorem _root_.Lachesis.MegaMoeEightGpus.Setup.rows_lt {k : Job} (h : Setup k C) : k.rows < 17280 := by have := h.host.rows; omega

/-- A kernel's store of a result in rank `q`'s buffer, as `Rooms.given` tells it. -/
theorem result_store {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel i r) (hr : r < 8) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (ha : X.Of κ.val a) (wa : X.H.Writes a) {o : Nat} {q : Fin 8} (h1 : 1965103872 ≤ o) (la : X.H.In a (none, .heap q o)) :
    X.H.proxy a = .generic ∧ (∃ (d : Fin 8) (x : Fin 48) (p : X.E), d.val = r ∧ X.ranks.poll i d x p ∧ X.Past p a) ∧ (∃ p i' b, b < 14336 ∧ o = resultAt p i' b ∧ i' < 17280 ∧ (p < 6 ∧ C.expert i q i' p / 48 = r ∨ p = 6 ∧ q.val = r)) ∧
    ∀ {s : Fin 8}, s.val = r → (∀ {b}, X.ranks.done i s q b → ∃ f, (∃ t r n, X.H.ev f = .own t r n (.fence .aliased)) ∧ X.H.BaseCause a f ∧ X.H.BasePath f b) ∧ ∀ {d b}, X.ranks.leave i s d b → X.H.BaseCause a b := by
  obtain ⟨hj, hr'⟩ := job_kernel hk hr
  obtain ⟨h2, ⟨d, x, p, h3, h4, h5⟩, ⟨p', i', b', h6, h7, h8, h9⟩, h10⟩ := R.given (mine_iff.2 ha) wa h1 la
  rw [hj, hr'] at h9 h10
  rw [hj] at h4; rw [hr'] at h3
  exact ⟨h2, ⟨d, x, p, h3, h4, .inl ⟨h2, h5⟩⟩, ⟨p', i', b', h6, h7, h8.trans h.rows_lt, h9.imp_left fun h => ⟨h.1, h.2.2⟩⟩, h10⟩

/-- **Two stores of results by different launches**: the earlier call's first; in one call no two ranks store one byte. -/
theorem results_stores (L : X.Lone) {h : Setup ⟨S, κ⟩ C} {h' : Setup ⟨S, κ'⟩ C} {r' : Nat} (hk : κ.val = kernel i r) (hr : r < 8) (hk' : κ'.val = kernel j r') (hr' : r' < 8) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (R' : Rooms (X.at (k := ⟨S, κ'⟩) h'))
    (ha : X.Of κ.val a) (wa : X.H.Writes a) (hb : X.Of κ'.val b) (wb : X.H.Writes b) {o : Nat} {q : Fin 8} (h1 : 1965103872 ≤ o) (la : X.H.In a (none, .heap q o)) (lb : X.H.In b (none, .heap q o)) : (i < j → X.H.Cause a b) ∧ (i = j → r = r') := by
  obtain ⟨-, -, ⟨p1, i1, b1, a1, a2, a3, a4⟩, -⟩ := result_store hk hr R ha wa h1 la
  obtain ⟨-, ⟨d, x, p, -, hp, hh⟩, ⟨p2, i2, b2, c1, c2, c3, c4⟩, -⟩ := result_store hk' hr' R' hb wb h1 lb
  have hka := kernel_call (j := i) hr
  constructor
  · intro lt
    exact heard L (s := ⟨r, hr⟩) hp hh ha (by rw [hk]; exact ⟨by omega, hka.2⟩) (ne_of ha hb (by rw [hk, hk']; unfold kernel; omega))
  · rintro rfl
    obtain ⟨rfl, rfl, rfl⟩ := resultAt_inj (a2.symm.trans c2) a3 c3 a1 c1
    omega

/-- A kernel's load of the results in its own rank's buffer, as `Rooms.taken_` tells it. -/
theorem result_load {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel i q) (hq : q < 8) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (hb : X.Of κ.val b) (nb : ¬X.H.Writes b) (mb : X.H.IsMemOp b) {o : Nat} (h1 : 1965103872 ≤ o) (lb : X.H.In b (none, .heap q o)) :
    ∃ p i' b', b' < 14336 ∧ o = resultAt p i' b' ∧ i' < 17280 ∧ (p < 6 ∧ (∃ (d s : Fin 8) (r : X.E), d.val = q ∧ s.val = C.expert i q i' p / 48 ∧ X.ranks.fetch i d s r ∧ X.Past r b) ∨ p = 6) := by
  obtain ⟨hj, hr'⟩ := job_kernel hk hq
  obtain ⟨-, p, i', b', h2, h3, h4, h5⟩ := R.taken_ (mine_iff.2 hb) nb mb hq h1 lb
  rw [hj, hr'] at h5
  exact ⟨p, i', b', h2, h3, h4.trans h.rows_lt, h5.imp_left fun h => ⟨h.1, h.2.2⟩⟩

/-- A kernel loads no results in another rank's. -/
theorem result_own {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel i r) (hr : r < 8) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (hb : X.Of κ.val b) (nb : ¬X.H.Writes b) (mb : X.H.IsMemOp b) {o : Nat} (hq : q < 8) (h1 : 1965103872 ≤ o) (lb : X.H.In b (none, .heap q o)) : q = r :=
  (R.taken_ (mine_iff.2 hb) nb mb hq h1 lb).1.trans (job_kernel hk hr).2

/-- **A store of a result, and the owner's load of it**: the store of this call or an earlier one comes first, that of a later one after. -/
theorem results_order (L : X.Lone) {h : Setup ⟨S, κ⟩ C} {h' : Setup ⟨S, κ'⟩ C} (hk : κ.val = kernel i r) (hr : r < 8) (hk' : κ'.val = kernel j q) (hq : q < 8) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (R' : Rooms (X.at (k := ⟨S, κ'⟩) h')) (U' : Uses (X.at (k := ⟨S, κ'⟩) h'))
    (ha : X.Of κ.val a) (wa : X.H.Writes a) (hb : X.Of κ'.val b) (nb : ¬X.H.Writes b) (mb : X.H.IsMemOp b) {o : Nat} (h1 : 1965103872 ≤ o) (la : X.H.In a (none, .heap q o)) (lb : X.H.In b (none, .heap q o)) (ne : κ ≠ κ') : (i ≤ j → X.H.Cause a b) ∧ (j < i → X.H.Cause b a) := by
  obtain ⟨ga, ⟨d, x, p, -, hp, hh⟩, ⟨p1, i1, b1, a1, a2, a3, a4⟩, h5⟩ := result_store (q := ⟨q, hq⟩) hk hr R ha wa h1 la
  obtain ⟨p2, i2, b2, c1, c2, c3, c4⟩ := result_load hk' hq R' hb nb mb h1 lb
  obtain ⟨pb, tb, -⟩ := U'.plain (mine_iff.2 hb) mb lb
  have hkb := kernel_call (j := j) hq
  have nab : a ≠ b := by rintro rfl; exact nb wa
  constructor
  · intro le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact passed L (s := ⟨r, hr⟩) (r := ⟨q, hq⟩) (fun h => (h5 rfl).2 h) (by rw [ga]; simp) hb (by rw [hk']; exact hkb) lt (no_start lb) pb tb nab
    · obtain ⟨rfl, rfl, rfl⟩ := resultAt_inj (a2.symm.trans c2) a3 c3 a1 c1
      have nr : r ≠ q := by rintro rfl; exact ne (Fin.ext (hk.trans hk'.symm))
      rcases a4 with ⟨lt, a4⟩ | ⟨-, a4⟩
      · obtain ⟨-, d, s, f, hd, hs, hf, hh⟩ := c4.resolve_right (by omega)
        have hs : s.val = r := hs.trans a4
        obtain rfl : d = ⟨q, hq⟩ := Fin.ext hd
        obtain ⟨c, hc, -, he⟩ := L.back hf
        obtain ⟨g, g1, g2, g3⟩ := (h5 hs).1 hc
        rcases hh with ⟨gb, hh⟩ | ⟨u, u1, u2, u3⟩
        · exact past_alias g2 g1 (g3.trans (.head he hh)) ga gb nab
        · exact past_alias_copy g2 g1 (g3.trans (.head he u1)) u2 u3 ga nab
      · exact (nr a4.symm).elim
  · intro lt
    exact heard L (s := ⟨q, hq⟩) hp hh hb (by rw [hk']; exact ⟨by omega, hkb.2⟩) nab.symm

end Run
end Lachesis.MegaMoeEightGpus
