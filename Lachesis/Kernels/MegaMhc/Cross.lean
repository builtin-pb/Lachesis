import Kernels.MegaMhc.Rings

/-! # What crosses an mbarrier of a block

`W.arrs u x i` counts the arrivals at a word that a thread makes before its step `i`, `W.hops u' x i'` the phases of it that another has waited for. Where the first is below the second the threads have met: an arrival of the first, at its step `i` or later, is before a wait of the other, earlier than its step `i'` (`Ways.cross`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- Each word that is used has been made ready, and nothing but the arrivals changes it. -/
def Begun : Prop := ∀ w, W.ringP.Active w → ∃ z, W.ringP.Word X.H w z

section
variable {W}
theorem Begun.rules (B : W.Begun) : W.ringP.Rules X.H := W.ring_rules B

theorem _root_.Lachesis.MegaMhc.wd_ne (k : Job) (c x : Nat) : ∃ l, wd k c x = sm k c (x - 1024) :: l := by
  have key : ∀ (n : Nat) (f : Nat → Loc), ∃ l, (List.range (n + 1)).map f = f 0 :: l := fun n f => by rw [List.range_succ_eq_map]; exact ⟨_, rfl⟩
  obtain ⟨l, h⟩ := key 7 fun q => sm k c (x - 1024 + q)
  simp only [Nat.add_zero] at h; exact ⟨l, h⟩

theorem _root_.Lachesis.MegaMhc.Run.cta_own {e : X.E} {u : Threads S} {r k z} (h : X.H.ev e = .own u r k z) : X.H.ctaOf e = (u.1.val, u.2.1.val) := Prog.ExecutesUpTo.own_cta X.he h
theorem cta_signal {e i0 : X.E} {κ : Fin S.launches.length} {c x : Nat} {q : Upd} {v : Val} (h : X.H.ev e = .unit i0 (.signal (wd ⟨S, κ⟩ c x) q v)) {u : Threads S} {r k z} (h0 : X.H.ev i0 = .own u r k z) : X.H.ctaOf e = (κ.val, c) := by
  obtain ⟨name, -, -, -, -, -, -, hs, hh, -⟩ := id X.he
  obtain ⟨l, hl⟩ := wd_ne ⟨S, κ⟩ c x
  have h1 : X.H.space (sm ⟨S, κ⟩ c (x - 1024)) = .shared := by rw [hs]; exact Setup.space_sm (k := ⟨S, κ⟩) ..
  have h2 : X.H.home (sm ⟨S, κ⟩ c (x - 1024)) = (κ.val, c) := by rw [hh]; rfl
  simp only [Exec.ctaOf, h, Exec.thOf, h0, Access.signal, hl]
  rw [List.find?_cons_of_pos (by simp [h1])]
  simp [h2]

/-- **A returned wait has heard each seat of the phases it is for.** -/
theorem Begun.heard (B : W.Begun) {w : Wd S} {n j p : Nat} {q : X.E} (hq : W.ringP.wait w n q) (hj : j < n) (hp : p < count w.x + (parts w.x).length) : ∃ a, W.ringP.arr w j p a ∧ X.H.Before a q ∧ X.H.Sync a q ∧ X.H.BasePath a q := by
  obtain ⟨a, h1, h2, h3⟩ := ((B.rules.good X.ha q).wait hq).reached j hj p hp
  obtain ⟨u, i, m, b, k1, k2, k3, k4, k5, k6, k7⟩ := hq
  obtain ⟨u', i', m', g1, g2, g3, g4, g5, g6, g7, g8⟩ := id h1
  obtain ⟨o, x, k⟩ := m; cases k5
  obtain ⟨v, k7⟩ := k7
  have hcq : X.H.ctaOf q = (w.κ.val, w.c) := (Run.cta_own k7).trans (Prod.ext (congrArg Fin.val k1) k2)
  have fq : X.H.ev q = .own u (u, i) 1 (.acc ⟨wd ⟨S, w.κ⟩ w.c w.x, .read (.strong .acquire .cta) (.wait (.parity b)) v⟩) := by rw [k7, ← k1, ← k2, ← k3]
  have nq : ¬X.H.IsRestrictedFence q := by simp [Exec.IsRestrictedFence, k7]
  have aq : X.H.acq q := by simp [Exec.acq, Exec.acc?, k7, Op.acq]
  have fin : X.H.ctaOf a = (w.κ.val, w.c) → (X.H.scope? a = some .cta ∨ X.H.scope? a = some .cluster) → X.H.proxy a = .generic → X.H.fp a = (wd ⟨S, w.κ⟩ w.c w.x).map (sid S).byte → X.H.address a = X.H.address q → X.H.rel a → ¬X.H.IsRestrictedFence a → X.H.Sync a q ∧ X.H.BasePath a q := by
    intro c1 c2 c3 c4 c5 c6 c7
    have hm : X.H.MorallyStrong a q := by
      refine ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨fun l => by rw [Exec.In, Exec.In, c4, Exec.fp_own fq]; exact Iff.rfl, .inl c5⟩⟩
      · rcases c2 with c2 | c2 <;> simp [ScopeIncludes, c2, cluOf, hcq, c1]
      · simp [ScopeIncludes, scope?, acc?, fq, Op.scope?, hcq, c1]
      · rw [c3, proxy_own fq (by simp)]
    have hs := (h3 hm).2 c6 aq
    exact ⟨hs, hs.base c7 nq⟩
  refine ⟨a, h1, h2, ?_⟩
  obtain ⟨o', x', k'⟩ := m'
  cases k' with
  | init => cases g5
  | hop => cases g5
  | arr n' tx =>
    obtain ⟨v', g8⟩ := g8
    have fa : X.H.ev a = .own u' (u', i') 0 (.acc ⟨wd ⟨S, w.κ⟩ w.c w.x, .rmw (.strong (.relaxed, .release) .cta) (.mb n' (tx : Nat)) (some .ret) v'⟩) := by rw [g8, ← g1, ← g2, ← g3]
    exact fin ((Run.cta_own fa).trans (Prod.ext (congrArg Fin.val g1) g2)) (.inl (by simp [scope?, acc?, fa, Op.scope?])) (proxy_own fa (by simp)) (Exec.fp_own fa) (by rw [address_own fa, address_own fq]; rfl) (by simp [rel, acc?, fa, Op.rel]) (by simp [IsRestrictedFence, fa])
  | com =>
    obtain ⟨i0, v', g9, g8⟩ := g8
    have fa : X.H.ev a = .unit i0 (.signal (wd ⟨S, w.κ⟩ w.c w.x) (.mb 1 0) v') := by rw [g8, ← g1, ← g2, ← g3]
    exact fin (cta_signal fa g9) (.inr (by simp [scope?, acc?, fa, Op.scope?, Access.signal])) (by simp [proxy, fa, Access.signal, Op.obj, Upd.obj, Op.operand?]) (Exec.fp_unit fa) (by rw [address_unit fa, address_own fq]; rfl) (by simp [rel, acc?, fa, Op.rel, Access.signal]) (by simp [IsRestrictedFence, fa])
  | cp b' =>
    obtain ⟨i0, v', g9, g8⟩ := g8
    have fa : X.H.ev a = .unit i0 (.signal (wd ⟨S, w.κ⟩ w.c w.x) (.mb 0 (-(b' : Nat))) v') := by rw [g8, ← g1, ← g2, ← g3]
    exact fin (cta_signal fa g9) (.inr (by simp [scope?, acc?, fa, Op.scope?, Access.signal])) (by simp [proxy, fa, Access.signal, Op.obj, Upd.obj, Op.operand?]) (Exec.fp_unit fa) (by rw [address_unit fa, address_own fq]; rfl) (by simp [rel, acc?, fa, Op.rel, Access.signal]) (by simp [IsRestrictedFence, fa])

/-- **What crosses a word.** Thread `u` arrives at the word of address `x`; where it has arrived less often before its step `i` than the phases that `u'` of its block has waited for before its step `i'`, an arrival `a` of `u` at step `i` or later is before a wait `q` of `u'` earlier than `i'`. -/
theorem Begun.cross (B : W.Begun) {u u' : Threads S} (hκ : u'.1 = u.1) (hc : u'.2.1.val = u.2.1.val) {x : Nat} (hx : x ∈ words) (hu : holds x (W.who u).w (W.who u).el = true) {i i' : Nat} (hi : i' ≤ (X.all u').length) (hh : X.Here u' i') (lt : W.arrs u x i < W.hops u' x i') :
    ∃ (ia iq : Nat) (m m' : Mark) (b : Bool) (a q : X.E), i ≤ ia ∧ iq < i' ∧ W.Marks u ia m ∧ m.a = x ∧ m.k.brings = true ∧ (∀ b, m.k ≠ .cp b) ∧ W.arrs u x ia = W.arrs u x i ∧ Does X u ia m a ∧
      W.Marks u' iq m' ∧ m'.a = x ∧ m'.k = .hop b ∧ Does X u' iq m' q ∧ X.H.Before a q ∧ X.H.BasePath a q := by
  obtain ⟨iq, h1, m', b, q, h2, h3, h4, h5, h6⟩ := W.hop_there u' (w := ⟨u.1, u.2.1.val, x⟩) hκ hc (Nat.zero_lt_of_lt lt) le_rfl hi hh
  have hs := seat_lt (l := (W.who u).l) hx (W.fits u).w (W.fits u).l hu
  obtain ⟨a, ⟨v, ia, m, g1, g2, g3, g4, g5, g6, g7, g8⟩, k2, -, k4⟩ := B.heard h6 lt (p := seat x (W.who u).w (W.who u).l) (Nat.lt_of_lt_of_le hs (Nat.le_add_right ..))
  have g3 : m.a = x := g3
  have g6 : W.arrs u x i = W.arrs v x ia := g6
  have hv := (W.arrives v g4 g5).1
  rw [g3] at hv
  have ncp : ∀ b, m.k ≠ .cp b := by
    intro b hb
    unfold seatOf at g7
    rw [hb, g3] at g7; simp only at g7; omega
  have hse : seat x (W.who u).w (W.who u).l = seat x (W.who v).w (W.who v).l := by
    rw [g7]; unfold seatOf; rw [g3]
    cases hk : m.k <;> first | rfl | exact (ncp _ hk).elim
  obtain rfl := W.seat_thread g1.symm g2.symm hx hu hv hse
  refine ⟨ia, iq, m, m', b, a, q, ?_, h1, g4, g3, g5, ncp, g6.symm, g8, h2, h3, h4, h5, k2, k4⟩
  by_contra hlt
  have h7 := (W.cnt_mono u x (show ia + 1 ≤ i by omega)).1
  have : W.arrs u x (ia + 1) = W.arrs u x ia + 1 := by
    unfold arrs; rw [W.cnt_at u g4, ← g3]; unfold Cnt.step; rw [Nat.beq_refl, Bool.cond_true]
    cases hk : m.k <;> first | rfl | exact (ncp _ hk).elim | (rw [hk] at g5; cases g5)
  omega

/-! ## With program order on both sides -/
/-- The words at which commits arrive. -/
def commits : List Nat := [227440, 227448, 227488, 227496, 227504, 227512, 227520, 227528]
set_option maxRecDepth 100000 in
theorem commits_all : (Tag.all.all fun t => t.marks.all fun m => match m.k with | .com => commits.contains m.a | .arr .. => !commits.contains m.a | _ => true) = true := by decide +kernel

/-- What program order carries on to an ordinary step: what is ordinary itself, and `tcgen05`'s before-fence. -/
def _root_.Lachesis.Exec.Leaves {I : Ids} {E : Type} (G : Exec I E) (e : E) : Prop := G.tcgen05 e = false ∨ G.tcBeforeFence e = true
/-- What program order reaches from an ordinary step: what is ordinary itself, and `tcgen05`'s after-fence. -/
def _root_.Lachesis.Exec.Enters {I : Ids} {E : Type} (G : Exec I E) (e : E) : Prop := G.tcgen05 e = false ∨ G.tcAfterFence e = true

theorem _root_.Lachesis.MegaMhc.Run.path {u : Threads S} {e e' : X.E} {i i' k k' z z'} (h : X.H.ev e = .own u (u, i) k z) (h' : X.H.ev e' = .own u (u, i') k' z') (hlt : i < i' ∨ i = i' ∧ k < k') (a : X.H.Leaves e) (b : X.H.Enters e') : X.H.BasePath e e' := by
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  refine CausalPo.base ⟨Prog.po_own hro h h' hlt, ?_, ?_⟩
  · rcases a with a | a
    · exact not_allocator a
    · unfold tcBeforeFence at a
      rw [h] at a
      simp only [Exec.issueOf, h] at a
      cases z <;> simp_all [allocator, acc?]
  · rcases a with a | a
    · rcases b with b | b
      · exact .inl (a.trans b.symm)
      · exact .inr (.inr (.inl b))
    · exact .inr (.inl a)

/-- **What a thread does before its arrivals is before what another does after its waits**, at a word that no commit arrives at. -/
theorem Begun.across (B : W.Begun) {u u' : Threads S} (hκ : u'.1 = u.1) (hc : u'.2.1.val = u.2.1.val) {x : Nat} (hx : x ∈ words) (hcom : commits.contains x = false) (hu : holds x (W.who u).w (W.who u).el = true) {e e' : X.E} {i i' k k' z z'} (h : X.H.ev e = .own u (u, i) k z) (h' : X.H.ev e' = .own u' (u', i') k' z')
    (lt : W.arrs u x (i + 1) < W.hops u' x i') (c : X.H.Leaves e) (c' : X.H.Enters e') : X.H.BasePath e e' := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h'
  obtain ⟨ia, iq, m, m', b, a, q, h1, h2, h3, h4, h5, h6, -, h8, -, h10, h11, h12, -, h14⟩ := B.cross hκ hc hx hu (List.getElem?_eq_some_iff.1 hr).1.le (Run.here h') lt
  obtain ⟨o, x', kk⟩ := m
  obtain ⟨o', x'', kk'⟩ := m'
  cases h11
  obtain ⟨v, h12⟩ := h12
  have r1 := Run.path h12 h' (.inl h2) (.inl (by simp [tcgen05, h12])) c'
  cases kk with
  | init => cases h5
  | hop => cases h5
  | cp b => exact (h6 b rfl).elim
  | arr n tx =>
    obtain ⟨v', h8⟩ := h8
    exact ((Run.path h h8 (.inl (by omega)) c (.inl (by simp [tcgen05, h8]))).trans h14).trans r1
  | com =>
    obtain ⟨j, y, g1, g2, -⟩ := h3
    have := List.all_eq_true.1 (List.all_eq_true.1 commits_all y.1 (Tag.mem_all _ (W.tag_ok u g1))) _ g2
    simp only at this h4
    rw [h4, hcom] at this; cases this

/-- **No phase is skipped**: an arrival past the first phase has a wait before it that returned from just that phase, and the word was not made anew since. -/
theorem Begun.window (B : W.Begun) {w : Wd S} {a : X.E} (h : W.ringP.Arr w a) (hp : (X.H.rv a).phase ≥ 1) :
    ∃ q, (∃ x ∈ X.H.acc? q, x.2.query ∧ x.2.answers) ∧ X.H.SameFp q a ∧ (X.H.rv q).phase = (X.H.rv a).phase ∧ X.H.BaseOrBefore q a ∧ ¬∃ s l f, X.H.rf s l q ∧ ¬X.H.Reads f ∧ X.H.co s f ∧ X.H.co f a := by
  obtain ⟨n, p, h1⟩ := id h
  have hn := ((B.rules.good X.ha a).arr h1).phase
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, h2, h3, h4⟩ := B.rules.return_path X.ha h1
  obtain ⟨z, hz⟩ := B w ⟨a, .inl h⟩
  have hR := B.rules.waiting X.ha hz ⟨_, h2⟩
  have hc := ((B.rules.test h2).resolve_right fun h => by cases h.1).2.returns X.ha
  exact ⟨q, hc.query _ rfl, fun l => (hz.wait q ⟨_, h2⟩ l).trans (hz.arr a h l).symm, h4.trans hn.symm, .inr h3, hz.no_reset B.rules X.ha h hR⟩
end
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.Begun.across
#print axioms Lachesis.MegaMhc.Ways.Begun.window
