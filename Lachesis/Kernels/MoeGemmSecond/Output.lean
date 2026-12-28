import Kernels.MoeGemmSecond.Rounded
import Kernels.MoeGemmSecond.Whole
import Proofs.Kit.Value.Observe

/-! # What the kernel computes: the proof -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- Each row of an expert's tiles and each column is some tile's. -/
theorem placed (h : Setup k d) {G m n : Nat} (hG : G < 32) (hm : m < tiled k G) (hn : n < 7168) : ∃ i < tiles k, expertOf k i = G ∧ 128 * rowOf k i + m % 128 = m ∧ tileX k i + n % 128 = n := by
  have ht : tiled k G = 128 * mbs k G := by unfold tiled mbs; omega
  have hmu : m / 128 < mbs k G := by omega
  have h0 : 0 < mbs k G := by omega
  let K := 16 * mbs k G
  let w := min 16 (56 - 16 * (n / 128 / 16))
  let c := w * (m / 128) + n / 128 % 16
  have hq : n / 128 / 16 = 0 ∨ n / 128 / 16 = 1 ∨ n / 128 / 16 = 2 ∨ n / 128 / 16 = 3 := by omega
  have hc : c < K ∧ (n / 128 / 16 = 3 → c < 8 * mbs k G) ∧ c / w = m / 128 ∧ c % w = n / 128 % 16 := by
    simp only [c, w, K]; rcases hq with h2 | h2 | h2 | h2 <;> rw [h2] <;> norm_num <;> omega
  let r := n / 128 / 16 * K + c
  have hK : 0 < K := by simp only [K]; omega
  have r1 : r / K = n / 128 / 16 := by simp only [r]; rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hc.1, Nat.add_zero]
  have r2 : r % K = c := by simp only [r]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc.1]
  have hr : r < 56 * mbs k G := by
    have h1 : c < 16 * mbs k G := hc.1
    change n / 128 / 16 * (16 * mbs k G) + c < _
    rcases hq with h3 | h3 | h3 | h3
    · rw [h3]; omega
    · rw [h3]; omega
    · rw [h3]; omega
    · have := hc.2.1 h3; rw [h3]; omega
  have hh : Here k (56 * pre k G + r) G := ⟨hG, by omega, by rw [pre]; omega⟩
  have hp := pre_mono (k := k) (show G + 1 ≤ 32 from hG)
  have e := hh.expert
  have hw : widOf k (56 * pre k G + r) = w := by unfold widOf inExpert; rw [e, Nat.add_sub_cancel_left]; change min 16 (56 - 16 * (r / K)) = _; rw [r1]
  refine ⟨56 * pre k G + r, by have := hh.hi; unfold tiles; omega, e, ?_, ?_⟩
  · unfold rowOf inExpert; rw [hw, e, Nat.add_sub_cancel_left]; change 128 * (r % K / w) + _ = _; rw [r2, hc.2.2.1]; omega
  · unfold tileX colOf inExpert; rw [hw, e, Nat.add_sub_cancel_left]; change 128 * (r / K * 16 + r % K % w) + _ = _; rw [r1, r2, hc.2.2.2]; omega

/-- Where the places of a store's tile are all apart, so are its list's. -/
theorem moved_nodup {X Y c o : Nat} {g s : Fp} (h : Moved k .out X Y c o g s) (hX : X + 64 ≤ 7168) (hl : g.length = 2048) : g.Nodup := by
  have key : ∀ a : Fin 16 × Fin 64 × Fin 2, ∃ (p : Fin 2048) (l : Loc), g[p.val]? = some l ∧ k.allocLoc 1 (Mat.out.addr k (Y + a.1) (X + a.2.1) a.2.2) = some l := fun a => by
    obtain ⟨p, l, h1, -, h3⟩ := h a.1 a.1.isLt a.2.1 a.2.1.isLt a.2.2 a.2.2.isLt
    exact ⟨⟨p, by rw [← hl]; exact (List.getElem?_eq_some_iff.1 h1).1⟩, l, h1, h3⟩
  choose f l h1 h2 using key
  have inj {a b : Fin 16 × Fin 64 × Fin 2} (hab : l a = l b) : a = b := by
    have := KLaunch.allocLoc_inj (h2 a) (hab ▸ h2 b)
    change Mat.out.base k + (Y + a.1.val) * (2 * 7168) + 2 * (X + a.2.1.val) + a.2.2.val = Mat.out.base k + (Y + b.1.val) * (2 * 7168) + 2 * (X + b.2.1.val) + b.2.2.val at this
    have a1 := a.1.isLt; have a2 := a.2.1.isLt; have a3 := a.2.2.isLt; have b1 := b.1.isLt; have b2 := b.2.1.isLt; have b3 := b.2.2.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega
  have finj : Function.Injective f := fun a b hab => inj (by have := h1 a; rw [hab, h1 b] at this; exact (Option.some.inj this).symm)
  have fsur : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).2 ⟨finj, by simp⟩).2
  rw [List.nodup_iff_injective_get]
  intro i j hij
  obtain ⟨a, ha⟩ := fsur ⟨i.val, by rw [← hl]; exact i.isLt⟩
  obtain ⟨b, hb⟩ := fsur ⟨j.val, by rw [← hl]; exact j.isLt⟩
  have ga := h1 a; have gb := h1 b
  rw [ha] at ga; rw [hb] at gb
  have e1 : g.get i = l a := by have := List.getElem?_eq_getElem i.isLt; rw [ga] at this; exact (Option.some.inj this).symm
  have e2 : g.get j = l b := by have := List.getElem?_eq_getElem j.isLt; rw [gb] at this; exact (Option.some.inj this).symm
  have := inj (e1.symm.trans (hij.trans e2))
  subst this
  exact Fin.ext (congrArg (fun q : Fin 2048 => q.val) (ha.symm.trans hb))

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' : Entry} {rc : Rec} {e e' a b w r f i0 i1 : E} {src : E} {y y' : Ev Loc} {l : Loc} {fp : Fp} {v : Val}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- The bytes that a store takes to the output: for each element of its tile, one value, the product where there is one. -/
theorem sent {ρ h : Nat} (hc : c < 148) (hg : ρ < 8 * its k c) (hh : h < 2) : ∃ e fp N, (∃ t x i i0 src, Doo t x i 0 (.issue .bulkGroup) i0 ∧ H.ev e = .unit i0 ⟨fp, .copy src⟩) ∧ H.wv e = .num N ∧ fp.Nodup ∧
    ∀ q1 < 16, ∀ q0 < 64, ∃ V < 2 ^ 16, (∀ b < 2, ∃ (p : Nat) (l : Loc), fp[p]? = some l ∧ k.allocLoc 1 (Mat.out.addr k (tileY k (c + 148 * (ρ / 8)) + 16 * (ρ % 8) + q1) (tileX k (c + 148 * (ρ / 8)) + 64 * h + q0) b) = some l ∧ (Val.num N).part 8 p = some (bits V (8 * b) 8)) ∧
      ∀ v, elemAt k (c + 148 * (ρ / 8)) (64 * h + q0) (16 * (ρ % 8) + q1) = some v → V = v := by
  obtain ⟨t, h1, h2⟩ := O.W.thread c (128 + Elected k c 4) hc (by have := elected_lt (k := k) c 4; omega)
  have hel := elected_lt (k := k) c 4
  have hw : wp t = 4 := by change t.2.val / 32 = 4; omega
  have hl : ln t = Elected k t.1 (wp t) := by rw [hw, h1]; change t.2.val % 32 = _; omega
  subst h1
  obtain ⟨mm, hm⟩ : ∃ mm, (⟨1, 64 * ρ + 19 + h, mm, .store (4096 * (ρ % 8 % 2) + 2048 * h) (tileX k (t.1 + 148 * (ρ / 8)) + 64 * h) (tileY k (t.1 + 148 * (ρ / 8)) + 16 * (ρ % 8))⟩ : Entry) ∈ plan t := by
    refine ⟨5 + 12 * ρ + 11, in3 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (by omega) hg ?_⟩
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    all_goals unfold step3 MoeGemmSecond.only; simp only [hw] at hl ⊢; simp [hl]
  obtain ⟨i, rc, hs⟩ := O.W.seen_all O.done O.X hm
  have hd := hs.is
  unfold Is at hd
  obtain ⟨g', s0, v0, hu, hown⟩ : ∃ (g' s0 : Fp) (v0 : Val), rc.unit = [[⟨s0, .read .weak (.feed .src) v0⟩, ⟨g', .copy 0⟩]] ∧ rc.own = [[.issue .bulkGroup]] := by
    cases hd with | store => exact ⟨_, _, _, rfl, rfl⟩
  obtain ⟨e, i0, b, he, hi0, name, hb⟩ := O.X.unit_event (t := t) (n := i) (u := 0) (j := 1) (O.rec_at hs) (b0 := ⟨g', .copy 0⟩) (by rw [hu]; rfl) (x := .issue .bulkGroup) (by simp [ownAt, O.rec_at hs, hown])
  obtain ⟨fp, op⟩ := b
  simp only [Access.mk.injEq] at hb
  obtain ⟨rfl, hb⟩ := hb
  cases op <;> simp [Op.mapR] at hb
  rename_i src
  have D : Doo t _ i 0 (.issue .bulkGroup) i0 := ⟨⟨_, hs⟩, hi0⟩
  obtain ⟨s, v, hsrc, hM, hlen, hsb⟩ := O.stored D rfl he
  have hrd : H.Reads src := by simp [Exec.Reads, acc?, hsrc, Op.reads]
  have hob : H.obj src = false := by simp [Exec.obj, acc?, hsrc, Op.obj]
  have hrv : H.rv src = v := by simp [Exec.rv, acc?, hsrc, Op.rv?]
  obtain ⟨N, hN⟩ := O.num hrd hob
  rw [hrv] at hN; subst hN
  have hXl : tileX k (t.1 + 148 * (ρ / 8)) + 128 ≤ 7168 := by
    obtain ⟨G, hG⟩ := tile_here (k := k) (c := t.1) (it := ρ / 8) (by omega)
    obtain ⟨m, r2, ω, X, Y, hT⟩ := hG.tile O.W.set
    rw [hT.x]; exact hT.low.1
  refine ⟨e, _, N, ⟨t, _, i, i0, src, D, he⟩, by rw [show H.wv e = H.rv src by simp [Exec.wv, he, acc?], hrv], moved_nodup hM (by omega) hlen, fun q1 hq1 q0 hq0 => ?_⟩
  have h82 : ρ % 8 % 2 = ρ % 2 := by omega
  rw [h82] at hM hsb
  -- where the read takes a byte of the element from
  have from_ (b : Nat) (hb : b < 2) : ∃ w, Play.Buf k d runs P ts H t.1 ρ (4096 * (ρ % 2) + 2048 * h + Mat.out.spot q1 q0 b) 0 w ∧ ∀ (p n : Nat), s[p]? = some (sm t.1 (4096 * (ρ % 2) + 2048 * h + Mat.out.spot q1 q0 b)) → Leaves H w (sm t.1 (4096 * (ρ % 2) + 2048 * h + Mat.out.spot q1 q0 b)) n → (Val.num N).part 8 p = some n := by
    obtain ⟨p, l, -, m2, -⟩ := hM q1 hq1 q0 hq0 b hb
    have hlt : Mat.out.spot q1 q0 b < 2048 := Mat.out.spot_lt hq1 hq0 hb
    have hfr : (H.fp src)[p]? = some (sm t.1 (4096 * (ρ % 2) + 2048 * h + Mat.out.spot q1 q0 b)) := by simp only [Exec.fp, hsrc]; exact m2
    obtain ⟨w, hrf⟩ := O.ha.wf.rf_total src _ hrd (List.mem_of_getElem? hfr)
    refine ⟨w, O.buffer_from (.send D rfl hw hl ⟨rfl, rfl⟩ hsrc hsb ⟨hh, by omega, by omega⟩) hg (by omega) hrf, fun p' n' hp' hn' => ?_⟩
    have := O.gets hrf hn' (q := p') (by simp only [Exec.fp, hsrc]; exact hp') hob
    rwa [O.bits_sm, hrv] at this
  obtain ⟨w0, hB0, g0⟩ := from_ 0 (by decide)
  obtain ⟨w1, hB1, g1⟩ := from_ 1 (by decide)
  obtain ⟨hB1', V, hV, hL, hval⟩ := O.rounded hc hg hq1 hq0 hh hB0
  obtain rfl := Play.Buf.inj O.W hB1 hB1'
  refine ⟨V, hV, fun b hb => ?_, hval⟩
  obtain ⟨p, l, m1, m2, m3⟩ := hM q1 hq1 q0 hq0 b hb
  refine ⟨p, l, m1, m3, ?_⟩
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · exact g0 p _ m2 (hL 0 (by decide))
  · exact g1 p _ m2 (hL 1 (by decide))

/-- A store's copy is the only write of its unit. -/
theorem one_store {fp' : Fp} {src' : E} (D : Doo t x i 0 (.issue .bulkGroup) i0) (he : H.ev e = .unit i0 ⟨fp, .copy src⟩) (he' : H.ev e' = .unit i0 ⟨fp', .copy src'⟩) (hl : H.In e l) (hl' : H.In e' l) : e = e' := by
  obtain ⟨rc, u, jj, b0, hwk⟩ := O.work D he
  have hop := O.W.act_of O.X hwk.seen D.ev
  have hd := hwk.seen.is
  unfold Is at hd
  have hu : ∃ s v g, rc.unit = [[(⟨s, .read .weak (.feed .src) v⟩ : Access Loc Nat .unit), ⟨g, .copy 0⟩]] := by
    unfold Act.op at hop
    split at hop <;> simp at hop
    rename_i ha
    rw [ha] at hd
    cases hd with | store => exact ⟨_, _, _, rfl⟩
  obtain ⟨s, v, g, hu⟩ := hu
  refine O.X.unit_write_unique (t := t) (n := i) (i := i0) (l := l) (O.rec_at hwk.seen) D.ev ?_ (by simp [issueOf, he]) (by simp [issueOf, he']) ?_ ?_ hl hl'
  · intro u j k' a b ha hb _ _ wa wb ra rb
    rw [hu] at ha hb
    rcases u with _ | u
    · rcases j with _ | _ | j <;> rcases k' with _ | _ | k' <;> simp at ha hb <;> (try rfl) <;> subst ha hb <;> exfalso <;> first | (simp [Op.writes] at wa; done) | (simp [Op.writes] at wb; done)
    · simp at ha
  · exact ⟨by simp [Exec.Writes, acc?, he, Op.writes], by simp [Exec.Reads, acc?, he, Op.reads]⟩
  · exact ⟨by simp [Exec.Writes, acc?, he', Op.writes], by simp [Exec.Reads, acc?, he', Op.reads]⟩

/-- **A complete run leaves the products.** -/
theorem result : Result k H := by
  intro G hG m hm n hn
  obtain ⟨i, hi, e1, e2, e3⟩ := placed O.W.set hG (m := m) (by unfold tiled; omega) hn
  have hit : i / 148 < its k (i % 148) := its_lt.2 (by rw [Nat.mod_add_div]; exact hi)
  obtain ⟨e, fp, N, ⟨t, x, i', i0, src, D, he⟩, hN, hnd, hs⟩ := O.sent (c := i % 148) (ρ := 8 * (i / 148) + m % 128 / 16) (h := n % 128 / 64) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
  obtain ⟨V, hV, hb, hval⟩ := hs (m % 16) (Nat.mod_lt _ (by decide)) (n % 64) (Nat.mod_lt _ (by decide))
  have a1 : (8 * (i / 148) + m % 128 / 16) / 8 = i / 148 ∧ (8 * (i / 148) + m % 128 / 16) % 8 = m % 128 / 16 := by omega
  rw [a1.1, a1.2, Nat.mod_add_div] at hb hval
  have hy : tileY k i + 16 * (m % 128 / 16) + m % 16 = G * M k + m := by unfold tileY; rw [e1]; omega
  have hx : tileX k i + 64 * (n % 128 / 64) + n % 64 = n := by omega
  rw [hy, hx] at hb
  obtain ⟨p0, l0, f0, g0, v0⟩ := hb 0 (by decide)
  obtain ⟨p1, l1, f1, g1, v1⟩ := hb 1 (by decide)
  have hfp : H.fp e = fp := by simp [Exec.fp, he]
  have hwe : H.Writes e := by simp [Exec.Writes, acc?, he, Op.writes]
  have hie : ¬H.IsInit e := by rintro ⟨_, _, h⟩; rw [he] at h; cases h
  have loc {l : Loc} (hl : l ∈ [l0, l1]) : H.In e l ∧ ∃ i o, l = .heap i o := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte g0; exact ⟨by rw [Exec.In, hfp]; exact List.mem_of_getElem? f0, _, _, h⟩
    · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte g1; exact ⟨by rw [Exec.In, hfp]; exact List.mem_of_getElem? f1, _, _, h⟩
  -- nothing else is written there
  have only_ {a : E} {l : Loc} (hl : l ∈ [l0, l1]) (ha : H.Writes a) (hal : H.In a l) (hi : ¬H.IsInit a) : a = e := by
    obtain ⟨hle, hh⟩ := loc hl
    have pe := (O.W.heap_at hie hle (.inl hh)).resolve_left fun h => h.1 hwe
    have pa := (O.W.heap_at hi hal (.inl hh)).resolve_left fun h => h.1 ha
    rcases Play.Puts.one O.W pe pa with h | ⟨⟨i1, h1, h2⟩, -⟩
    · exact h.symm
    · obtain ⟨ta, xa, ia, i2, fpa, qa, _, _, _, _, Da, _, _, _, _, _, _, _, hea, _⟩ := pa
      have h3 : i2 = i1 := by simpa [issueOf, hea] using h2
      have h4 : i0 = i1 := by simpa [issueOf, he] using h1
      subst h3 h4
      exact O.one_store D hea he hal hle
  refine ⟨[l0, l1], V, ?_, fun v => ?_, fun v hv => hval v ?_⟩
  · have g1' : k.allocLoc 1 (Mat.out.addr k (G * M k + m) n 0 + 1) = some l1 := g1
    have g0' : k.allocLoc 1 (Mat.out.addr k (G * M k + m) n 0) = some l0 := g0
    unfold bytesAt
    rw [show List.range 2 = [0, 1] from rfl]
    simp [List.mapM_cons, g0', g1']
  · have hsrc : ∀ a l, (l ∈ [l0, l1] ∧ H.Writes a ∧ H.In a l ∧ ∀ e', H.Writes e' → H.In e' l → ¬H.co a e') ↔ a = e ∧ l ∈ [l0, l1] := by
      intro a l
      constructor
      · rintro ⟨hl, ha, hal, hlast⟩
        refine ⟨?_, hl⟩
        by_contra hne
        by_cases hi : H.IsInit a
        · exact hlast e hwe (loc hl).1 (O.ha.wf.co_init _ _ hi hwe ⟨l, hal, (loc hl).1⟩ hne)
        · exact hne (only_ hl ha hal hi)
      · rintro ⟨rfl, hl⟩
        refine ⟨hl, hwe, (loc hl).1, fun e' he' hel hco => ?_⟩
        by_cases hi : H.IsInit e'
        · exact O.ha.co_cycle hco (O.ha.wf.co_init _ _ hi hwe ⟨l, hel, (loc hl).1⟩ (by rintro rfl; exact hie hi))
        · obtain rfl := only_ hl he' hel hi
          exact O.ha.wf.co_irrefl _ hco
    have hr := Exec.returns_slice (y := V) hsrc hN (by simpa using hV) (fun l hl => by obtain ⟨-, _, _, rfl⟩ := loc hl; exact O.bits_heap _ _) fun i l hl => by
      rw [hfp]
      have part_ {p p' b : Nat} (h1 : fp[p]? = some l) (h2 : (Val.num N).part 8 p = some (bits V (8 * b) 8)) (h3 : fp[p']? = some l) : (Val.num N).part 8 p' = (Val.num V).part 8 b := by
        obtain rfl : p' = p := by
          obtain ⟨x1, y1⟩ := List.getElem?_eq_some_iff.1 h1
          obtain ⟨x2, y2⟩ := List.getElem?_eq_some_iff.1 h3
          exact (List.Nodup.getElem_inj_iff hnd).1 (y2.trans y1.symm)
        exact h2
      rcases i with _ | _ | i <;> simp at hl
      · subst hl; exact ⟨⟨_, f0⟩, fun p hp => part_ f0 v0 hp⟩
      · subst hl; exact ⟨⟨_, f1⟩, fun p hp => part_ f1 v1 hp⟩
    exact ⟨hr.2 v, fun h => h ▸ hr.1⟩
  · unfold elemAt
    rw [e1, show 128 * rowOf k i + (16 * (m % 128 / 16) + m % 16) = m by omega, show tileX k i + (64 * (n % 128 / 64) + n % 64) = n by omega, if_pos hm]
    exact hv
end Over

/-- **What the kernel computes**, on every launch that the contract admits. -/
theorem results : Results := by
  intro k d dec hc hadm runs hi E G he ha
  have h : Setup k d := ⟨hc, hadm, Decoded.of dec⟩
  have hr := hi.runs (defined h) he ha
  obtain ⟨P, Q, ts, F', z, W, hP, -, hL⟩ := plays h hr he ha
  refine ⟨fun e l hw hne hl hb => ?_, fun hC => ?_⟩
  · have hk : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j := by
      cases l <;> simp only [Loc.ByteAt] at hb
      · subst hb; exact .inr ⟨_, _, rfl⟩
      · exact .inl ⟨_, _, rfl⟩
    obtain ⟨t, x, i, i0, fp, q, ρ, h', rc, b1, -, -, -, -, -, -, hρ, hh, -, ⟨q1, hq1, j, hj, hloc⟩, -⟩ := (W.heap_at hne hl hk).resolve_left fun h => h.1 hw
    obtain ⟨g, hG⟩ := tile_here (k := k) (c := t.1) (it := ρ / 8) (by omega)
    obtain ⟨μ, r, ω, X, Y, hT⟩ := hG.tile h
    have h1 := hT.low; have h2 := hT.eY
    rw [hT.x, hT.y] at hloc
    refine ⟨g, hG.lt, 128 * (r % (16 * μ) / ω) + 16 * (ρ % 8) + q1, by omega, X + 64 * h' + j / 2, by omega, j % 2, Nat.mod_lt _ (by decide), ?_⟩
    rw [← hloc]
    refine congrArg (k.allocLoc 1) ?_
    change Mat.out.base k + (g * M k + (128 * (r % (16 * μ) / ω) + 16 * (ρ % 8) + q1)) * (2 * 7168) + 2 * (X + 64 * h' + j / 2) + j % 2 = _
    have e : 2 * (X + 64 * h' + j / 2) + j % 2 = 2 * (X + 64 * h') + j := by omega
    rw [h2, Nat.add_assoc, e]
    omega
  · obtain ⟨hF, -⟩ := W.right he hr hP hL
    exact Over.result ⟨W, he, hP, hL hC, hF⟩

#print axioms results
end Lachesis.MoeGemmSecond
