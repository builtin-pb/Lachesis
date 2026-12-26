import Kernels.MoeGemmSecond.Whole
import Proofs.Kit.Value.Transfer

/-! # Which write a read takes its bytes from

In a complete execution the uses of a place are in order, so a read's bytes come from the last write before it in the plan: a stage's bytes from its step's copy, or from the lane that turned them; a store buffer's from its round's matrix stores; a cell's from the product before, or its step's copy of scales.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- A complete admitted execution, with its threads' paths on their plans. -/
structure Over (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (P Q : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) (z : Thread k → State) : Prop where
  W : Play k d runs runs H P Q ts F' z
  X : (k.prog d).Executes runs H
  whole : ∀ t, P t = runs t
  done : Play.Done k d runs F' z
  fed : H.Fed
  fine : ¬H.Wrong

/-- Event `e` leaves number `n` at place `l`. -/
def Leaves {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) (l : Loc) (n : Nat) : Prop := ∃ p : Nat, (H.fp e)[p]? = some l ∧ (H.wv e).part (H.space l).bits p = some n

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' : Entry} {e e' a b w r f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem ha : H.Admitted := O.W.ha
theorem bits_sm (c o : Nat) : (H.space (sm c o)).bits = 8 := by rw [(O.W.sp_sm c o).1]; rfl
theorem bits_cell (c r q : Nat) : (H.space (.cell c r q)).bits = 32 := by rw [(O.W.space_ _).1]; rfl
theorem bits_heap (i o : Nat) : (H.space (.heap i o)).bits = 8 := by rw [(O.W.space_ _).1]; rfl

/-- What a write leaves, a read that takes it gets. -/
theorem gets (hrf : H.rf w l r) (hg : Leaves H w l n) (hq : (H.fp r)[q]? = some l) (ho : H.obj r = false) : (H.rv r).part (H.space l).bits q = some n := by
  obtain ⟨p, h1, h2⟩ := hg
  obtain ⟨m, hm⟩ := O.fed.value O.ha (O.ha.wf.rf_wf _ _ _ hrf).2.1 ho
  exact Delivers.value ⟨l, p, hrf, h1, hq, rfl, h2⟩ O.ha (by rw [hm]; rfl)

theorem num (hr : H.Reads r) (ho : H.obj r = false) : ∃ n, H.rv r = .num n := O.fed.value O.ha hr ho

/-- A read's source is neither after it nor before a write that the read comes after. -/
theorem source (hrf : H.rf w l r) (hl : H.In a l) (hw : H.Writes a) (hi : ¬H.IsInit a) (hne : a ≠ r) (hc : H.Cause a r) : ¬H.IsInit w ∧ ¬H.Cause r w ∧ (w ≠ a → ¬H.Cause w a) := by
  obtain ⟨hw', -, hwl, -⟩ := O.ha.wf.rf_wf _ _ _ hrf
  refine ⟨fun h => O.ha.no_read_init hrf h hw hl hi hne hc, O.ha.not_cause_rf hrf, fun h h' => ?_⟩
  exact O.ha.no_read_overwritten hrf hw hl (Ne.symm h) hne hc (O.ha.co_of_cause hw' hw ⟨l, hwl, hl⟩ h h')

/-! ## The host's bytes -/

theorem from_host (hg : Given k d l) (hrf : H.rf w l r) : ∃ n, H.wv w = .num n ∧ k.init d l = .num n ∧ H.fp w = [l] := by
  obtain ⟨hw, -, hwl, -⟩ := O.ha.wf.rf_wf _ _ _ hrf
  have hi : H.IsInit w := by
    by_contra hi
    rcases O.W.heap_at hi hwl (.inl hg.1) with h | h
    · exact h.1 hw
    · exact out_given (Play.Puts.out O.W h) hg
  obtain ⟨n, hn⟩ := hg.2.1
  refine ⟨n, by rw [O.W.init_val hi hwl, hn], hn, ?_⟩
  obtain ⟨z, v, hz⟩ := hi
  have : l = z := by simpa [Exec.In, Exec.fp, hz] using hwl
  simp [Exec.fp, hz, this]

/-! ## A stage's bytes -/

/-- The turned scales are stored. -/
theorem turn_ex (hc : c < 148) (hg : g < 16 * its k c) (h4 : g % 4 = 0) (hβ : β = 2 ∨ β = 3) (hR : Rg β (g % 8) p) : ∃ a, Play.Stg k d runs P ts H c g β 2 a ∧ H.In a (sm c p) := by
  obtain ⟨-, -, hR1, hR2⟩ := hR
  have h512 : lenB β = 512 := by rcases hβ with rfl | rfl <;> rfl
  rw [h512] at hR2
  obtain ⟨u, hu, hu2⟩ := O.W.thread c (64 + (p - offB β (g % 8)) / 16) hc (by omega)
  have hw : wp u = 2 := by change u.2.val / 32 = 2; omega
  have hl : ln u = (p - offB β (g % 8)) / 16 := by change u.2.val % 32 = _; omega
  subst hu
  obtain ⟨mm, hm⟩ : ∃ mm, (⟨1, 64 * g + 6 * (β - 1), mm, .stv fun q => offB β (g % 8) + 16 * q⟩ : Entry) ∈ plan u := by
    rcases hβ with rfl | rfl
    · exact ⟨_, in2 k u.1 (wp u) _ hw hg (y := ⟨1, 64 * g + 6, 6 + 2 * (g / 4) + 1, .stv fun q => sfaAt (g % 8) + 16 * q⟩) (by unfold step2; simp [h4])⟩
    · exact ⟨_, in2 k u.1 (wp u) _ hw hg (y := ⟨1, 64 * g + 12, 6 + 2 * (g / 4) + 2, .stv fun q => sfbAt (g % 8) + 16 * q⟩) (by unfold step2; simp [h4])⟩
  obtain ⟨i, rc, hs⟩ := O.W.seen_all O.done O.X hm
  have hd := hs.is
  unfold Is at hd
  let jj := (p - offB β (g % 8)) / 4 % 4
  obtain ⟨n, hn⟩ : ∃ n, (rc.own[0]?).bind (·[jj]?) = some (.acc ⟨by_ u.1 (offB β (g % 8) + 16 * ln u + 4 * jj) 4, .write .weak n⟩) := by
    cases hd with
    | @stv _ vs hv =>
      have : jj < 4 := Nat.mod_lt _ (by decide)
      refine ⟨vs[jj]'(by omega), ?_⟩
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨(jj, vs[jj]'(by omega)), List.getElem?_zip_eq_some.2 ⟨List.getElem?_range this, List.getElem?_eq_getElem (by omega)⟩, rfl⟩
  obtain ⟨a, D⟩ := O.W.do_ O.X hs hn
  refine ⟨a, .turn D rfl hw hβ ⟨rfl, rfl⟩ h4 ⟨jj, Nat.mod_lt _ (by decide), rfl⟩, ?_⟩
  simp only [Exec.In, Exec.fp, D.ev, Ev.fp]
  exact mem_by.2 ⟨p, rfl, by omega, by omega⟩

/-- **A read of a stage's bytes takes them from its own step's copy**, or, where they are scales that the products' warp reads, from the lanes that turned them. -/
theorem stage_from (h : Play.Stg k d runs P ts H c g β κ r) (hκ : κ = 1 ∨ κ = 3) (hc : c < 148) (hg : g < 16 * its k c) (hR : Rg β (g % 8) p) (hl : H.In r (sm c p)) (hrf : H.rf w (sm c p) r) :
    Play.Stg k d runs P ts H c g β (if κ = 3 ∧ β ≤ 3 then 2 else 0) w := by
  have hβ := hR.2.1
  have h4 : β ≤ 3 → g % 4 = 0 := by
    intro hb; cases h with
    | copy _ _ _ _ _ h4 => exact h4 hb
    | load _ _ _ _ _ h4 => exact h4
    | turn _ _ _ _ _ h4 => exact h4
    | use _ _ _ _ _ _ h4 => exact h4 hb
  obtain ⟨hw, hrd, hwl, -⟩ := O.ha.wf.rf_wf _ _ _ hrf
  -- the write that should be read
  obtain ⟨a, ha, hla⟩ : ∃ a, Play.Stg k d runs P ts H c g β (if κ = 3 ∧ β ≤ 3 then 2 else 0) a ∧ H.In a (sm c p) := by
    split
    · rename_i hh; exact O.turn_ex hc hg (h4 hh.2) (by omega) hR
    · obtain ⟨a, ha⟩ := Play.Stg.source O.W h O.X hκ hc hg hβ
      refine ⟨a, ha, ?_⟩
      cases ha with | copy D _ _ _ _ _ he hf => simp only [Exec.In, Exec.fp, he]; exact (hf _).2 (mem_by.2 ⟨p, rfl, hR.2.2.1, hR.2.2.2⟩)
  generalize hκe : (if κ = 3 ∧ β ≤ 3 then 2 else 0) = κe at ha ⊢
  have hk : κe < κ ∧ (κe = 0 ∨ κe = 2) := by split at hκe <;> omega
  have hwa : H.Writes a := by
    cases ha with
    | copy _ _ _ _ _ _ he => simp [Exec.Writes, acc?, he, Op.writes]
    | turn D => simp [Exec.Writes, acc?, D.ev, Op.writes]
    | load | use => omega
  have hia : ¬H.IsInit a := by
    cases ha with
    | copy _ _ _ _ _ _ he => rintro ⟨_, _, h⟩; rw [he] at h; cases h
    | turn D => exact not_init_own D.ev
    | load | use => omega
  have hne : a ≠ r := by rintro rfl; have := (Play.Stg.data O.W h).2.2.2 hwa; omega
  have hca := Play.Stg.lt O.W ha h rfl (by omega) (by omega) hc hg hg hβ hne (.inr ⟨rfl, hk.1⟩)
  obtain ⟨s1, s2, s3⟩ := O.source hrf hla hwa hia hne hca
  obtain ⟨-, ⟨hp, -⟩ | ⟨g', hg', β', hβ', κ', hκ', h', hR'⟩⟩ := O.W.shared_at (by
    have h1 := hR.2.2.2; have h2 := hR.1
    unfold offB lenB tokAt wtAt sfaAt sfbAt at h1; split at h1 <;> (try split at h1) <;> (try split at h1) <;> (try split at h1) <;> (try split at h1) <;> omega) s1 hwl
  · have := hR.big; omega
  obtain ⟨rfl, hs8⟩ := Rg.inj hR hR'
  have hwk := (Play.Stg.data O.W h').2.2.2 hw
  have h5 : β ≤ 3 ∨ κ' ≠ 2 := by
    by_contra hh
    cases h' <;> omega
  by_cases hwa' : w = a
  · rw [hwa']; exact ha
  by_cases heq : g' = g ∧ κ' = κe
  · obtain ⟨rfl, rfl⟩ := heq; exact h'
  exfalso
  by_cases hlt : g' < g ∨ g' = g ∧ κ' < κe
  · exact s3 hwa' (Play.Stg.lt O.W h' ha hs8.symm hκ' (by omega) hc hg' hg hβ hwa' (by omega))
  · exact s2 (Play.Stg.lt O.W h h' hs8 (by omega) hκ' hc hg hg' hβ (by rintro rfl; have := (Play.Stg.data O.W h).2.2.2 hw; omega) (by split at hκe <;> omega))

/-! ## A store buffer's bytes -/

/-- **A send takes its bytes from its own round's stores.** -/
theorem buffer_from (h : Play.Buf k d runs P ts H c g p 1 r) (hg : g < 8 * its k c) (hp : p < 8192) (hrf : H.rf w (sm c p) r) : Play.Buf k d runs P ts H c g p 0 w := by
  obtain ⟨hw, hrd, hwl, -⟩ := O.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨a, ha⟩ := Play.Buf.source O.W h hg
  have hla := (Play.Buf.lc O.W ha).2
  have ha' : H.Writes a ∧ ¬H.IsInit a := by cases ha with | mat D => exact ⟨by simp [Exec.Writes, acc?, D.ev, Op.writes], not_init_own D.ev⟩
  have nr {e : E} (he : H.Writes e) : e ≠ r := by rintro rfl; have := (Play.Buf.data O.W h).2.2.2 he; omega
  obtain ⟨s1, s2, s3⟩ := O.source hrf hla ha'.1 ha'.2 (nr ha'.1) (Play.Buf.lt O.W ha h hg (nr ha'.1) (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl))
  obtain ⟨-, ⟨-, g', hg', κ', hκ', h'⟩ | ⟨g', -, β, -, κ', -, -, hR'⟩⟩ := O.W.shared_at (by omega) s1 hwl
  swap
  · have := hR'.big; omega
  obtain rfl := (Play.Buf.data O.W h').2.2.2 hw
  by_cases hwa : w = a
  · rw [hwa]; exact ha
  rcases Nat.lt_trichotomy g' g with hlt | rfl | hlt
  · exact (s3 hwa (Play.Buf.lt O.W h' ha hg hwa (.inl hlt) (.inl rfl))).elim
  · exact h'
  · exact (s2 (Play.Buf.lt O.W h h' hg' (nr hw).symm (.inl hlt) (.inr rfl))).elim

/-! ## The cells -/

/-- Event `e` is in block `c`'s unit of the `j`-th product of step `g`. -/
def InProd (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g j : Nat) (e : E) (b : Access Loc E .unit) : Prop :=
  ∃ (t : Thread k) (x : Entry) (i : Nat) (i0 : E), Do k d runs P ts H t x i 0 (.issue (.mma (128 * (g / 16 % 2)) (256, 128))) i0 ∧ wp t = 1 ∧ Lead t ∧ t.1.val = ld c ∧ g < 16 * its k c ∧ (x.ph = 1 ∧ x.n = 64 * g + 12 + j ∧ j < 4) ∧ H.ev e = .unit i0 b

/-- Event `e` is that product's write of block `c`'s sums. -/
def SumW (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g j : Nat) (e : E) : Prop :=
  ∃ b, InProd k d runs P ts H c g j e b ∧ (∃ n, b.op = .write .weak n) ∧ ∀ l, l ∈ b.fp ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * (g / 16 % 2) + q)

set_option quotPrecheck false in
local notation "Celt" => Play.Cel k d runs P ts H

/-- A read of a cell takes it from `a`, if every other write there is before `a`, after the read, of its own unit, or as good. -/
theorem cell_from {Good : E → Prop} {R : Nat} (hr : IsUnit H r) (ha : Celt c R q a) (hua : IsUnit H a) (hwa : H.Writes a) (hla : H.In a (.cell c R q)) (hne : a ≠ r) (hca : H.BaseCause a r) (hrf : H.rf w (.cell c R q) r)
    (oth : ∀ e, Celt c R q e → H.Writes e → H.In e (.cell c R q) → e ≠ a → e ≠ r → IsUnit H e → H.BaseCause e a ∨ H.BaseCause r e ∨ H.Dep r e ∨ Good e) : w = a ∨ Good w := by
  have hf : ∀ c < 148, ∀ p < 212992, H.FedAt (sm c p) := fun c _ p _ => O.fed _
  obtain ⟨hw, -, hwl, hrl⟩ := O.ha.wf.rf_wf _ _ _ hrf
  have ni {e : E} (h : IsUnit H e) : ¬H.IsInit e := by obtain ⟨_, _, h⟩ := h; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
  obtain ⟨hc, hR, hq, -⟩ := O.W.cel_at O.whole (ni hua) hla
  have cs {e f : E} (h1 : ¬H.IsInit e) (h2 : ¬H.IsInit f) (h3 : H.In e (.cell c R q)) (h4 : H.In f (.cell c R q)) (h : H.BaseCause e f) (h5 : e ≠ f) := O.W.cel_cause O.X O.whole hc hR h1 h2 h3 h4 hf h h5
  obtain ⟨s1, s2, s3⟩ := O.source hrf hla hwa (ni hua) hne (cs (ni hua) (ni hr) hla hrl hca hne)
  obtain ⟨-, -, -, hC⟩ := O.W.cel_at O.whole s1 hwl
  by_cases hwa' : w = a
  · exact .inl hwa'
  by_cases hwr : w = r
  · subst hwr
    exact (O.ha.noThinAir w (.single (.inr (.inr ⟨_, hrf⟩)))).elim
  rcases O.W.cel_kind hC with hu | ⟨t, x, i, j, n, v, p, D, hq', hj, h0, hct⟩ | ⟨t, x, i, v, p, D, hq', h0, hct⟩
  · rcases oth w hC hw hwl hwa' hwr hu with h | h | h | h
    · exact (s3 hwa' (cs s1 (ni hua) hwl hla h hwa')).elim
    · exact (s2 (cs (ni hr) s1 hrl hwl h (Ne.symm hwr))).elim
    · exact (O.ha.noThinAir w (.tail (.single (.inr (.inr ⟨_, hrf⟩))) (.inr h))).elim
    · exact .inr h
  · exact (s3 hwa' (cs s1 (ni hua) hwl hla (O.W.cel_first ha hua D hq' hct) hwa')).elim
  · obtain ⟨-, -, -, hCr⟩ := O.W.cel_at O.whole (ni hr) hrl
    exact (s2 (cs (ni hr) s1 hrl hwl (O.W.cel_last hCr hr D hq' rfl hct) (Ne.symm hwr))).elim

theorem SumW.cel {R : Nat} (h : SumW k d runs P ts H c g j e) (hl : H.In e (.cell c R q)) : Celt c R q e ∧ IsUnit H e ∧ H.Writes e ∧ 128 * (g / 16 % 2) ≤ q ∧ q < 128 * (g / 16 % 2) + 128 := by
  obtain ⟨b, ⟨t, x, i, i0, D, hw, hlead, hc, hg, hn, he⟩, ⟨n, hop⟩, hf⟩ := h
  have hq : 128 * (g / 16 % 2) ≤ q ∧ q < 128 * (g / 16 % 2) + 128 := by
    have := (hf _).1 (show Loc.cell c R q ∈ b.fp by simpa [Exec.In, Exec.fp, he] using hl)
    obtain ⟨_, _, q', _, h⟩ := this; cases h; omega
  exact ⟨.sum D hw hlead hc hg hn he hq (.inl ⟨n, hop⟩) hf, ⟨_, _, he⟩, by simp [Exec.Writes, acc?, he, hop, Op.writes], hq⟩

/-- The entry of a product. -/
theorem prod_mem (hc : c < 148) (hg : g < 16 * its k c) (hj : j < 4) : ∃ t : Thread k, t.1.val = ld c ∧ wp t = 1 ∧ Lead t ∧ (⟨1, 64 * g + 12 + j, 6 + 8 * g + g / 16 + 5, .mma (g % 8) (g / 16 % 2) (decide (4 * (g % 16) + j ≠ 0)) (4 * (g % 16) + j)⟩ : Entry) ∈ plan t := by
  have h := elected_lt (k := k) (ld c) 1
  obtain ⟨t, h1, h2⟩ := O.W.thread (ld c) (32 + Elected k (ld c) 1) (by unfold ld; omega) (by omega)
  have hw : wp t = 1 := by change t.2.val / 32 = 1; omega
  have hl : ln t = Elected k t.1 (wp t) := by rw [hw, h1]; change t.2.val % 32 = _; omega
  refine ⟨t, h1, hw, hl, in1 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw (by rw [h1]; unfold ld; omega) (g := g) (by rw [O.W.its_c h1]; exact hg) ?_⟩
  have e : decide (4 * (g % 16) + j ≠ 0) = if j = 0 then decide (g % 16 ≠ 0) else true := by
    split
    · subst j; exact decide_eq_decide.2 (by omega)
    · exact decide_eq_true (by omega)
  rw [e]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals unfold step1 step1b MoeGemmSecond.only; simp [hl]

theorem sum_ex {R : Nat} (hc : c < 148) (hg : g < 16 * its k c) (hj : j < 4) (hR : R < 128) (hq : 128 * (g / 16 % 2) ≤ q ∧ q < 128 * (g / 16 % 2) + 128) : ∃ a, SumW k d runs P ts H c g j a ∧ H.In a (.cell c R q) := by
  obtain ⟨t, h1, h2, h3, hm⟩ := O.prod_mem hc hg hj
  obtain ⟨i, rc, hs⟩ := O.W.seen_all O.done O.X hm
  obtain ⟨e, i0, b, b0, ⟨n, hop, hf⟩, D, he, hfp, -, hw⟩ := O.W.mma_ev O.X hs rfl (h := c - ld c) (by unfold ld; omega) (R := fun b0 => ∃ n, b0.op = .write .weak n ∧ ∀ l, l ∈ b0.fp ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * (g / 16 % 2) + q)) fun U hU => by
    obtain ⟨rs, ds, n, rfl, -, hds, -⟩ := hU.parts
    refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), n, rfl, ?_⟩
    rw [show ld t.1 + (c - ld c) = c by rw [h1, ld_idem]; unfold ld; omega] at hds
    exact hds
  refine ⟨e, ⟨b, ⟨t, _, i, i0, D, h2, h3, h1, hg, ⟨rfl, rfl, hj⟩, he⟩, ⟨n, hw _ _ hop⟩, by rw [hfp]; exact hf⟩, ?_⟩
  simp only [Exec.In, Exec.fp, he, hfp]
  exact (hf _).2 ⟨R, hR, q - 128 * (g / 16 % 2), by omega, by congr 1; omega⟩

/-- Two events of one product on one cell are of one unit. -/
theorem same_unit {b1 b2 : Access Loc E .unit} {R : Nat} (h1 : InProd k d runs P ts H c g j e b1) (h2 : InProd k d runs P ts H c g j e' b2) (l1 : H.In e (.cell c R q)) (l2 : H.In e' (.cell c R q)) : H.SameUnit e e' := by
  obtain ⟨t, x, i, i0, D, hw, hl, hc, hg, hn, he⟩ := h1
  obtain ⟨t', x', i', i0', D', hw', hl', hc', hg', hn', he'⟩ := h2
  obtain rfl : t = t' := O.W.lead_ext hl hl' (hc.trans hc'.symm) (hw.trans hw'.symm)
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  obtain ⟨rfl, rfl, rfl⟩ := O.W.once hs hs' (by unfold Entry.key; rw [hn.1, hn'.1, hn.2.1, hn'.2.1])
  obtain ⟨u, u', j, j', b0, b0', g1, g2, f1, f2, hi⟩ := O.W.unit_same hs e1 he e2 he'
  have hop := O.W.act_of O.X hs e1
  have m1 : Loc.cell c R q ∈ b0.fp := by rw [← f1]; simpa [Exec.In, Exec.fp, he] using l1
  have m2 : Loc.cell c R q ∈ b0'.fp := by rw [← f2]; simpa [Exec.In, Exec.fp, he'] using l2
  have huu : u = u' := by
    unfold Act.op at hop
    split at hop <;> simp at hop
    rename_i ha
    rw [ha] at g1 g2
    have := O.W.uacc_mma g1 m1; have := O.W.uacc_mma g2 m2; omega
  have := hi huu; subst this
  exact ⟨_, by simp [issueOf, he]; rfl, by simp [issueOf, he']⟩

/-- Products into the same sums follow each other. -/
theorem prod_lt {b1 b2 : Access Loc E .unit} (h1 : InProd k d runs P ts H c g j e b1) (h2 : InProd k d runs P ts H c g' j' e' b2) (hpar : g / 16 % 2 = g' / 16 % 2) (hlt : 4 * g + j < 4 * g' + j')
    (hop : (b1.op.operand? = none ∧ (b2.op.operand? = none ∨ b2.op.operand? = some .acc)) ∨ (b1.op.operand? = some .acc ∧ b2.op.operand? = none)) : H.BaseCause e e' := by
  obtain ⟨t, x, i, i0, D, hw, hl, hc, hg, hn, he⟩ := h1
  obtain ⟨t', x', i', i0', D', hw', hl', hc', hg', hn', he'⟩ := h2
  obtain rfl : t = t' := O.W.lead_ext hl hl' (hc.trans hc'.symm) (hw.trans hw'.symm)
  exact (O.W.piped D D' (Play.lt_at hn.1 hn'.1 (by omega)) he he' (by rcases hop with ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h, h', hpar] <;> simp [pipes]) nofun).reach

/-- What writes a cell of the sums is a product's write. -/
theorem cel_sum {R : Nat} (hC : Celt c R q e) (hu : IsUnit H e) (hw : H.Writes e) (hq : q < 256) : ∃ g j, SumW k d runs P ts H c g j e ∧ g < 16 * its k c ∧ j < 4 := by
  cases hC with
  | grant D => obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
  | free D => obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
  | @sum t x i i0 g j b D hw1 hl hc hg hn he hq' hb hf =>
    refine ⟨g, j, ⟨b, ⟨t, x, i, i0, D, hw1, hl, hc, hg, hn, he⟩, ?_, hf⟩, hg, hn.2.2⟩
    rcases hb with h | ⟨-, v, h⟩
    · exact h
    · simp [Exec.Writes, acc?, he, h, Op.writes] at hw
  | scale _ _ _ _ _ _ _ hq' => omega
  | cp _ _ _ _ _ _ _ _ hq' => unfold Play.colOfB at hq'; omega
  | load D _ _ _ _ he => simp [Exec.Writes, acc?, he, Op.writes] at hw

/-- **A product takes the sum so far from the product before.** -/
theorem acc_from {b : Access Loc E .unit} {v : Val} {R : Nat} (hc : c < 148) (hR : R < 128) (h : InProd k d runs P ts H c g j r b) (hop : b.op = .read .weak (.feed .acc) v) (hl : H.In r (.cell c R q)) (hq : 128 * (g / 16 % 2) ≤ q ∧ q < 128 * (g / 16 % 2) + 128)
    (hgg : 4 * g' + j' + 1 = 4 * g + j ∧ g' / 16 = g / 16 ∧ j' < 4) (hrf : H.rf w (.cell c R q) r) : SumW k d runs P ts H c g' j' w := by
  have hg : g < 16 * its k c := by obtain ⟨_, _, _, _, -, -, -, -, hg, -⟩ := h; exact hg
  have hrr : b.op.operand? = some .acc := by rw [hop]; rfl
  have hur : IsUnit H r := by obtain ⟨_, _, _, _, -, -, -, -, -, -, he⟩ := h; exact ⟨_, _, he⟩
  have hrd : ¬H.Writes r := by obtain ⟨_, _, _, _, -, -, -, -, -, -, he⟩ := h; simp [Exec.Writes, acc?, he, hop, Op.writes]
  obtain ⟨a, ha, hla⟩ := O.sum_ex hc (g := g') (j := j') (by omega) hgg.2.2 hR (q := q) (by rw [hgg.2.1]; exact hq)
  obtain ⟨ca, ua, wa, -⟩ := SumW.cel O ha hla
  obtain ⟨ba, pa, ⟨na, oa⟩, -⟩ := id ha
  have oa' : ba.op.operand? = none := by rw [oa]; rfl
  refine (O.cell_from (Good := SumW k d runs P ts H c g' j') hur ca ua wa hla (by rintro rfl; exact hrd wa) (O.prod_lt pa h (by rw [hgg.2.1]) (by omega) (.inl ⟨oa', .inr hrr⟩)) hrf fun e hC hw hle hne hner hu => ?_).elim (fun h => h ▸ ha) id
  obtain ⟨g1, j1, hs, hg1, hj1⟩ := O.cel_sum hC hu hw (by omega)
  obtain ⟨-, -, -, hq1⟩ := SumW.cel O hs hle
  obtain ⟨be, pe, ⟨ne, oe⟩, -⟩ := id hs
  have oe' : be.op.operand? = none := by rw [oe]; rfl
  rcases Nat.lt_trichotomy (4 * g1 + j1) (4 * g' + j') with h1 | h1 | h1
  · exact .inl (O.prod_lt pe pa (by rw [hgg.2.1]; omega) h1 (.inl ⟨oe', .inl oa'⟩))
  · obtain ⟨rfl, rfl⟩ : g1 = g' ∧ j1 = j' := by omega
    exact .inr (.inr (.inr hs))
  · by_cases h2 : 4 * g1 + j1 = 4 * g + j
    · obtain ⟨rfl, rfl⟩ : g1 = g ∧ j1 = j := by have : j < 4 := by obtain ⟨_, _, _, _, -, -, -, -, -, hn, -⟩ := h; exact hn.2.2
                                                omega
      exact .inr (.inr (.inl (.inl ⟨O.same_unit h pe hl hle, hrd, hw⟩)))
    · exact .inr (.inl (O.prod_lt h pe (by omega) (by omega) (.inr ⟨hrr, oe'⟩)))

/-- **A warp that stores takes a tile's sums from its last product.** -/
theorem load_from {R h : Nat} {v : Val} (D : Doo t x i 0 (.issue .tcLd) i0) (hw : 3 < wp t) (hc : t.1.val = c) (hg : g < 8 * its k c) (hn : x.ph = 1 ∧ x.n = 64 * g + 5 + o + 4 * h ∧ o < 2 ∧ h < 2) (he : H.ev r = .unit i0 ⟨[.cell c R q], .read .weak (.feed .tmem) v⟩)
    (hR : R < 128) (hq : 128 * (g / 8 % 2) ≤ q ∧ q < 128 * (g / 8 % 2) + 128) (hrf : H.rf w (.cell c R q) r) : SumW k d runs P ts H c (16 * (g / 8) + 15) 3 w := by
  have hct : c < 148 := by rw [← hc]; exact O.W.set.cta t
  have hrd : ¬H.Writes r := by simp [Exec.Writes, acc?, he, Op.writes]
  obtain ⟨a, ha, hla⟩ := O.sum_ex hct (g := 16 * (g / 8) + 15) (j := 3) (by omega) (by decide) hR (q := q) (by rw [show (16 * (g / 8) + 15) / 16 = g / 8 by omega]; exact hq)
  obtain ⟨ca, ua, wa, -⟩ := SumW.cel O ha hla
  obtain ⟨ba, pa, ⟨na, oa⟩, -⟩ := id ha
  have before {e : E} {b1 : Access Loc E .unit} {g1 j1 : Nat} (h1 : InProd k d runs P ts H c g1 j1 e b1) (h2 : b1.op.obj = false) (h3 : g1 / 16 ≤ g / 8) (h4 : g1 / 16 % 2 = g / 8 % 2) : H.BaseCause e r := by
    obtain ⟨t', x', i', i0', D', hw', hl', hc', hg', hn', he'⟩ := h1
    obtain ⟨⟨q1, hq1, hp1⟩, -⟩ := O.W.tile_open D hc hw hg ⟨hn.1, by omega⟩
    rw [← h4] at hq1
    exact ((O.W.worked (it := g1 / 16) D' hw' hl' rfl ⟨hn'.1, by omega⟩ he' h2 hq1 (by omega) hc').path hp1).path (Play.edge he rfl)
  refine (O.cell_from (Good := SumW k d runs P ts H c (16 * (g / 8) + 15) 3) ⟨_, _, he⟩ ca ua wa hla (by rintro rfl; exact hrd wa) (before pa (by rw [oa]; rfl) (by omega) (by omega)) hrf fun e hC hwe hle hne hner hu => ?_).elim (fun h => h ▸ ha) id
  obtain ⟨g1, j1, hs, hg1, hj1⟩ := O.cel_sum hC hu hwe (by omega)
  obtain ⟨-, -, -, hq1⟩ := SumW.cel O hs hle
  obtain ⟨be, pe, ⟨ne, oe⟩, -⟩ := id hs
  rcases Nat.lt_trichotomy (4 * g1 + j1) (4 * (16 * (g / 8) + 15) + 3) with h1 | h1 | h1
  · exact .inl (O.prod_lt pe pa (by omega) h1 (.inl ⟨by rw [oe]; rfl, .inl (by rw [oa]; rfl)⟩))
  · obtain ⟨rfl, rfl⟩ : g1 = 16 * (g / 8) + 15 ∧ j1 = 3 := by omega
    exact .inr (.inr (.inr hs))
  · right; left
    obtain ⟨t', x', i', i0', D', hw', hl', hc', hg', hn', he'⟩ := pe
    obtain ⟨⟨q1, hq2, hp1⟩, -⟩ := O.W.sum_open D' rfl hw' hc' hg' ⟨hn'.1, by omega⟩
    obtain ⟨xa, ia, a1, y1, h2, h3, Da, hy, hp2⟩ := O.W.heard_tempty (u := t) (j := g / 8 / 2) hq2 (by omega) (by rw [hc]) hw
    have hb9 := O.W.past_big (k := k) (d := d) t.1
    exact ((O.W.load_over D hw (by rw [hc]; exact hg) hn he Da hy (by unfold Entry.at_ Entry.key; rw [h2, h3]; omega)).path (hp2.trans hp1)).path (Play.edge he' (by rw [oe]; rfl))

/-- Event `e` copies step `g`'s scales of kind `β` into a warp's rows of block `c`. -/
def ScaleW (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c g β : Nat) (e : E) : Prop :=
  ∃ (t : Thread k) (x : Entry) (i : Nat) (i0 : E) (b : Access Loc E .unit) (w4 : Nat), Do k d runs P ts H t x i 0 (.issue (.tcCp true)) i0 ∧ wp t = 1 ∧ Lead t ∧ t.1.val = ld c ∧ (g < 16 * its k c ∧ g % 4 = 0) ∧ (x.ph = 1 ∧ x.n = 64 * g + 6 + β) ∧ H.ev e = .unit i0 b ∧ (∃ a, b.op = .copy a) ∧
    w4 < 4 ∧ b.fp = (List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * w4 + r) (Play.colOfB β + j)

/-- **A product takes its scales from its own four steps' copy.** -/
theorem scale_from {b : Access Loc E .unit} {v : Val} {R : Nat} (hc : c < 148) (hR : R < 128) (h : InProd k d runs P ts H c g j r b) (hop : b.op = .read .weak (.feed .tmem) v) (hl : H.In r (.cell c R q)) (hβ : β = 2 ∨ β = 3) (hq : Play.colOfB β ≤ q ∧ q < Play.colOfB β + 4)
    (hrf : H.rf w (.cell c R q) r) : ScaleW k d runs P ts H c (4 * (g / 4)) β w := by
  obtain ⟨t, x, i, i0, D, hw, hlead, hct, hg, hn, he⟩ := h
  have hrd : ¬H.Writes r := by simp [Exec.Writes, acc?, he, hop, Op.writes]
  have hop2 : b.op.operand? = some .tmem := by rw [hop]; rfl
  obtain ⟨x1, i1, i2, a, b1, w4, a1, h1, h2, D', ha, hop', hw4, hfp, hla⟩ := O.W.cp_source O.X D hw hlead hct hc (g := 4 * (g / 4)) (by omega) (by omega) ⟨hn.1, by omega⟩ hβ hR hq
  have ga : ScaleW k d runs P ts H c (4 * (g / 4)) β a := ⟨t, x1, i1, i2, b1, w4, D', hw, hlead, hct, ⟨by omega, by omega⟩, ⟨h1, h2⟩, ha, ⟨a1, hop'⟩, hw4.1, hfp⟩
  have hwa : H.Writes a := by simp [Exec.Writes, acc?, ha, hop', Op.writes]
  have hop1 : b1.op.operand? = none := by rw [hop']; rfl
  refine (O.cell_from (Good := ScaleW k d runs P ts H c (4 * (g / 4)) β) ⟨_, _, he⟩ (.cp D' hw hlead hct ⟨by omega, by omega⟩ hβ ⟨h1, h2⟩ ha hq ⟨a1, hop'⟩ hw4 hfp) ⟨_, _, ha⟩ hwa hla (by rintro rfl; exact hrd hwa)
    (O.W.piped D' D (Play.lt_at h1 hn.1 (by omega)) ha he (by rw [hop1, hop2]; rfl) fun _ => ⟨_, hla, hl⟩).reach hrf fun e hC hwe hle hne hner hu => ?_).elim (fun h => h ▸ ga) id
  cases hC with
  | grant D => obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
  | free D => obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
  | sum _ _ _ _ _ _ _ hq' => unfold Play.colOfB at hq; omega
  | load D _ _ _ _ he => simp [Exec.Writes, acc?, he, Op.writes] at hwe
  | scale _ _ _ _ _ _ he _ hb => obtain ⟨_, h⟩ := hb; simp [Exec.Writes, acc?, he, h, Op.writes] at hwe
  | @cp t' x' i' i0' g' β' w' b1' Dc hw' hl' hct' hg' hβ' hn' he' hq' hb' hw4' hf' =>
    obtain rfl : t = t' := O.W.lead_ext hlead hl' (hct.trans hct'.symm) (hw.trans hw'.symm)
    obtain ⟨s1', hopc⟩ := id hb'
    have hopc' : b1'.op.operand? = none := by rw [hopc]; rfl
    obtain rfl : β = β' := by unfold Play.colOfB at hq hq'; omega
    rcases Nat.lt_trichotomy g' (4 * (g / 4)) with hlt | rfl | hlt
    · left
      obtain ⟨xm, im, jm, em, bm, vm, m1, m2, Dm, hm, hopm, hin⟩ := O.W.scale_mid O.X D' hw hlead hct (g := g') hg'.1 ⟨h1, by omega⟩ hβ
      obtain ⟨r', q', h3, h4, h5, h6, h7⟩ := hin w' hw4'.1
      have hopm' : bm.op.operand? = some .tmem := by rw [hopm]; rfl
      have ov : H.Overlap e em := by
        refine ⟨_, ?_, h7⟩
        simp only [Exec.In, Exec.fp, he', hf', List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨r' - 32 * w', by omega, q' - Play.colOfB β, by omega, by congr 1 <;> omega⟩
      have h8 : H.BasePath e a := (O.W.piped Dc Dm (Play.lt_at hn'.1 m1 (by omega)) he' hm (by rw [hopc', hopm']; rfl) fun _ => ov).trans (O.W.piped Dm D' (Play.lt_at m1 h1 (by omega)) hm ha (by rw [hop1, hopm']; rfl) nofun)
      exact h8.reach
    · exact .inr (.inr (.inr ⟨t, x', i', i0', b1', w', Dc, hw, hlead, hct, hg', hn', he', hb', hw4'.1, hf'⟩))
    · exact .inr (.inl (O.W.piped D Dc (Play.lt_at hn.1 hn'.1 (by omega)) he he' (by rw [hop2, hopc']; rfl) nofun).reach)
end Over
end Lachesis.MoeGemmSecond
