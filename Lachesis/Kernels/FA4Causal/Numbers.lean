import Kernels.FA4Causal.Feed
import Kernels.FA4Causal.Told

/-! # A complete run with its numbers

The threads' paths are taken from the walks that keep the words (`Told`), so that beside each load and store there stand the words that it brought or took.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec V

variable {k : KLaunch} {d : KDecoded} {q : Call} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The words of warps 0 to 7, and of warps 8 to 11. -/
def Words0 (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (t : Thread k) (Z : Nat → Table0) : Prop :=
  (∀ i < (wld runs t).T, Half0 (sc k) ((wld runs t).n k q t.1 i) (maskOf q ((wld runs t).block k t.1 i) (rw_ (wp t) (ln t))) (Z i)) ∧ Named k q t (P t) (ts t) fun i j s => words0 ((wld runs t).n k q t.1 i) (Z i) j s
def Words8 (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (t : Thread k) (Z : Nat → Table8) : Prop :=
  (∀ i < (wld runs t).T, Half8 (sc k) (Z i)) ∧ Named k q t (P t) (ts t) fun i j s => words8 ((wld runs t).n k q t.1 i) (Z i) j s

/-- **A complete run**, every thread on its path, with the words. -/
theorem plays_told (h : Setup k d q) (hr : (k.prog d).Runs runs) (hc : (k.prog d).Complete runs) (he : (k.prog d).Executes runs H) (ha : H.Admitted) :
    ∃ P Q ts F' z, Play k d q runs runs H P Q ts F' z ∧ (∀ t, P t = runs t) ∧ (∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) ∧ Done k d runs F' z ∧
      (∀ t, runs t ≠ [] → wp t < 8 → ∃ Z, Words0 k q runs P ts t Z) ∧ ∀ t, runs t ≠ [] → 8 ≤ wp t ∧ wp t < 12 → ∃ Z, Words8 k q runs P ts t Z := by
  have V : View k d q runs runs H := view_all h (fun t => let ⟨s, hs⟩ := hr.1 t; ⟨s, [], hs, by simp, .inl rfl⟩) hr.later hr.2.1 hr.2.2 he ha
  obtain ⟨P0, Q0, ts0, F0, z, W0, -, -, hz, hL⟩ := plays h hr he ha
  have hD0 := hL hc
  have key (t : Thread k) : ∃ p post ts F', Lane k d q runs runs t p post ts F' (z t) ∧ (post = [] → Exited (env k d t) (z t) → (runs t ≠ [] → wp t < 8 → ∃ Z : Nat → Table0, (∀ i < (wld runs t).T, Half0 (sc k) ((wld runs t).n k q t.1 i) (maskOf q ((wld runs t).block k t.1 i) (rw_ (wp t) (ln t))) (Z i)) ∧ Named k q t p ts fun i j s => words0 ((wld runs t).n k q t.1 i) (Z i) j s) ∧
      (runs t ≠ [] → 8 ≤ wp t ∧ wp t < 12 → ∃ Z : Nat → Table8, (∀ i < (wld runs t).T, Half8 (sc k) (Z i)) ∧ Named k q t p ts fun i j s => words8 ((wld runs t).n k q t.1 i) (Z i) j s)) := by
    by_cases hne : runs t = []
    · exact ⟨_, _, _, _, W0.L t, fun _ _ => ⟨fun h => (h hne).elim, fun h => (h hne).elim⟩⟩
    have hW := world_lawful h hr.2.2 t hne
    rcases show wp t < 8 ∨ (8 ≤ wp t ∧ wp t < 12) ∨ 12 ≤ wp t by omega with hw | hw | hw
    · obtain ⟨p, post, ts, F', h1, h2, h3, h4⟩ := numbers0 h hW hw (hz t)
      exact ⟨p, post, ts, F', ⟨h1, h2, h3, hz t, [], by simp, .inl rfl⟩, fun a b => ⟨fun _ _ => h4 a b, fun _ h => by omega⟩⟩
    · obtain ⟨p, post, ts, F', h1, h2, h3, h4⟩ := numbers8 h hW hw (hz t)
      exact ⟨p, post, ts, F', ⟨h1, h2, h3, hz t, [], by simp, .inl rfl⟩, fun a b => ⟨fun _ h => by omega, fun _ _ => h4 a b⟩⟩
    · exact ⟨_, _, _, _, W0.L t, fun _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩⟩
  choose P Q ts F' L hw using key
  have W : Play k d q runs runs H P Q ts F' z := ⟨V, L⟩
  have hD : Done k d runs F' z := ⟨fun t ht => by
    obtain ⟨-, hx⟩ := hD0.over t ht
    rcases W.open_ he t with ⟨r, y, hv⟩ | ⟨-, h3⟩
    · have hx' := hx
      unfold Valid at hv; unfold Exited at hx'; rw [hx'] at hv; exact hv.elim
    · exact ⟨h3, hx⟩, hD0.all⟩
  exact ⟨P, Q, ts, F', z, W, fun t => (W.all_done he t).2, hz, hD, fun t ht h8 => (hw t (W.all_done he t).1 (hD.over t ht).2).1 ht h8, fun t ht h8 => (hw t (W.all_done he t).1 (hD.over t ht).2).2 ht h8⟩

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q runs runs H P Q ts F' z) {t u : Thread k} {i i' j j' m n p p' c : Nat} {x x' : Item} {r : Rec} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

/-- **Every block of the grid is worked on**, by itself or by the block that was given it. -/
theorem covered (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hC : (k.prog d).Complete runs) {L : Nat} (hL : L < q.nblocks) : ∃ t : Thread k, runs t ≠ [] ∧ ∃ t0 < (wld runs t).T, (wld runs t).block k t.1 t0 = L := by
  have hn : L < k.nctas := by rw [W.set.nctas]; exact hL
  let u : Thread k := (⟨L, hn⟩, ⟨0, by have := W.set.nthreads; omega⟩)
  obtain ⟨s, h1, h2⟩ := hC u
  rcases h2 with h2 | ⟨t, i, r, j, h3, h4⟩
  · refine ⟨u, fun h0 => ?_, 0, Nat.succ_pos _, rfl⟩
    rw [h0] at h1
    obtain rfl : s = (env k d u).start := h1
    obtain ⟨r, y, hv⟩ := progress_at W.set u
    unfold Valid at hv; unfold Exited at h2; rw [h2] at hv; exact hv
  · obtain ⟨e, he⟩ := hX.own_event h3
    obtain ⟨x, D⟩ := W.all_do hP he (fun h => h)
    obtain ⟨hx, -, -, t0, ht0, hp⟩ := W.ask_of D
    have hr := W.ask_resp D ht0 hp
    have h4 : clcAnswer k.clusters r = some (some L) := by
      have : (k.prog d).clu ((k.prog d).cta u) = L := W.set.clu L
      rw [this] at h4; exact h4
    have hlaw := W.lawful D.seen.choose_spec.rec_
    refine ⟨t, W.ran D, t0 + 1, ?_, ?_⟩
    · by_contra hge
      have h5 := hlaw.no
      rw [show (wld runs t).T - 1 = t0 by omega, ← hr, h4] at h5; cases h5
    · change ((clcAnswer k.clusters ((wld runs t).resp t0)).bind id).getD 0 = L; rw [← hr, h4]; rfl

/-- A record with its words. -/
theorem fits {ws : Nat → Nat → Nat → List Nat} (hN : Named k q t (P t) (ts t) ws) (hF : F' t = []) {en : Entry} (hx : en ∈ prog k q t.1 (wld runs t) (wp t) (ln t)) (hw : worded en.act = true) : ∃ i m r, Seen k q runs P ts F' t i ⟨en, m⟩ r ∧ Fits k q t.1 (wp t) (ln t) m en.act r (ws (en.t - 1) en.j en.s) := by
  obtain ⟨i, m, r, hs⟩ := W.seen_all hF hx
  refine ⟨i, m, r, hs, ?_⟩
  have h1 : (ts t)[i]? = some (some ⟨en, m⟩) := hs.came.resolve_right (by rintro ⟨-, F, h⟩; rw [hF] at h; cases h)
  have hl : i < (P t).length := by rw [← (W.L t).path.split.2]; exact (List.getElem?_eq_some_iff.1 h1).1
  have h2 : (P t)[i]? = some r := by
    have h3 := List.getElem?_eq_getElem hl
    rw [h3, ← hs.rec_, in_runs W.V W.L h3]
  exact (hN i r _ h2 h1 hw).2

/-- A word that one store wrote, read. -/
theorem word_read {o v1 : Nat} {v : Val} {T : Nat → E → Prop} {κ : Nat} {rr rr' : Thread k × Nat} {j1 j2 : Nat} (S : ∀ p, o ≤ p ∧ p < o + 4 → Turns H c p T) (hκ : κ % 2 = 0) (he : H.ev e = .own t rr j1 (.acc ⟨by_ c o 4, .read .weak .ret v⟩)) (hT : T (κ + 1) e)
    (ha : H.ev a = .own u rr' j2 (.acc ⟨by_ c o 4, .write .weak v1⟩)) (hTa : T κ a) : ∃ x, v = .num x ∧ x % 2 ^ 32 = v1 % 2 ^ 32 := by
  obtain ⟨x, hx, hxy⟩ := load_num W.ha (e := e) (by simp [Exec.Reads, acc?, he, Op.reads]) (fp := by_ c o 4) (by simp [Exec.fp, he, Ev.fp]) v1 (fun w l i hrf hi => by
    obtain ⟨hi4, rfl⟩ := by_at.1 hi
    have S1 := S (o + i) (by omega)
    have h1 := S1.reads W.ha hT hκ hrf
    have : w = a := (S1.same h1 hTa hκ).resolve_right fun ⟨i9, _, h9⟩ => by simp [Exec.issueOf, ha] at h9
    subst this
    exact ⟨i, v1, by simp [Exec.wv, ha, acc?], by simp only [Exec.fp, ha, Ev.fp]; exact hi, rfl⟩) fun l hl => by
      obtain ⟨p, rfl, -⟩ := mem_by.1 hl; rw [(W.home_sm c p).1]; rfl
  refine ⟨x, ?_, ?_⟩
  · have : H.rv e = v := by simp [Exec.rv, acc?, he, Op.rv?]
    rw [← this]; exact hx
  · rw [show (by_ c o 4).length = 4 by simp [by_]] at hxy; exact hxy
end Play
end Lachesis.FA4Causal
