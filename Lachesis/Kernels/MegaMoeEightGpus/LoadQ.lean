import Kernels.MegaMoeEightGpus.LoadO
import Kernels.MegaMoeEightGpus.ToldLow

/-! # Any two uses of a byte of the stages, one of which writes, are ordered -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- The tokens' loader comes to its last five waits after all its copies. -/
theorem late_pot : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1227, 0), (1288, 1450, 0)]) ([1233, 1243, 1253, 1263, 1273, 1283].map (·, 1)) q = true := tab_ok (by decide +kernel)
theorem rel_lines : ∀ x ∈ [2255, 2352], headOf x ≤ x - 11 ∧ 11 < x ∧ x < len ∧ line (x - 11) = (none, .fence (.thread .release .cta)) ∧ ∀ y ∈ stLs 6 0, y < x - 11 ∨ x < y := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- A line a few before, on the way to a line. -/
theorem line_back {t : Thread k} {i p n : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (h1 : headOf p ≤ p - n) (h2 : n < p) (h3 : p < len) : n ≤ i ∧ ∀ m ≤ n, W.pc t (i - m) = p - m := by
  obtain ⟨a, b⟩ := (W.way t).stretch hi.le (p := p) hpc h3
  exact ⟨by omega, fun m hm => b m (by omega)⟩

/-- What the matrix unit's lane has waited for is before what it takes: a fence stands behind the wait. -/
theorem take_waited {c g : Nat} {e i0 q : W.E} {t : Thread k} {i δ jq : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) {l : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, jq) 1 (.acc ⟨l, .read sm (.wait cd) v⟩)) (hlt : jq < i) (hpc : W.pc t jq ∈ stLs 6 0) : W.H.BasePath q e := by
  have hi := ev_lt T.issue
  have h3 : W.pc t jq = 2181 ∨ W.pc t jq = 2280 := by have : W.pc t jq ∈ [2181, 2280] := hpc; simpa using this
  have h4 : W.pc t (jq + 1) = W.pc t jq + 1 := by
    rcases (W.way t).goes (i := jq) (by omega) with h | ⟨h, -⟩
    · exact ((W.way t).goes_len (i := jq + 1) (by omega) h).elim
    · rcases h3 with h3 | h3 <;> rw [show (W.st t jq).pc = _ from h3] at h <;> rw [h3]
      · exact List.mem_singleton.1 (show W.pc t (jq + 1) ∈ [2182] from h)
      · exact List.mem_singleton.1 (show W.pc t (jq + 1) ∈ [2281] from h)
  have hne : jq + 1 ≠ i := by
    rintro rfl
    have := (by decide : ∀ x ∈ takeL, x.1 ≠ 2182 ∧ x.1 ≠ 2281) _ T.line
    simp only at this; omega
  have hlt : jq + 1 < i := by omega
  obtain ⟨f, hf⟩ := fence_there T.issue hlt (f := .tcAfter) (by rcases h3 with h3 | h3 <;> rw [h4, h3] <;> rfl)
  have c1 : W.H.CausalPo q f := ⟨po hq hf (.inl (Nat.lt_succ_self _)), by simp [Exec.allocator, Exec.tcgen05, hq], .inr (.inr (.inl (by simp [Exec.tcAfterFence, hf])))⟩
  have c2 : W.H.CausalPo f i0 := ⟨po hf T.issue (.inl hlt), by simp [Exec.allocator, Exec.acc?, hf], .inl (by
    rcases T.kind with ⟨x, y, ws, h⟩ | ⟨x, h⟩ <;> simp [Exec.tcgen05, hf, T.issue, h, AsyncOp.tcgen05, AsyncOp.committed])⟩
  have hob : W.H.obj e = false := by obtain ⟨o, v, h, -⟩ := T.op; simp [Exec.obj, Exec.acc?, T.ev, h, Op.obj]
  exact (c1.base.trans c2.base).trans (IssueEdge.base ⟨hob, by simp [Exec.issueOf, T.ev]⟩)

/-- What a loader's lane has waited for is before what it copies. -/
theorem load_waited {c j g : Nat} {e i0 q : W.E} {t : Thread k} {i jq : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) {l : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, jq) 1 (.acc ⟨l, .read sm (.wait cd) v⟩)) (hlt : jq < i) : W.H.BasePath q e := by
  have hob : W.H.obj e = false := by rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.obj, Exec.acc?, F.ev, h, Op.obj]
  exact (path hq F.issue (.inl hlt) (by simp [Exec.tcgen05, hq]) (by simp [Exec.tcgen05, F.issue, AsyncOp.tcgen05, AsyncOp.committed])).trans (IssueEdge.base ⟨hob, by simp [Exec.issueOf, F.ev]⟩)

/-- **What a fill brings is there before the matrix unit takes** in that step or in a later one. -/
theorem fill_take (TN : Sums W) (TA : ToldAll W) {c j g g' : Nat} {e e' i0 i0' : W.E} {t t' : Thread k} {i i' δ : Nat} {b b' : Access Loc W.E .unit} {a : AsyncOp} (F : Fills W c j g e t i i0 b) (T : Takes W c g' e' t' i' δ i0' b' a) (hg : g ≤ g') (hs : g % 6 = g' % 6) : W.H.BaseCause e e' := by
  obtain ⟨jq, q, o, sc, v, h1, h2, -, -, h5, h6⟩ := stage_there TN ⟨by have := T.who; omega, by have := T.who; omega⟩ T.issue (n := g') (by rw [T.step]; omega)
  rw [T.who.1, T.who.2.1] at h2
  have hc : t'.1.val = ld c := by have := T.who.2.1; have := T.who.2.2; unfold rk ld at *; omega
  rw [T.who.1, hc, ← hs] at h6
  exact (fill_heard TN TA F (m := g' / 6) h6 (by omega)).path (take_waited T h5 h1 h2)

/-- What issued a commit's signal. -/
theorem commit_ev {u : Thread k} {iu c o K : Nat} {x : Nat} {z : Int} {a i0 : W.E} (h : Hit W u iu c o (.mb x z) a i0) (hy : (W.pc u iu, K) ∈ commitL) (hi : iu < (W.runs u).length) : W.H.issueOf a = some i0 ∧ W.H.ev i0 = .own u (u, iu) 0 (.issue .commit) := by
  have hr := List.getElem?_eq_getElem hi
  have hc := List.all_eq_true.1 commits_at (W.pc u iu) (by have := (by decide : ∀ x ∈ commitL, x.1 ∈ [2255, 2352, 2364]) _ hy; exact this)
  split at hc
  swap
  · cases hc
  rename_i a' m hl
  obtain ⟨v, vm, us, g1, g2, g3, g4⟩ := (W.nx hr).rec_commit hl (hit_valid h hr)
  have all : ∀ {y : Ev Loc}, (∃ st ∈ (W.runs u)[iu].own, y ∈ st) → y = .issue .commit := fun ⟨st, h1, h2⟩ => by
    rw [g4, List.mem_singleton] at h1; subst h1
    obtain ⟨_, -, h3⟩ := List.mem_map.1 h2; exact h3.symm
  rcases h.upd with ⟨-, sm, w, v', h', -⟩ | ⟨v', h'⟩
  · obtain ⟨i', n, rc, h1, h2, h3⟩ := own_pos h'
    cases h1
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    cases all ⟨st, List.mem_of_getElem? h4, List.mem_of_getElem? h5⟩
  · have h1 : W.H.issueOf a = some i0 := by simp [Exec.issueOf, h']
    obtain ⟨-, -, -, n, y, h2, h3⟩ := hit_issue h h1 hr
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    rw [all ⟨st, List.mem_of_getElem? h4, List.mem_of_getElem? h5⟩] at h2
    exact ⟨h1, h2⟩

/-- A loader's own wait of the step in which it copies. -/
theorem own_wait (TN : Sums W) (TA : ToldAll W) {c j g : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) :
    ∃ (jq : Nat) (q : W.E) (l : List Loc) (sc : Scope) (cd : Cond) (v : Val), jq < i ∧ (wp t = 4 ∨ wp t = 5) ∧ W.pc t jq ∈ stLs (wp t) (rk t) ∧ stp W t jq = g ∧ 1288 ≤ W.pc t jq ∧ W.H.ev q = .own t (t, jq) 1 (.acc ⟨l, .read (.strong .acquire sc) (.wait cd) v⟩) := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hw : wp t = 4 ∨ wp t = 5 := by
    obtain ⟨-, -, h, -⟩ := full_role (puts_full _ F.line).1 hi hp rfl
    have := (puts_full _ F.line).2
    split at h <;> [omega; (split at h <;> omega)]
  obtain ⟨jq, q, o, sc, v, h1, h2, h3, h4, h5, -⟩ := stage_there TN ⟨by omega, by omega⟩ F.issue (n := g) (by rw [F.step]; omega)
  have hlt : 1288 ≤ W.pc t jq := by
    rcases hw with hw | hw
    · have hpc : W.pc t i ∈ [1413, 1417] := by
        have h := (full_role (puts_full _ F.line).1 hi hp rfl).2.2.1
        rw [hw] at h
        exact (by decide : ∀ x ∈ putCp, 4 = (if x.2 = 2 then 6 else if x.2 = 0 ∨ x.2 = 3 ∨ x.2 = 4 then 4 else 5) → x.1 ∈ [1413, 1417]) _ F.line h
      have h0 := (W.way t).pot late_pot hi.le ((by decide : ∀ p ∈ [1413, 1417], p < tlen) _ hpc) (a := 0) (by
        have := (by decide +kernel : ∀ p ∈ [1413, 1417], tab [(0, 286, 0), (1088, 1092, 0), (1211, 1227, 0), (1288, 1450, 0)] p = some 0) _ hpc
        exact this)
      rw [← lap_weigh (by decide)] at h0
      by_contra hc
      have hL : (W.st t jq).pc ∈ [1233, 1243, 1253, 1263, 1273, 1283] := by
        rw [hw] at h2
        have h2 : W.pc t jq ∈ [1233, 1243, 1253, 1263, 1273, 1283, 1395] := h2
        change W.pc t jq ∈ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢; omega
      have := cntL_mono (L := [1233, 1243, 1253, 1263, 1273, 1283]) (st := W.st t) (show jq + 1 ≤ i from h1)
      simp only [cntL, hL, ite_true] at this; omega
    · rw [hw] at h2
      exact (by decide : ∀ p ∈ stLs 5 0, 1288 ≤ p) _ h2
  rw [h4 hlt] at h5
  exact ⟨jq, q, _, sc, _, v, h1, hw, h2, h3, hlt, h5⟩

/-- **What the matrix unit takes, it has before a later step's fill** of that stage. -/
theorem take_fill (TN : Sums W) (TA : ToldAll W) {c j g g' : Nat} {e e' i0 i0' : W.E} {t t' : Thread k} {i i' δ : Nat} {b b' : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (F : Fills W c j g' e' t' i' i0' b') (hg : g < g') (hs : g % 6 = g' % 6) : W.H.BaseCause e e' := by
  obtain ⟨jq, q, l, sc, cd, v, h1, h2, h3, h4, h5, h6⟩ := own_wait TN TA F
  obtain ⟨⟨u, iu, s, is, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, -⟩ := empty_heard TN h6 h2 h3 h4 hg hs
  have hy : ∃ K, (W.pc u iu, K) ∈ commitL := by rcases g3 with h | h <;> rw [h] <;> [exact ⟨2248, by decide⟩; exact ⟨2345, by decide⟩]
  obtain ⟨K, hy⟩ := hy
  obtain ⟨g11, g12⟩ := commit_ev g8.hit hy g1
  have hd := take_done T g11 g12 hy ⟨g7, g5, by rw [g6, F.cta]; exact T.who.2.2.symm⟩ (by rw [g4]; omega)
  obtain ⟨b1, hb1⟩ := issue_unit g11
  exact (hd.reach.path ((g10 h5).base (by simp [Exec.IsRestrictedFence, hb1]) (by simp [Exec.IsRestrictedFence, h6]))).path (load_waited F h6 h1)

/-- **A fill is there before a later step's fill** of that stage. -/
theorem fill_fill (TN : Sums W) (TA : ToldAll W) {c j j' g g' : Nat} {e e' i0 i0' : W.E} {t t' : Thread k} {i i' : Nat} {b b' : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (F' : Fills W c j' g' e' t' i' i0' b') (hg : g < g') (hs : g % 6 = g' % 6) : W.H.BaseCause e e' := by
  obtain ⟨jq, q, l, sc, cd, v, h1, h2, h3, h4, h5, h6⟩ := own_wait TN TA F'
  refine BaseCause.path ?_ (load_waited F' h6 h1)
  obtain ⟨⟨u, iu, s, is, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, hrel⟩ := empty_heard TN h6 h2 h3 h4 hg hs
  by_cases hc : c % 2 = 0
  · clear hrel
    have hy : ∃ K, (W.pc u iu, K) ∈ commitL := by rcases g3 with h | h <;> rw [h] <;> [exact ⟨2248, by decide⟩; exact ⟨2345, by decide⟩]
    obtain ⟨K, hy⟩ := hy
    obtain ⟨g11, g12⟩ := commit_ev g8.hit hy g1
    have huc : u.1.val = c := by have := F'.cta; unfold rk ld at *; omega
    obtain ⟨l1, l2, l3, l4, l5⟩ := rel_lines (W.pc u iu) (by rcases g3 with h | h <;> rw [h] <;> decide)
    obtain ⟨p1, p2⟩ := line_back g1 rfl l1 l2 l3
    obtain ⟨jq2, q2, o2, sc2, v2, n1, n2, -, -, n5, n6⟩ := stage_there TN ⟨by omega, by omega⟩ g12 (n := g) (by omega)
    rw [g7, g5] at n2
    rw [g7, huc] at n6
    have hjq : jq2 < iu - 11 := by
      have h1 := l5 _ n2
      by_contra hc
      obtain ⟨n, h2, h3⟩ : ∃ n ≤ 11, jq2 = iu - n := ⟨iu - jq2, by omega, by omega⟩
      rw [h3, p2 n h2] at h1; omega
    obtain ⟨f, hf⟩ := fence_there g12 (i1 := iu - 11) (by omega) (f := .thread .release .cta) (by rw [p2 11 le_rfl]; exact l4)
    refine (fill_wait TN TA F n6 (by simp only [lapW, ite_true]; omega)).path ((path n5 hf (.inl hjq) (by simp [Exec.tcgen05, n5]) (by simp [Exec.tcgen05, hf])).trans (Sync.base ?_ (by simp [Exec.IsRestrictedFence, hf]) (by simp [Exec.IsRestrictedFence, h6])))
    obtain ⟨b1, hb1⟩ := issue_unit g11
    have hst : W.H.strong s := by
      rcases g8.hit.upd with ⟨-, sm, w, v', h', ⟨_, _, rfl⟩, -⟩ | ⟨v', h'⟩ <;> simp [Exec.strong, Exec.scope?, Exec.acc?, h', Access.signal, Op.scope?]
    have hcta : W.H.ctaOf f = W.H.ctaOf q := by rw [cta_own hf, cta_own h6, huc, F'.cta]
    have hclu : W.H.cluOf f = W.H.cluOf q := by unfold Exec.cluOf; rw [hcta]
    refine ⟨.inr ⟨s, q, ⟨by simp [Exec.rel, hf], .inr ⟨hst, .inr ⟨by simp [Exec.Writes, Exec.acc?, hf], is, g11, by simp [Exec.asyncOp, g12], po hf g12 (.inl (by omega))⟩⟩⟩, g8.obs, heads_wait h6⟩, ⟨.inr ⟨?_, ?_⟩, ?_, fun h => ?_⟩, fun h => ?_⟩
    · simp [Exec.ScopeIncludes, Exec.scope?, hf, hcta]
    · have : sc = .cta ∨ sc = .cluster := by
        obtain ⟨o', sc', v', w1, w2, w3, -⟩ := stage_is h6 ⟨by omega, by omega⟩ h3
        simp only [Access.mk.injEq, Op.read.injEq, Strength.strong.injEq] at w3
        rw [w3.2.1.2]; exact wait_scopes.1 _ w1
      rcases this with rfl | rfl <;> simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, h6, Op.scope?, hcta, hclu]
    · rw [proxy_own h6 (by simp)]; simp [Exec.proxy, hf]
    · exfalso; rcases h with h | h <;> simp [Exec.Reads, Exec.Writes, Exec.acc?, hf] at h
    · rw [h] at hf; rw [hf] at h6; cases h6
  · obtain ⟨u, iu, a, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hrel (by unfold rk; rw [F'.cta]; omega)
    obtain ⟨j0, y0, h0⟩ := k7.hit.root
    have hnr : ¬W.H.IsRestrictedFence a := by
      rcases k7.hit.upd with ⟨-, sm, w, v', h', -⟩ | ⟨v', h'⟩ <;> simp [Exec.IsRestrictedFence, h']
    have ht : W.H.tcgen05 a = false := by
      rcases k7.hit.upd with ⟨-, sm, w, v', h', -⟩ | ⟨v', h'⟩ <;> simp [Exec.tcgen05, h']
    obtain ⟨jq2, q2, o2, sc2, v2, n1, n2, -, -, n5, n6⟩ := stage_there TN ⟨by omega, by omega⟩ h0 (n := g) (by omega)
    rw [k6, k5, F'.cta] at n6
    exact (fill_wait TN TA F n6 (by simp only [lapW, ite_true]; omega)).path ((path n5 h0 (.inl n1) (by simp [Exec.tcgen05, n5]) ht).trans ((k9 h5).base hnr (by simp [Exec.IsRestrictedFence, h6])))

/-- Two fills of one kind in one step are one unit's. -/
theorem fill_same (TN : Sums W) (TA : ToldAll W) {c j g : Nat} {e e' i0 i0' : W.E} {t t' : Thread k} {i i' : Nat} {b b' : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (F' : Fills W c j g e' t' i' i0' b') : W.H.SameUnit e e' := by
  obtain ⟨s, _, _, _, h1, -, h3⟩ := fill_signal TN TA F
  obtain ⟨s', _, _, _, h1', -, h3'⟩ := fill_signal TN TA F'
  obtain rfl := stage_unique TN h3 h3'
  have h4 : W.H.issueOf s = some i0 := by simp [Exec.issueOf, h1]
  have h5 : W.H.issueOf s = some i0' := by simp [Exec.issueOf, h1']
  obtain rfl := Option.some.inj (h4.symm.trans h5)
  exact ⟨i0, by simp [Exec.issueOf, F.ev], by simp [Exec.issueOf, F'.ev]⟩
end World
end Lachesis.MegaMoeEightGpus
