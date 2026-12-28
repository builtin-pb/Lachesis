import Kernels.MoeGemmSecond.Hits
import Proofs.Kit.Path

/-! # What the pair's barrier puts in order -/

namespace Lachesis.MoeGemmSecond
open Front Exec
open Flow (State)

section
variable (k : KLaunch) (c w : Nat) (e : Prop) [Decidable e]
/-- Each thread comes to the pair's barrier after it has set up, and once more when it is done, and waits there. -/
theorem has_round (n : Nat) (hn : n = 1 ∨ n = 2) : (∃ y ∈ prog k c w e, (∃ p, y.act = .clu (some (if n = 1 then .release else .relaxed)) p n) ∧ y.ph = 2 * (n - 1) ∧ y.n = 50 * (2 - n) + (n - 1)) ∧ ∃ y ∈ prog k c w e, (∃ p, y.act = .clu none p n) ∧ y.ph = 2 * (n - 1) ∧ y.n = 50 * (2 - n) + (n - 1) + 1 := by
  rcases hn with rfl | rfl
  · refine ⟨⟨⟨0, 50, m0 w - 2, .clu (some .release) 127 1⟩, ?_, ⟨_, rfl⟩, rfl, rfl⟩, ⟨0, 51, m0 w - 1, .clu none 128 1⟩, ?_, ⟨_, rfl⟩, rfl, rfl⟩ <;> unfold prog start <;> simp
  · have hf : ∀ m, (⟨2, 1, m + 1, .clu (some .relaxed) 1731 2⟩ : Entry) ∈ fin w m ∧ (⟨2, 2, m + 2, .clu none 1732 2⟩ : Entry) ∈ fin w m := fun m => by unfold fin; simp
    obtain ⟨m, hm⟩ := has_fin k c w e
    exact ⟨⟨_, hm _ (hf m).1, ⟨_, rfl⟩, rfl, rfl⟩, _, hm _ (hf m).2, ⟨_, rfl⟩, rfl, rfl⟩
end

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o n : Nat} {x x' : Entry} {r r' : Rec} {e e' i0 i1 : E} {y : Ev Loc}
include W

theorem cta_own (he : H.ev e = .own t (t, i) k' y) : H.ctaOf e = t.1.val := W.he.own_cta he
theorem clu_own (he : H.ev e = .own t (t, i) k' y) : H.cluOf e = ld t.1 := by
  obtain ⟨_, _, _, _, _, _, hc, -⟩ := id W.he
  unfold Exec.cluOf
  rw [W.cta_own he, hc]
  exact W.set.clu (W.set.cta t)

/-- **A thread that is past the releasing round of the pair's barrier comes after all that any thread of the pair did before it.** -/
theorem round_path (hs : Seen k d runs P ts t i x r) (hev : H.ev e = .own t (t, i) k' y) (hx : 51 < x.key (past k t.1)) (hc : ld u.1 = ld t.1) :
    ∃ (a b : E) (i' ib : Nat) (ya yb : Entry) (ra rb : Rec) (v v' : Val), Seen k d runs P ts u i' ya ra ∧ ya.ph = 0 ∧ ya.n = 50 ∧ H.ev a = .own u (u, i') 2 (.acc ⟨[.cround (ld t.1) 1], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none v⟩) ∧
      Seen k d runs P ts t ib yb rb ∧ yb.key (past k t.1) = 51 ∧ ib < i ∧ H.ev b = .own t (t, ib) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 512)) v'⟩) ∧ H.Before a b ∧ H.BasePath a b := by
  obtain ⟨-, yb, hyb, ⟨p, hp⟩, h1, h2⟩ := has_round k t.1 (wp t) (ln t = Elected k t.1 (wp t)) 1 (.inl rfl)
  have hk : yb.key (past k t.1) = 51 := by simp [Entry.key, h1, h2]
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs hyb (by rw [hk]; exact hx)
  have hd := hsb.is
  unfold Is at hd; rw [hp] at hd
  obtain ⟨v', hv⟩ : ∃ v', (rb.own[2]?).bind (·[0]?) = some (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 512)) v'⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev (.inl hlt) hv
  obtain ⟨a, i', v, ya, ra, o, p', ha, hsa, hya, hbef, hsync⟩ := W.round_all hb hc
  have hcl := clu_at _ _ _ _ hsa.mem
  unfold Cl at hcl; rw [hya] at hcl; simp only at hcl
  obtain ⟨h3, h4, rfl⟩ : ya.ph = 0 ∧ ya.n = 50 ∧ o = .release := by
    rcases hcl with h | h | h <;> first | (exfalso; omega) | exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  refine ⟨a, b, i', ib, ya, yb, ra, rb, v, v', hsa, h3, h4, ha, hsb, hk, hlt, hb, hbef, ?_⟩
  refine (hsync (by simp [Exec.rel, Exec.acc?, ha, Op.rel]) (by simp [Exec.acq, Exec.acc?, hb, Op.acq]) (.of_acc ha hb (.inr ⟨?_, ?_⟩))).base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)
  · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, W.clu_own ha, W.clu_own hb, hc]
  · simp [ScopeIncludes, scope?, acc?, hb, Op.scope?, W.clu_own ha, W.clu_own hb, hc]

/-! ## Paths through ordinary events -/

/-- An event that passes its thread's order on: an ordinary one. -/
theorem po_path {i1 k1 : Nat} {y1 : Ev Loc} (h : H.ev e = .own t (t, i) k' y) (h' : H.ev e' = .own t (t, i1) k1 y1) (hlt : i < i1 ∨ i = i1 ∧ k' < k1) (a : H.tcgen05 e = false) (b : H.tcgen05 e' = false) : H.BasePath e e' :=
  (CausalPo.ordinary (W.po h h' hlt) a b).base

theorem lt8 (t : Thread k) : t.2.val < 256 := by have := t.2.isLt; have := W.set.nthreads; omega
theorem thread (c' tid : Nat) (hc : c' < 148) (ht : tid < 256) : ∃ u : Thread k, u.1.val = c' ∧ u.2.val = tid :=
  ⟨(⟨c', by rw [W.set.nctas]; exact hc⟩, ⟨tid, by rw [W.set.nthreads]; exact ht⟩), rfl, rfl⟩

/-- **The barriers are set up before any thread of the pair is past its first round**, and that comes before all that it does. -/
theorem setup {c1 j : Nat} {q : Nat × Nat} (hs : Seen k d runs P ts t i x r) (hev : H.ev e = .own t (t, i) k' y) (hx : 51 < x.key (past k t.1)) (hc : ld c1 = ld t.1) (hj : (inits c1)[j]? = some q) :
    ∃ (z0 : E) (u : Thread k) (i0 : Nat) (yz : Entry) (rz : Rec) (n : MbCount), u.1.val = c1 ∧ Seen k d runs P ts u i0 yz rz ∧ yz.act = .init q.1 n.1 ∧ n.1 = q.2 ∧ H.ev z0 = .own u (u, i0) 0 (.acc ⟨mb c1 q.1, .fresh n⟩) ∧
      ∃ (b : E) (ib : Nat) (v' : Val), (∃ yb rb, Seen k d runs P ts t ib yb rb ∧ yb.key (past k t.1) = 51) ∧ ib < i ∧ H.ev b = .own t (t, ib) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 512)) v'⟩) ∧ H.BasePath z0 b := by
  have hW := elected_lt (k := k) c1 1
  have hc1 : c1 < 148 := by have := t.1.isLt; have := W.set.nctas; unfold ld at hc; omega
  obtain ⟨u, hu1, hu2⟩ := W.thread c1 (32 + Elected k c1 1) hc1 (by omega)
  have hw : wp u = 1 := by change u.2.val / 32 = 1; omega
  have hln : ln u = Elected k u.1 (wp u) := by rw [hw, hu1]; change u.2.val % 32 = _; omega
  have hj' : j < 30 := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨a, b, i', ib, ya, yb, ra, rb, v, v', hsa, h1, h2, ha, hsb, hkb, hlt, hb, hbef, hpath⟩ := W.round_path hs hev hx (u := u) (by rw [hu1]; exact hc)
  have hy0 : (⟨0, 4 + j, 4, .init q.1 q.2⟩ : Entry) ∈ plan u := by
    unfold plan prog start
    rw [hw]; rw [hw] at hln
    rw [← hu1] at hj
    simp only [↓reduceIte, MoeGemmSecond.only, hln, List.mem_append, List.mem_cons, List.mem_map]
    exact .inl (.inl (.inl (.inr (.inr (.inl ⟨(q, j), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩)))))
  obtain ⟨i0, rz, hlt0, hsz⟩ := W.past_ hsa hy0 (by unfold Entry.key; rw [h1, h2]; simp only; omega)
  have hd := hsz.is
  unfold Is at hd
  obtain ⟨n, hn, hv⟩ : ∃ n : MbCount, n.1 = q.2 ∧ (rz.own[0]?).bind (·[0]?) = some (.acc ⟨mb u.1 q.1, .fresh n⟩) := by cases hd with | init n hn => exact ⟨n, hn, rfl⟩
  obtain ⟨z0, hz0⟩ := W.there hsz ha (.inl hlt0) hv
  rw [hu1] at hz0
  have hza : H.BasePath z0 a := W.po_path hz0 ha (.inl hlt0) (by simp [tcgen05, hz0]) (by simp [tcgen05, ha])
  refine ⟨z0, u, i0, _, rz, n, hu1, hsz, by rw [hn], hn, hz0, b, ib, v', ⟨yb, rb, hsb, by simpa using hkb⟩, hlt, hb, hza.trans hpath⟩
end Play
end Lachesis.MoeGemmSecond
