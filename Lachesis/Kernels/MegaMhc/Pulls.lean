import Kernels.MegaMhc.Truth
import Kernels.MegaMhc.Cross
import Kernels.MegaMhc.Muster

/-! # A warp's barrier orders its lanes -/

namespace Lachesis.MegaMhc
open Front Flow Exec

theorem Guide.meets_mono {S : Launches} {X : Run S} (W : Guide X) (v : Threads S) {i i' : Nat} (h : i ≤ i') (hl : i' ≤ (X.all v).length) : (W.st v i).meets ≤ (W.st v i').meets := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (ih (by omega)).trans (Nat.le.intro (Warp.next_meets (W.next v hl)).1.symm)

/-- An arrival at a counted word, up to the one that a wait there reads, is heard. -/
theorem _root_.Lachesis.Exec.Counted.hears {I : Ids} {E : Type} {G : Exec I E} (ha : G.Admitted) {l : I.Loc} [I.Lone l] (hC : G.Counted l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a) {a b z : E} {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) (hra : G.Arrival l a) (hz : G.Arrival l z) (hrf : G.rf z l b) (hco : a = z ∨ G.co a z) (hr : G.rel a) (hq : G.acq b) (hms : G.MorallyStrong a b) : G.Sync a b := by
  have hfp : G.CountedFp [l] A := Exec.CountedFp.of_word ha (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
    obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
    exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hz' : G.AtomicWith z b := by
    obtain ⟨_, _, _, _, _, he'⟩ := hz
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  have hne : a ≠ b := by rintro rfl; obtain ⟨_, _, _, _, _, he⟩ := hra; rw [he] at hb; cases hb
  have hhop : G.ReadsFrom z b ∧ G.AtomicWith z b := ⟨.of_lone hrf fun _ => hC.one (ha.wf.rf_wf _ _ _ hrf).2.2.2, hz'⟩
  have hobs : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
    rcases hco with rfl | hco
    · exact .single hhop
    · exact .tail (hfp.chain ha a ((hA a).2 hra) z ((hA z).2 hz) hco) hhop
  exact Exec.Sync.of_obs (.inr ⟨hobs, hms⟩) hr (Exec.heads_own hb rfl (by simp [Op.query])) hq hms hne

/-- **Whoever has waited for its warp's meeting has read the count of an arrival that each mate's is, or comes before.** -/
theorem Run.joined {S : Launches} (X : Run S) {u v : Threads S} (m : Mate u v) {n : Nat} {b : X.E} {r k' sm w}
    (hb : X.H.ev b = .own u r k' (.acc ⟨[meetOf u n], .read sm (.wait (.reached 32)) w⟩)) :
    X.H.Counted (meetOf u n) ∧ ∃ y, X.H.Arrival (meetOf u n) y ∧ X.H.rf y (meetOf u n) b ∧ ∃ a i k s c, X.H.ev a = .own v (v, i) k (.acc ⟨[meetOf u n], .rmw s .rendezvousArrive none c⟩) ∧
      (∃ j o ins, ownAt X.all v i k j = some (.meet (meetOf u n) o ins)) ∧ (a = y ∨ X.H.co a y) := by
  classical
  obtain ⟨κ, t0⟩ := u
  obtain ⟨κ', t⟩ := v
  obtain ⟨g1, g2, g3⟩ := m
  dsimp only at g1 g2 g3
  subst g1
  let K : MegaMoeEightGpus.Job := ⟨S, κ'⟩
  have hl : ∀ u, Prog.Later (K.prog.env u) (K.prog.env u).start (X.all u) := X.later
  have hc : X.H.Counted (meetOf ⟨κ', t0⟩ n) := MegaMoeEightGpus.Crew.meet_counted (K := K) hl X.he _ _ _ _
  have cov : MegaMoeEightGpus.Crew.Covered (K := K) X.all X.H := by
    intro a u i k l s x k' j' sem n y he lt hr
    exact X.back he (.inr ⟨rfl, lt⟩) hr
  let A := (Exec.Counted.finite X.he (meetOf ⟨κ', t0⟩ n)).toFinset
  have ha : ∀ a, a ∈ A ↔ X.H.Arrival (meetOf ⟨κ', t0⟩ n) a := by simp [A]
  obtain ⟨z, hz, hrf, hn⟩ := hc.source X.ha ha (by decide) hb
  refine ⟨hc, z, (ha z).1 hz, hrf, ?_⟩
  let P := fun u : MegaMoeEightGpus.Thread K => ∃ a, MegaMoeEightGpus.Crew.Joined (K := K) X.all X.H (meetOf ⟨κ', t0⟩ n) u a ∧ (a = z ∨ X.H.co a z)
  have h32 : 32 ≤ (Finset.univ.filter P).card := by
    convert MegaMoeEightGpus.Crew.wait_lanes (K := K) hl X.he cov X.ha ha hz hn (fun u _ _ => ((X.setup κ').peers u).ge)
  let Q := fun q : Fin 32 => ∃ u : Thread ⟨S, κ'⟩, (env ⟨S, κ'⟩ u).lane = q ∧ P u
  have hq : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card_of_injOn (fun u => (env ⟨S, κ'⟩ u).lane) ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl, (Finset.mem_filter.mp hu).2⟩
    · intro u hu u' hu' heq
      obtain ⟨_, ⟨_, _, _, _, he, _⟩, _⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨_, ⟨_, _, _, _, he', _⟩, _⟩ := (Finset.mem_filter.mp hu').2
      obtain ⟨hc, hw, _⟩ := MegaMoeEightGpus.Crew.arrive_meets (K := K) hl X.he he
      obtain ⟨hc', hw', _⟩ := MegaMoeEightGpus.Crew.arrive_meets (K := K) hl X.he he'
      have leq := congrArg Fin.val heq
      change (env ⟨S, κ'⟩ u).lane.val = (env ⟨S, κ'⟩ u').lane.val at leq
      rw [env_lane, env_lane] at leq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨t', h1, a, ⟨i, k, s, c, h2, h3⟩, h4⟩ := all_arrived (P := Q) (n := 32) (by simp) (by convert h32.trans hq) (env ⟨S, κ'⟩ t).lane
  obtain ⟨hc', hw', _⟩ := MegaMoeEightGpus.Crew.arrive_meets (K := K) hl X.he h2
  have h1 : t'.2.val % 32 = t.2.val % 32 := by
    have := congrArg Fin.val h1
    rwa [env_lane (k := ⟨S, κ'⟩), env_lane (k := ⟨S, κ'⟩)] at this
  have hc' : t'.1.val = t0.1.val := hc'
  have hw' : t'.2.val / 32 = t0.2.val / 32 := hw'
  obtain rfl : t' = t := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨a, i, k, s, c, h2, h3, h4⟩

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- The record of a barrier of the warp where it orders, at the step of an item. -/
theorem pull_rec {u : Threads S} {i : Nat} {ρ : Valuation} {it : Item} {n : Src Nat} (hi : i < (X.all u).length) (hm : it.meets = true) (I : it.Is (S.prog.env u) ρ (lines it.pc) (W.st u i)) (hl : (lines it.pc).2 = .barWarp n) :
    Meets ⟨S, u.1⟩ u.2 (W.st u i) (W.st u (i + 1)) 0 true false (fun _ rest => rest = []) (X.all u)[i] := by
  unfold Item.meets at hm
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, hl] at hm
  obtain ⟨h1, h2⟩ := hm
  have A := I.at_ (W.coded u) (W.next u hi) h1
  rw [hl] at A
  generalize it.args = as at A h2
  split at h2 <;> first | (rename_i h4; cases h4; done) | (rename_i h4 _; cases h4; done) | (cases h2; done) | skip
  exact At.barWarp (X.setup u.1) A (Nat.eq_of_beq_eq_true h2)

/-- **What a lane did before its warp's barrier is before what a mate does after it.** The barrier is the item `it` of leg `j` of `u`; a lane has not come to it while it has met no more often than `u` before it. -/
theorem pull {u v : Threads S} (m : Mate u v) {j : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) {n : Src Nat} (hl : (lines it.pc).2 = .barWarp n)
    {e e' : X.E} {i i' k k' : Nat} {z z' : Ev Loc} (h : X.H.ev e = .own v (v, i) k z) (h' : X.H.ev e' = .own u (u, i') k' z') (hi : W.base u j + it.o < i') (hlt : (W.st v (i + 1)).meets ≤ (W.st u (W.base u j + it.o)).meets)
    (c : X.H.Leaves e) (c' : X.H.Enters e') : X.H.BasePath e e' := by
  obtain ⟨r', -, hr', -⟩ := Run.own_pos h'
  have hq := Nat.lt_trans hi (List.getElem?_eq_some_iff.1 hr').1
  have hu := Run.here h'
  have K := W.leg u hx (m := it.o) (by omega) (W.paid u _ hq.le (hu.mono hi.le))
  have I := K.item it hit le_rfl hq
  have hs : it ∈ x.1.stops := List.mem_filter.2 ⟨hit, by rw [Item.stop, hl]; rfl⟩
  generalize W.base u j + it.o = iq at *
  have hP := W.paid u iq hq.le (hu.mono hi.le)
  obtain ⟨ins, a0, b0, rest, hrec, rfl⟩ := Guide.goes_well (W := W.toGuide) hq (hu.mono hi) hP (fun v _ i' hi' hh _ => W.paid v i' hi'.le hh) (W.pull_rec hq ((x.1.stops_eq (W.tag_ok u hx)).2.2 it hs) I hl) nofun
  obtain ⟨q, hqe⟩ := Guide.own_ev (hu.mono hi) (k := 1) (j := 0) (z := .acc ⟨[meetOf u (W.st u iq).meets], .read (.strong .acquire .cta) (.wait (.reached 32)) b0⟩) (by rw [Guide.own_rec (X := X) hq, hrec]; rfl)
  have hme : Warp.MeetR (X.all u)[iq] (meetOf u (W.st u iq).meets) { site := (W.st u iq).pc, arg := 0 } ins := ⟨0, 0, by rw [hrec]; rfl⟩
  obtain ⟨hC, y, hy, hrf, a, ia, ka, sa, ua, ha, ⟨ja, o, ins', hma⟩, hco⟩ := X.joined m hqe
  have hva := Run.here ha
  obtain ⟨ra, na, hra, hna⟩ := Run.own_pos ha
  have hia := (List.getElem?_eq_some_iff.1 hra).1
  obtain rfl : (X.all v)[ia] = ra := Option.some.inj ((List.getElem?_eq_getElem hia).symm.trans hra)
  rw [Guide.own_rec hia] at hma
  have hma : Warp.MeetR (X.all v)[ia] (meetOf u (W.st u iq).meets) o ins' := ⟨_, _, hma⟩
  have hn := (W.mate_of hia hma).2
  have hPa := W.paid v ia hia.le hva
  have hsite := (W.one_line m hq hia hP hPa hme hma hn.symm).1
  obtain ⟨j', x', hx', it', hs', rfl, I', -, hsite', -, -⟩ := W.meets_in v hia hPa hma
  have hpc : it'.pc = it.pc := hsite'.symm.trans (hsite.symm.trans I.pc)
  have M' := W.pull_rec hia ((x'.1.stops_eq (W.tag_ok v hx')).2.2 it' hs') I' (n := n) (by rw [hpc]; exact hl)
  generalize W.base v j' + it'.o = ia at *
  obtain ⟨hstep, ins2, ⟨-, a2, b2, _, h2, rfl⟩ | ⟨-, h2⟩⟩ := M'
  swap
  · rw [h2] at hna
    rcases ka with _ | _ | ka <;> rcases na with _ | na <;> simp [missed] at hna
  obtain ⟨rfl, rfl⟩ : ka = 0 ∧ sa = .strong (.relaxed, .release) .cta := by
    rw [h2] at hna
    rcases ka with _ | _ | ka <;> rcases na with _ | _ | na <;> simp [met] at hna ⊢
    exact hna.2.1.symm
  let A := (Exec.Counted.finite X.he (meetOf u (W.st u iq).meets)).toFinset
  have hA : ∀ a, a ∈ A ↔ X.H.Arrival (meetOf u (W.st u iq).meets) a := by simp [A]
  haveI : (sid S).Lone (meetOf u (W.st u iq).meets) := Launches.lone nofun
  have hsy := Counted.hears X.ha hC hA hqe ⟨_, _, _, _, _, ha⟩ hy hrf hco
  have hcta : X.H.ctaOf a = X.H.ctaOf q := (Run.cta_own ha).trans ((Prod.ext (congrArg Fin.val m.launch) m.cta).trans (Run.cta_own hqe).symm)
  have S : X.H.Sync a q := by
    refine hsy (by simp [Exec.rel, Exec.acc?, ha, Op.rel]) (by simp [Exec.acq, Exec.acc?, hqe, Op.acq]) (.of_acc ha hqe (.inr ⟨?_, ?_⟩))
    · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, hcta]
    · simp [ScopeIncludes, scope?, acc?, hqe, Op.scope?, hcta]
  have hlt' : i < ia := by
    by_contra h9
    obtain ⟨r1, -, h10, -⟩ := Run.own_pos h
    have := W.meets_mono v (show ia + 1 ≤ i + 1 by omega) (List.getElem?_eq_some_iff.1 h10).1
    omega
  exact ((Run.path h ha (.inl hlt') c (.inl (by simp [Exec.tcgen05, ha]))).trans (S.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hqe))).trans (Run.path hqe h' (.inl hi) (.inl (by simp [Exec.tcgen05, hqe])) c')
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.pull
