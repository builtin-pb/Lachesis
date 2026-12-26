import Kernels.GemmListener.BuildHear
import Kernels.GemmListener.AnswersBase
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Order in a thread, and the cluster's barrier -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

/-- An arrival at a counted word, up to the one that a wait there reads, is before the wait, and seen by it. -/
theorem counted_chain {I : Ids} [I.One] {E : Type} {G : Exec I E} (ha : G.Admitted) {l : I.Loc} (hC : G.Counted l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a) {a b z : E} {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) (hra : G.Arrival l a) (hz : G.Arrival l z) (hrf : G.rf z l b) (hco : a = z ∨ G.co a z) :
    G.Before a b ∧ (G.MorallyStrong a b → G.Obs a b) := by
  have hd : G.Before z b := .single (.inr (.inr ⟨l, hrf⟩))
  refine ⟨hco.elim (fun h => h ▸ hd) fun h => .trans (Warp.arrive_before ha hC hA a ((hA a).2 hra) z ((hA z).2 hz) h) hd, fun hms => .inr ⟨?_, hms⟩⟩
  have hfp : G.CountedFp [l] A := Exec.CountedFp.of_word ha (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
    obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
    exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hz' : G.AtomicWith z b := by
    obtain ⟨_, _, _, _, _, he'⟩ := hz
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  have hhop : G.ReadsFrom z b ∧ G.AtomicWith z b := ⟨.of_lone hrf fun _ => hC.one (ha.wf.rf_wf _ _ _ hrf).2.2.2, hz'⟩
  rcases hco with rfl | hco
  · exact .single hhop
  · exact .tail (hfp.chain ha a ((hA a).2 hra) z ((hA z).2 hz) hco) hhop

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

namespace View
variable (V : View k d runs st H) {t : Thread k} {i i' j j' : Nat} {y y' : Ev Loc} {e e' : E}
include V

theorem cta_own {r : Thread k × Nat} (h : H.ev e = .own t r j y) : H.ctaOf e = t.1.val := V.he.own_cta h
theorem clu_eq (c : Nat) : H.clu c = bl k c 0 := by
  obtain ⟨_, _, _, _, _, _, hcl, -⟩ := id V.he
  rw [hcl]; exact V.set.clu_eq c
theorem clu_own {r : Thread k × Nat} (h : H.ev e = .own t r j y) : H.cluOf e = World.clu t := run_clu V.he V.set h
theorem space (l : Loc) : H.space l = (k.prog d).space l ∧ H.home l = l.home := run_place V.he l
theorem sp_sm (c o : Nat) : H.space (sm c o) = .shared ∧ H.home (sm c o) = c := by
  rw [(V.space _).1, (V.space _).2, sm_eq]; exact ⟨rfl, rfl⟩
theorem init_val {l : Loc} (hi : H.IsInit e) (hl : H.In e l) : H.wv e = (k.prog d).init l := run_init V.he hi hl
theorem po (h : H.ev e = .own t (t, i) j y) (h' : H.ev e' = .own t (t, i') j' y') (hl : i < i' ∨ i = i' ∧ j < j') : H.po e e' := run_po V.he h h' hl
/-- What an ordinary event does before another of its thread. -/
theorem path (h : H.ev e = .own t (t, i) j y) (h' : H.ev e' = .own t (t, i') j' y') (hl : i < i' ∨ i = i' ∧ j < j') (p : tcEv y = false := by rfl) (p' : tcEv y' = false := by rfl) : H.BasePath e e' :=
  run_path V.he h h' hl p p'
/-- Two events of a stage that has one are the same. -/
theorem only {r : Rec} {z : Ev Loc} (hr : (runs t)[i]? = some r) (h : r.own[j]? = some [z]) (h1 : H.ev e = .own t (t, i) j y) (h2 : H.ev e' = .own t (t, i) j y') : e = e' := by
  obtain ⟨name, inj, -, hn, -⟩ := V.he
  obtain ⟨n, j1, a, b, c⟩ := Prog.own_name hn h1
  obtain ⟨n', j2, a', b', c'⟩ := Prog.own_name hn h2
  cases a; cases a'
  simp only [ownAt, hr, Option.bind_some, h] at c c'
  rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at c c'
  exact inj (b.trans b'.symm)
theorem same_block {t u : Thread k} (h : World.clu t = World.clu u) (hr : rk k t.1 = rk k u.1) : t.1 = u.1 := Fin.ext (block_ext V.set t.1.isLt u.1.isLt h hr)
end View

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {t u : Thread k} {i i' j n m L : Nat} {x y : Entry} {r : Rec} {e : E} {z : Ev Loc}
include V hh

theorem no_byte {l : Loc} {c o n : Nat} (h : l ∈ by_ c o n) (hl : ∀ c o, l ≠ sm c o) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact hl _ _ h

/-- Who touches the cluster's barrier. -/
theorem round_acc {b : Access Loc Empty .thread} (hev : H.ev e = .own t (t, i) j (.acc b)) (hl : Loc.cround L 0 ∈ b.fp) : L = World.clu t ∧ ∃ x, T.tag t i = some x ∧
    ((x.act = .clu true ∧ ∃ v, b = ⟨[.cround L 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none v⟩) ∨ x.act = .clu false ∧ ∃ v, b = ⟨[.cround L 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) := by
  have nb {c o n : Nat} (h : Loc.cround L 0 ∈ by_ c o n) : False := no_byte V hh h fun c o h => by rw [sm_eq] at h; cases h
  rcases touch (T := T) V hh hev with ⟨x, m, ht, -, hA⟩ | h
  · generalize hx : x.act = y at hA
    cases hA
    case cluA v => cases List.mem_singleton.1 hl; exact ⟨rfl, x, ht, .inl ⟨hx, v, rfl⟩⟩
    case cluW v => cases List.mem_singleton.1 hl; exact ⟨rfl, x, ht, .inr ⟨hx, v, rfl⟩⟩
    case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ hl; cases h
    case scale => obtain ⟨_, _, h⟩ := ((‹_ ∧ ∀ l ∈ _, Given k d l›).2 _ hl).1; cases h
    case meetA | meetW | barA | barW | tmem | hand => cases List.mem_singleton.1 hl
    all_goals exact (nb hl).elim
  · rcases h _ hl with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

theorem round_counted (T : Track k d runs st a N) (L : Nat) : H.Counted (.cround L 0) := by
  refine ⟨fun w hw hl => ?_, fun e hl hi => ?_⟩
  · rw [V.init_val hw hl]; rfl
  · cases hev : H.ev e with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k1 y =>
      obtain ⟨i, _, _, rfl, -, -⟩ := V.he.own_at hev
      have hl' : Loc.cround L 0 ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
      cases y with
      | acc b =>
        obtain ⟨-, x, -, ⟨-, v, rfl⟩ | ⟨-, v, rfl⟩⟩ := round_acc V hh (T := T) hev hl'
        · exact .inl ⟨t, _, k1, _, v, hev⟩
        · exact .inr (.inr ⟨t, _, k1, _, _, v, rfl⟩)
      | meet l o ins =>
        exfalso
        obtain ⟨_, n, r', h1, hr, hz⟩ := V.he.own_at hev
        cases h1
        obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (V.later t).choose_spec).2 _ _ _ (Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := n) (by simp only [ownAt, hr, Option.bind_some]; exact hz))
        simp only [Ev.fp, List.mem_singleton] at hl'
        rw [← hl'] at h; cases h
      | _ => simp [Ev.fp] at hl'
    | unit i0 b =>
      exfalso
      have hl' : Loc.cround L 0 ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
      rcases V.set.unit_plain V.later V.he hev _ hl' with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-- The arrival at the cluster's barrier is alone in its stage. -/
theorem round_one (ht : T.tag t i = some x) (hx : x.act = .clu true) {b b' : Access Loc Empty .thread} {j' : Nat} {e' : E} (h : H.ev e = .own t (t, i) j (.acc b)) (hl : Loc.cround L 0 ∈ b.fp) (h' : H.ev e' = .own t (t, i) j' (.acc b')) (hl' : Loc.cround L 0 ∈ b'.fp) : e = e' := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  obtain ⟨-, -, hm⟩ := Track.made ht hr
  obtain ⟨_, n, r1, h3, hr1, h4⟩ := V.he.own_at h
  cases h3; rw [hr] at hr1; cases hr1
  obtain ⟨_, n', r1, h3, hr1, h4'⟩ := V.he.own_at h'
  cases h3; rw [hr] at hr1; cases hr1
  have key : ∃ z, r.own[2]? = some [z] ∧ ∀ {j n : Nat} {b : Access Loc Empty .thread}, (r.own[j]?).bind (·[n]?) = some (.acc b) → Loc.cround L 0 ∈ b.fp → j = 2 := by
    cases hm with
    | stray _ _ h => rw [hx] at h; rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | did hmm hd _ _ =>
      rw [hx] at hd
      generalize T.told t i = q at hd
      generalize T.told t (i + 1) = q' at hd
      cases hd with
      | arr =>
        refine ⟨_, rfl, fun {j n b} h1 h2 => ?_⟩
        rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at h1 <;> subst h1 <;> first | rfl | simp at h2
      | bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at h4
      | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  obtain ⟨z, hz, h2⟩ := key
  obtain rfl := h2 h4 hl
  obtain rfl := h2 h4' hl'
  exact V.only hr hz h h'

/-- **Who comes back from the cluster's barrier has heard every thread of the cluster**, and sees its arrival. -/
theorem round_all {b : E} {k1 : Nat} {s : Strength Rd} {v : Val} {r1 : Thread k × Nat} (hb : H.ev b = .own t r1 k1 (.acc ⟨[.cround (World.clu t) 0], .read s (.wait (.reached 1024)) v⟩)) (hu : World.clu u = World.clu t) :
    ∃ (a : E) (i' j' : Nat) (v' : Val) (x : Entry), H.ev a = .own u (u, i') j' (.acc ⟨[.cround (World.clu t) 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none v'⟩) ∧ T.tag u i' = some x ∧ x.act = .clu true ∧ H.Before a b ∧ H.Obs a b := by
  classical
  generalize hL : World.clu t = L at *
  obtain rfl : s = .strong .acquire .cluster := by
    obtain ⟨i, _, _, rfl, -, -⟩ := V.he.own_at hb
    obtain ⟨-, x, -, ⟨-, v, h⟩ | ⟨-, v, h⟩⟩ := round_acc V hh (T := T) hb (List.mem_singleton_self _) <;> cases h; rfl
  have hC := round_counted V hh T L
  let A := (Exec.Counted.finite V.he (.cround L 0)).toFinset
  have hA : ∀ a, a ∈ A ↔ H.Arrival (.cround L 0) a := by simp [A]
  obtain ⟨z, hz, hrf, hans⟩ := hC.source V.ha hA (by decide) hb
  let S := insert z (A.filter (H.co · z))
  have hz0 : z ∉ A.filter (H.co · z) := fun h => V.ha.wf.co_irrefl z (Finset.mem_filter.1 h).2
  have hS : 1024 ≤ S.card := by unfold S; rwa [Finset.card_insert_of_notMem hz0]
  have hco : ∀ a ∈ S, a ∈ A ∧ (a = z ∨ H.co a z) := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact ⟨hz, .inl rfl⟩
    · exact ⟨(Finset.mem_filter.1 h).1, .inr (Finset.mem_filter.1 h).2⟩
  have what : ∀ a ∈ S, ∃ (u : Thread k) (i' j' : Nat) (v' : Val) (x : Entry), World.clu u = L ∧ H.ev a = .own u (u, i') j' (.acc ⟨[.cround L 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none v'⟩) ∧ T.tag u i' = some x ∧ x.act = .clu true := fun a ha => by
    obtain ⟨u, r1, k2, s', v', he⟩ := (hA a).1 (hco a ha).1
    obtain ⟨i', _, _, rfl, -, -⟩ := V.he.own_at he
    obtain ⟨h1, x, h2, ⟨h3, w, h4⟩ | ⟨-, w, h4⟩⟩ := round_acc V hh (T := T) he (List.mem_singleton_self _)
    · cases h4; exact ⟨u, i', k2, _, x, h1.symm, he, h2, h3⟩
    · cases h4
  have h256 (u : Thread k) := V.set.tid u
  let code (u : Thread k) : Fin 1024 := ⟨rk k u.1 * 256 + u.2.val, by have := V.set.rk_lt u.1; have := h256 u; omega⟩
  let R : Fin 1024 → Prop := fun q => ∃ a ∈ S, ∃ u i' k2 y, World.clu u = L ∧ H.ev a = .own u (u, i') k2 y ∧ code u = q
  have cinj {u u' : Thread k} (h1 : World.clu u = L) (h2 : World.clu u' = L) (h : code u = code u') : u = u' := by
    have h3 := congrArg Fin.val h
    have := h256 u; have := h256 u'
    simp only [code] at h3
    exact Prod.ext (V.same_block (h1.trans h2.symm) (by omega)) (Fin.ext (by omega))
  have hR : 1024 ≤ (Finset.univ.filter R).card := by
    refine hS.trans ?_
    refine Finset.card_le_card_of_forall_subsingleton (fun a q => ∃ u i' k2 y, World.clu u = L ∧ H.ev a = .own u (u, i') k2 y ∧ code u = q) ?_ ?_
    · intro a ha
      obtain ⟨u, i', j', v', x, h1, h2, -⟩ := what a ha
      exact ⟨code u, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, u, i', _, _, h1, h2, rfl⟩, u, i', _, _, h1, h2, rfl⟩
    · rintro q - a ⟨ha, u, i1, _, _, hu, he, hq⟩ a' ⟨ha', u', i2, _, _, hu', he', hq'⟩
      obtain rfl := cinj hu hu' (hq.trans hq'.symm)
      obtain ⟨u1, _, j1, v1, x1, -, h2, h3, h4⟩ := what a ha
      obtain ⟨u2, _, j2, v2, x2, -, h2', h3', h4'⟩ := what a' ha'
      rw [he] at h2; cases h2
      rw [he'] at h2'; cases h2'
      have c1 := (stands (Track.mem h3)).2
      have c2 := (stands (Track.mem h3')).2
      rw [h4] at c1; rw [h4'] at c2
      simp only at c1 c2
      rw [c1] at h3 h4; rw [c2] at h3'
      have e := Track.tag_eq V h3 h3'
      subst e
      exact round_one V hh h3 h4 he (List.mem_singleton_self _) he' (List.mem_singleton_self _)
  have hall : R (code u) := by
    have h := Finset.eq_univ_of_card (Finset.univ.filter R) (le_antisymm (Finset.card_le_univ _) ((Fintype.card_fin 1024).le.trans hR))
    have : code u ∈ Finset.univ.filter R := by rw [h]; exact Finset.mem_univ _
    exact (Finset.mem_filter.1 this).2
  obtain ⟨a, haS, u', i', k2, y, hu', hev, hcode⟩ := hall
  obtain rfl := cinj hu' hu hcode
  obtain ⟨u2, i2, j2, v2, x, -, h2, h3, h4⟩ := what a haS
  rw [h2] at hev; cases hev
  obtain ⟨h5, h6⟩ := counted_chain V.ha hC hA hb ⟨_, _, _, _, _, h2⟩ ((hA z).1 hz) hrf (hco a haS).2
  refine ⟨a, _, _, v2, x, h2, h3, h4, h5, h6 (.of_acc h2 hb (.inr ⟨?_, ?_⟩))⟩
  · simp [ScopeIncludes, scope?, acc?, h2, Op.scope?, V.clu_own h2, V.clu_own hb, hu, hL]
  · simp [ScopeIncludes, scope?, acc?, hb, Op.scope?, V.clu_own h2, V.clu_own hb, hu, hL]
end
end Lachesis.GemmListener
