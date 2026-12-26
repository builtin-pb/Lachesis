import Kernels.MoeGemmSecond.Play
import Kernels.MoeGemmSecond.Touch
import Proofs.Kit.Warp.Order

/-! # Who a returned wait hears

At a warp's meeting, and at a round of a pair's barrier: all who meet there have come, and what orders memory orders their accesses.
-/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

/-- An arrival at a counted word, up to the one that a wait there reads. -/
theorem Counted.hear {I : Ids} [I.One] {E : Type} {G : Exec I E} (ha : G.Admitted) {l : I.Loc} (hC : G.Counted l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a) {a b z : E} {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) (hra : G.Arrival l a) (hz : G.Arrival l z) (hrf : G.rf z l b) (hco : a = z ∨ G.co a z) :
    G.Before a b ∧ (G.rel a → G.acq b → G.MorallyStrong a b → G.Sync a b) := by
  have hd : G.Before z b := .single (.inr (.inr ⟨l, hrf⟩))
  refine ⟨hco.elim (fun h => h ▸ hd) fun h => .trans (Warp.arrive_before ha hC hA a ((hA a).2 hra) z ((hA z).2 hz) h) hd, fun hr hq hms => ?_⟩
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

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' : Nat} {x x' : Entry} {r r' : Rec} {e e' : E} {y : Ev Loc}
include W

/-- Thread `t` has come to entry `x` with its record `i`. -/
def Came (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) (t : Thread k) (i : Nat) (x : Entry) : Prop :=
  (∃ r, Seen k d runs P ts t i x r) ∨ i = (P t).length ∧ ∃ F, F' t = x :: F

theorem came_mem (h : Came k d runs P ts F' t i x) : x ∈ plan t := by
  rcases h with ⟨_, h⟩ | ⟨-, F, h⟩
  · exact h.mem
  · rw [(W.L t).path.split.1, h]; simp

/-- Who has come to an entry has made all records before. -/
theorem came_past (h : Came k d runs P ts F' t i x) (hx : x' ∈ plan t) (hlt : x'.key (MoeGemmSecond.past k t.1) < x.key (MoeGemmSecond.past k t.1)) : ∃ i' r', i' < i ∧ Seen k d runs P ts t i' x' r' := by
  rcases h with ⟨_, h⟩ | ⟨rfl, F, h⟩
  · exact W.past_ h hx hlt
  have hsp := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (W.wp_lt t)).1
  have hf := (W.L t).path.split
  have hx' := hx
  unfold plan at hf hx
  rw [hf.1, h] at hsp hx
  have h2 := List.pairwise_append.1 hsp
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.1 hx
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
    have hl : i' < (P t).length := by rw [← hf.2]; exact (List.getElem?_eq_some_iff.1 hi').1
    rcases (W.L t).path.at (List.getElem?_eq_getElem hl) with ⟨h1, -⟩ | ⟨y, -, h2, h3, h4⟩
    · rw [hi'] at h1; cases h1
    · rw [hi'] at h2; cases h2
      exact ⟨i', _, hl, hi', List.getElem?_eq_getElem hl, h3, h4, hx'⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact (Nat.lt_irrefl _ hlt).elim
    · have := (List.pairwise_cons.1 h2.2.1).1 x' hx; omega

/-- **An arrival at a meeting's word is by a lane that has come to the meeting.** -/
theorem arrived {c w m k1 : Nat} {s : Strength (Rd × Wr)} {v : Val} (h : H.ev e = .own u (u, i) k1 (.acc ⟨[.meet c w full m], .rmw s .rendezvousArrive none v⟩)) :
    u.1.val = c ∧ wp u = w ∧ ∃ x, Came k d runs P ts F' u i x ∧ x.m = m ∧ x.act.site.isSome ∧ s = if x.act.ord then .strong (.relaxed, .release) .cta else .weak := by
  obtain ⟨r, j, hr, hj, h⟩ := W.own h
  rcases h with h | rfl | ⟨rfl, x, F, h1, h2, h3, h4⟩
  · rcases W.on_path h with ⟨-, hq⟩ | ⟨x, hs⟩
    · obtain ⟨-, h | ⟨y, h, hq⟩⟩ := hq
      · simp [h] at hj
      · rw [h] at hj; rcases k1 with _ | k1 <;> rcases j with _ | j <;> simp at hj
        subst hj; exact hq.elim
    · obtain ⟨h1, rfl, rfl, rfl⟩ := (hs.is.acc hj).at_meet rfl
      exact ⟨rfl, rfl, x, .inl ⟨r, hs⟩, rfl, h1, (hs.is.acc hj).come_str⟩
  · simp [Warp.fail_at] at hj
  · rcases h4 with h4 | ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> cases h4
    exact ⟨rfl, rfl, x, .inr ⟨rfl, F, h1⟩, rfl, h3, rfl⟩

theorem later (t : Thread k) : Prog.Later (env k d t) (env k d t).start (runs t) := W.V.later t

/-- **At a returned wait of a meeting, every lane of the warp has come there**, before the wait, and in order where the meeting orders memory. -/
theorem met_all {b : E} {k1 : Nat} {s : Strength Rd} {v : Val} (hs : Seen k d runs P ts t i x r) (hb : H.ev b = .own t (t, i) k1 (.acc ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩)) (hx : x.act.site.isSome) (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ (a : E) (i' k2 : Nat) (s' : Strength (Rd × Wr)) (v' : Val), H.ev a = .own u (u, i') k2 (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s' .rendezvousArrive none v'⟩) ∧ Came k d runs P ts F' u i' x ∧ (s' = if x.act.ord then .strong (.relaxed, .release) .cta else .weak) ∧ H.Before a b ∧
      (H.rel a → H.acq b → H.MorallyStrong a b → H.Sync a b) := by
  obtain ⟨z, hz, hrf, a, ⟨i', k2, s', v', ha, -⟩, hco⟩ := Warp.joined W.set.apart W.later W.he (fun ha hlt hw => W.V.back ha (.inr ⟨rfl, hlt⟩) hw) W.ha (W.set.peers t ▸ hb) (congrArg Fin.val hc) hw (full_names _)
  have hC := Warp.meet_counted W.set.apart W.later W.he t.1 (wp t) full x.m
  have hA : ∀ a, a ∈ (Exec.Counted.finite W.he (.meet t.1 (wp t) full x.m)).toFinset ↔ H.Arrival (.meet t.1 (wp t) full x.m) a := by simp
  obtain ⟨h1, h2⟩ := Counted.hear W.ha hC hA hb ⟨_, _, _, _, _, ha⟩ hz hrf hco
  obtain ⟨-, -, x', hx', hm, hs', hstr⟩ := W.arrived ha
  have := same_meet (W.came_mem hx') (show x ∈ prog k u.1 (wp u) (ln t = Elected k t.1 (wp t)) by rw [hc, hw]; exact hs.mem) hs' hx hm
  subst this
  exact ⟨a, i', k2, s', v', ha, hx', hstr, h1, h2⟩
end Play
end Lachesis.MoeGemmSecond
