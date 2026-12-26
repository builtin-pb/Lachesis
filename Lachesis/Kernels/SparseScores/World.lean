import Kernels.SparseScores.Laws
import Proofs.Kit.Warp.Lanes

/-! # A whole execution: every record as planned, and each thread's last -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

theorem noCancel (h : Setup k d) : ∀ t, ((k.prog d).env t).NoCancel := by
  intro t g a mb cm hm
  have : ((List.range 1848).map line).all (fun gi => !(gi.2 matches .tryCancel ..)) = true := by decide +kernel
  change (g, Instr.tryCancel a mb cm) ∈ d.body at hm
  rw [h.dec.body] at hm
  have := (List.all_eq_true.1 this) _ hm
  simp at this

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- In an execution of all the runs nothing was heard wrong. -/
theorem whole (hX : (k.prog d).Executes runs H) (t : Thread k) : Q t = [] ∧ P t = pre t := by
  have e1 := (W.L t).eq
  suffices h : Q t = [] by exact ⟨h, by rw [e1, h, List.append_nil]⟩
  have T := truth W.V W.L
  have ev {r : Rec} {i j : Nat} {y : Ev Loc} (hr : (pre t)[(P t).length]? = some r) (hy : (r.own[i]?).bind (·[j]?) = some y) : ∃ e, H.ev e = .own t (t, (P t).length) i y :=
    hX.own_event (by
      obtain ⟨tl, he, -⟩ := (W.L t).tail
      simp only [ownAt, he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1, hr, Option.bind_some]; exact hy)
  have hE := (W.L t).ends
  generalize hQ : Q t = q at hE
  generalize hF : F' t = f at hE
  rw [hQ] at e1
  cases hE with
  | live | over | doomed => rfl
  | @untold r0 rs _ hq ho' =>
    exfalso
    have hr0 : (pre t)[(P t).length]? = some r0 := by rw [e1]; simp
    refine ho' fun st hst fp v hm hfix a hi => ?_
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, he⟩ := ev hr0 (i := k1) (j := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1])
    exact W.V.heard he hfix hi
  | @wrong x r0 rs F'' hx ho' hb =>
    exfalso
    have hr0 : (pre t)[(P t).length]? = some r0 := by rw [e1]; simp
    refine T _ t x r0 rs F'' hQ hF ho' rfl ?_
    obtain ⟨-, hs, hb' | ⟨i1, j2, sem, v, h⟩⟩ := hx.parts ho'
    · exact .inl ⟨hb', fun h => hX.own_event h⟩
    · obtain ⟨e, he⟩ := ev hr0 h
      exact .inr ⟨e, i1, sem, v, he⟩

/-- Every thread has come to its end. -/
structure Done (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (F' : Thread k → List Entry) (z : Thread k → State) : Prop where
  left : ∀ t, F' t = []
  exited : ∀ t, Exited (env k d t) (z t)
  fine : ∀ t, ∀ r ∈ runs t, r.fails = false
  run : ∀ t, Run (env k d t) (env k d t).start (runs t) (z t)

variable (hD : Done k d runs F' z) (hX : (k.prog d).Executes runs H)
include hD hX

theorem seen_all (hx : x ∈ plan t) : ∃ i r, Seen k d runs P ts t i x r := by
  have hf := (W.L t).path.split
  rw [hD.left t, List.append_nil] at hf
  have hx' := hx
  rw [hf.1] at hx
  obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.1 hx
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
  have hl : i' < (P t).length := by rw [← hf.2]; exact (List.getElem?_eq_some_iff.1 hi').1
  rcases (W.L t).path.at (List.getElem?_eq_getElem hl) with ⟨h1, -⟩ | ⟨y, -, h2, h3, h4⟩
  · rw [hi'] at h1; cases h1
  · rw [hi'] at h2; cases h2
    exact ⟨i', _, hi', List.getElem?_eq_getElem hl, h3, h4, hx'⟩

omit hD in
theorem do_ {rc : Rec} (hs : Seen k d runs P ts t i x rc) (h : (rc.own[j]?).bind (·[p]?) = some y) : ∃ e, Doo t x i j y e := by
  obtain ⟨e, he⟩ := hX.own_event (t := t) (i := i) (k := j) (j := p) (x := y) (by simp only [ownAt, W.in_runs hs.rec_, Option.bind_some]; exact h)
  exact ⟨e, ⟨_, hs⟩, he⟩
end Play
end Lachesis.SparseScores.Pf
