import Kernels.SparseScores.Goes
import Proofs.Kit.Loops

/-! # The allocation's wait for room -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t : Thread k} {q c : Nat} {x : Entry} {e : E}
include W

theorem at_alloc (hm : x ∈ plan t) (ha : x.act = .alloc q) : wp t = 14 ∧ x.ph = 0 ∧ x.n = 51 := by
  cases stands _ _ _ _ _ (W.wp_lt t) hm <;> try elsewhere ha
  case start h => unfold BS at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩
theorem at_free (hm : x ∈ plan t) (ha : x.act = .dealloc q) : wp t = 0 ∧ x.ph = 2 ∧ x.n = 1 := by
  cases stands _ _ _ _ _ (W.wp_lt t) hm <;> try elsewhere ha
  case fin h => unfold BF at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩

/-- **Who is at a block's allocator**: the lane that allocates, and the one that frees. -/
theorem allots (hi : ¬H.IsInit e) (hl : H.In e (.alloc c 1)) : ∃ (t : Thread k) (x : Entry) (i q : Nat) (y : Ev Loc), t.1.val = c ∧ ln t = 0 ∧ Do k d runs P ts H t x i 2 y e ∧ (x.act = .alloc q ∨ x.act = .dealloc q) := by
  have nb {c' o n : Nat} (h : by_ c' o n = [.alloc c 1]) : False := by obtain ⟨p, h, -⟩ := mem_by.1 (show Loc.alloc c 1 ∈ by_ c' o n by rw [h]; exact List.mem_singleton_self _); rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : Loc.alloc c 1 ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have hf := ha.word hl' (fun c o h => by rw [sm_eq] at h; cases h) nofun nofun
        have D : Do k d runs P ts H t x i k1 (.acc b) e := ⟨⟨_, hs⟩, hev⟩
        clear hj hev hl'
        generalize hx : x.act = a at ha
        cases ha
        case grant h0 _ _ => cases hf; exact ⟨t, x, i, _, _, rfl, h0, D, .inl hx⟩
        case free h0 => cases hf; exact ⟨t, x, i, _, _, rfl, h0, D, .inr hx⟩
        case cells | freeCells => obtain ⟨_, _, _, _, h⟩ := mem_cells.1 (show Loc.alloc c 1 ∈ Pf.cells _ from hf ▸ List.mem_singleton_self _); cases h
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hf).elim
        case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg (show Loc.alloc c 1 ∈ _ by simp only at hf; rw [hf]; exact List.mem_singleton_self _); cases h
        all_goals cases hf
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · subst h; cases List.mem_singleton.1 hl'
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl'] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    exfalso
    have hl' : Loc.alloc c 1 ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rw [sm_eq] at h; cases h
      · cases h
      · cases h
    · rw [h] at hl'; cases List.mem_singleton.1 hl'
end Play

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t : Thread k} {i q n0 : Nat} {x : Entry} {b : E} {w : Val}
include A hp hH

/-- **The allocation finds its block's Tensor Memory whole**: nobody else has come to it. -/
theorem grant_goes (h : Halt k d runs G D P ts F' t x i 2 ⟨[.alloc t.1 1], .rmw .weak (.alloc n0 16) (some (.wait (.room 16))) w⟩ b) (hq : x.act = .alloc q) (h0 : ln t = 0) : ¬G.Blocked D H b := by
  classical
  have W := A.play hp hH
  have h3 := W.at_alloc (A.came_mem h.came) hq
  have first {a : {e // D e}} (hl : H.In a (.alloc t.1 1)) : H.IsInit a := by
    by_contra hi
    obtain ⟨t', x', i', q', y', hc, h0', D', hq'⟩ := W.allots hi hl
    obtain ⟨⟨rc, hs'⟩, hev⟩ := id D'
    rcases hq' with hq' | hq'
    · have h3' := W.at_alloc hs'.mem hq'
      obtain rfl : t' = t := thr_ext hc (h3'.1.trans h3.1.symm) (h0'.trans h0.symm)
      rcases h.what with ⟨r, m, hs, hm, -⟩ | ⟨-, -, s, v, h9⟩
      · obtain ⟨rfl, -, -⟩ := W.once hs hs' (by unfold Entry.key; rw [h3.2.1, h3.2.2, h3'.2.1, h3'.2.2])
        have h1 : ∃ v, r.own[2]? = some [v] := by
          have hd := hs.is
          unfold Is at hd; rw [hq] at hd
          cases hd with
          | allocLane hl => exact (hl h0).elim
          | allocLead => exact ⟨_, rfl⟩
        obtain ⟨v, h1⟩ := h1
        exact h.waits.1 (A.only_ hs h1 h.ev ((ev_iff hp a).1 hev) ▸ a.2)
      · simp at h9
    · have h3' := W.at_free hs'.mem hq'
      have hc : t.1 = t'.1 := Fin.ext hc.symm
      obtain ⟨x2, i2, y2, a2, -, -, -, -, -, hk, D2, -⟩ := W.gate D' false hc nofun nofun (by unfold bkey Entry.at_ Entry.key; rw [h3'.2.1]; simp; unfold past; omega)
      refine A.not_past hp hH h (x' := x2) ?_ (.inl D2.seen) D2.ev
      rw [hk]; unfold bkey Entry.at_ Entry.key; rw [h3.2.1, h3.2.2]; simp
  have val {a : {e // D e}} (hl : H.In a (.alloc t.1 1)) : H.wv a = .tmem [TmemState.init] := by
    obtain ⟨l, v, hz⟩ := first hl
    obtain rfl : l = .alloc t.1 1 := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
    simp [Exec.wv, hz, W.he.initial_value hz, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  obtain ⟨w0, hw0⟩ := A.he.initial (Loc.alloc t.1 1)
  have hd0 : D w0 := A.hh.1 w0 ⟨_, _, hw0⟩
  have hin0 : H.In ⟨w0, hd0⟩ (.alloc t.1 1) := (hp.In _ _).2 (by simp [Exec.In, Exec.fp, hw0])
  have hi0 : H.IsInit ⟨w0, hd0⟩ := (hp.IsInit _).2 ⟨_, _, hw0⟩
  obtain ⟨w1, h1, h2, h3⟩ : ∃ w, H.Writes w ∧ H.In w (.alloc t.1 1) ∧ ∀ w', H.Writes w' → H.In w' (.alloc t.1 1) → ¬H.co w w' :=
    last_write hH (A := ∅) (fun a _ hl => .inl (first hl)) (fun _ h => by simp at h) hi0 hin0
  have hin {l : Loc} (hl : G.In b l) : l = .alloc t.1 1 := by simpa [Exec.In, Exec.fp, h.ev, Ev.fp] using hl
  refine AnswersLast.not_blocked ⟨.tmem [TmemState.init], rfl, ⟨w1, _, by simp [Exec.In, Exec.fp, h.ev, Ev.fp], h1, h2, h3⟩, fun w' l hbl _ hl' _ => ?_, ?_⟩
  · cases hin hbl; exact val hl'
  · rw [show G.acc? b = some ⟨.thread, (Op.rmw .weak (.alloc n0 16) (some (.wait (.room 16))) w : Op Empty .thread).mapR Empty.elim⟩ by simp [acc?, h.ev]]
    rfl
end Hang
end Lachesis.SparseScores.Pf
