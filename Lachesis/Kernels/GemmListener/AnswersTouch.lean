import Kernels.GemmListener.Answers

/-! # Who touches an answer's slot: the request's unit, and the loads of the answer -/

namespace Lachesis.GemmListener.Ans
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j v v' s c p : Nat} {x : Entry} {y : Ev Loc} {e i0 : E}

theorem sm_meet {a b m : Nat} : sm c p ≠ .meet a b full m := by rw [sm_eq]; exact nofun
theorem sm_cround {a b : Nat} : sm c p ≠ .cround a b := by rw [sm_eq]; exact nofun
theorem sm_bar {a : Nat} {b : Fin 16} : sm c p ≠ .bar a b := by rw [sm_eq]; exact nofun
theorem sm_pool {a : Nat} : sm c p ≠ pool k a := by rw [sm_eq]; exact nofun
theorem sm_hand {a : Nat} : sm c p ≠ .hand a := by rw [sm_eq]; exact nofun
theorem sm_cell {a b q : Nat} : sm c p ≠ .cell a b q := by rw [sm_eq]; exact nofun
theorem sm_param {j : Nat} : sm c p ≠ .byte par.name none j := by rw [sm_eq]; intro h; injection h with _ h; cases h
theorem sm_cells {a : Nat} : sm c p ∉ cells a := by unfold cells; simp [sm_eq]
theorem sm_acc {a b : Nat} : sm c p ∉ accFp a b := fun h => by obtain ⟨_, _, _, _, h⟩ := mem_acc.1 h; exact sm_cell h
theorem sm_given : ¬Given k d (sm c p) := fun h => given_sm h rfl

theorem sm_one {l : Loc} : sm c p ∈ [l] ↔ sm c p = l := List.mem_singleton
theorem sm_app {A B : List Loc} : sm c p ∈ A ++ B ↔ sm c p ∈ A ∨ sm c p ∈ B := List.mem_append
theorem fp_acc {a : Access Loc Empty .thread} : Ev.fp (.acc a) = a.fp := rfl
theorem fp_meet {m : Loc} {o : Offer} {ins : Offers} : Ev.fp (.meet m o ins) = [m] := rfl
theorem fp_fence {f : Fence} : Ev.fp (L := Loc) (.fence f) = [] := rfl
theorem fp_issue {f : AsyncOp} : Ev.fp (L := Loc) (.issue f) = [] := rfl
theorem fp_commit {f : Bool} : Ev.fp (L := Loc) (.commitGroup f) = [] := rfl
theorem fp_wait {f : AsyncWait} : Ev.fp (L := Loc) (.asyncWait f) = [] := rfl
theorem fp_fail : Ev.fp (L := Loc) .fail = [] := rfl

/-- Among the thread's own events of a record only the load of an answer touches a slot. -/
theorem did_own {b w l pl m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d b w l pl m a q r m' q') (h0 : q.ptr = 0) (ho : Off a) {st : List (Ev Loc)} (hst : st ∈ r.own) (hy : y ∈ st) (hp : 352 ≤ p ∧ p < 384) (hl : sm c p ∈ y.fp) :
    ∃ s v z, a = .answer s v ∧ y = .acc ⟨by_ b (respAt s) 16, .read .weak .ret z⟩ := by
  cases h
  case answer s v z => simp at hst; subst hst; simp at hy; exact ⟨s, v, z, rfl, hy⟩
  case loose => contradiction
  all_goals
    refine ((?_ : ∀ st ∈ _, ∀ y ∈ st, sm c p ∉ Ev.fp y) st hst y hy hl).elim
    clear hst hy hl
  all_goals simp only [Off] at ho
  all_goals try simp only [met, allocLast, handWait, handPut, ptrPut, allocAgain, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, List.forall_mem_map, fp_acc, fp_meet, fp_fence, fp_issue, fp_commit, fp_wait, fp_fail, sm_app, sm_one, List.not_mem_nil, false_imp_iff, sm_mem, sm_meet, sm_cround, sm_bar, sm_pool, sm_hand,  sm_cells, not_false_iff, or_self, and_true, true_and, implies_true, ptrAt, scaleAt, all_ite, List.not_mem_nil]
  all_goals first | omega | (intros; omega) | exact fun h => sm_given (And.right ‹_ ∧ ∀ l ∈ _, Given k d l› _ h)

theorem given_no {fp : Fp} (h : ∀ l ∈ fp, Given k d l) : sm c p ∉ fp := fun hm => sm_given (h _ hm)

/-- Among the units only a request's touches a slot. -/
theorem did_unit {b w l pl m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d b w l pl m a q r m' q') (h0 : q.ptr = 0) (ho : Off a) {U : List (Access Loc Nat .unit)} (hU : U ∈ r.unit) {A : Access Loc Nat .unit} (hA : A ∈ U) (hp : 352 ≤ p ∧ p < 384) (hl : sm c p ∈ A.fp) :
    ∃ s, a = .ask s := by
  cases h
  case ask s n z => exact ⟨s, rfl⟩
  case loose => contradiction
  all_goals try exact absurd hU List.not_mem_nil
  all_goals exfalso
  case tcld vs _ _ _ | badLd vs _ _ _ _ =>
    obtain rfl := List.mem_singleton.1 hU
    obtain ⟨⟨l, v⟩, h, rfl⟩ := List.mem_map.1 hA
    obtain ⟨_, -, h⟩ := List.mem_map.1 (List.of_mem_zip h).1
    exact sm_cell ((sm_one.1 hl).trans h.symm)
  case load us hn hu =>
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hU
    have hlt : n < us.length := (List.getElem?_eq_some_iff.1 hn').1
    obtain ⟨U', h1, s, g, f, v, z, h2, h3, h4, -⟩ := hu n _ (List.getElem?_eq_getElem (by omega))
    cases hn'.symm.trans h1
    subst h2
    simp only [Off] at ho
    have h5 := fun h : sm c p ∈ g ∨ sm c p ∈ f => sm_mem.1 ((h4 _).1 h)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with (rfl | rfl | rfl) | hA
    · exact given_no h3 hl
    · have := h5 (.inl hl); omega
    · have := sm_mem.1 hl; omega
    · split at hA
      · cases hA
      · obtain rfl := List.mem_singleton.1 hA; have := h5 (.inr hl); omega
  case store j x y z U' hu =>
    obtain rfl := List.mem_singleton.1 hU
    obtain ⟨s, g, v, h2, -, h3, h4⟩ := hu.bytes
    subst h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · have := sm_mem.1 (h3 _ hl); unfold bufAt at this; omega
    · obtain ⟨_, _, _, _, _, _, h⟩ := h4 _ hl
      unfold Arr.at at h
      split at h
      · obtain ⟨_, _, _, _, h⟩ := KLaunch.allocLoc_heap h; rw [sm_eq] at h; cases h
      · cases h
  case commit o ds z =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hU
    obtain rfl := List.mem_singleton.1 hA
    simp only [Off] at ho
    have := sm_mem.1 hl; omega
  case mma s a acc j u0 u1 hv0 hv1 _ =>
    have key {b' h' p0 p1 : Nat} {u : List (Access Loc Nat .unit)} (H : MmaSum b' h' p0 p1 s a acc j u) (hA : A ∈ u) : False := by
      obtain ⟨A0, B0, B1, vs, ws, f, -, h1, -, -, -, ⟨h2, h3, h4⟩, -⟩ := H
      subst h1
      rcases List.mem_append.1 hA with hA | hA
      · obtain ⟨⟨⟨fp, op⟩, v⟩, h5, rfl⟩ := List.mem_map.1 hA
        have h5 := (List.of_mem_zip h5).1
        have hb {b o n : Nat} (ho : 384 ≤ o) (h : ∀ l ∈ fp, l ∈ by_ b o n) : False := by have := sm_mem.1 (h _ hl); omega
        unfold readList at h5
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5
        rcases h5 with (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) | h5
        · exact hb (by unfold rowsAt; omega) h2
        · exact hb (by unfold colsAt; omega) h3
        · exact hb (by unfold colsAt; omega) h4
        · split at h5
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5; obtain ⟨rfl, -⟩ := h5; exact sm_acc hl
          · cases h5
      · obtain rfl := List.mem_singleton.1 hA; exact sm_acc hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    exacts [key hv0 hA, key hv1 hA]

/-- What touches slot `s` of block `c`: the write of a request's unit, or a load of its answer by a thread of the block. -/
inductive Touch (W : World k d E) (c s : Nat) : E → Prop
  | ask {t : Thread k} {i v n : Nat} {i0 e : E} (D : W.Do t i (askE v) 0 (.issue (.tryCancel n)) i0) (hc : bl k t.1 (rk k c) = c) (hi : W.name i0 = .own t i 0 (rk k c)) (hs : v % 2 = s)
      (he : W.H.ev e = .unit i0 ⟨by_ c (respAt s) 16, .write .weak n⟩) : Touch W c s e
  | got {t : Thread k} {i j v : Nat} {z : Val} {e : E} (D : W.Do t i (readE k t.1 (wp t) v 1 (.answer (v % 2) v)) j (.acc ⟨by_ c (respAt s) 16, .read .weak .ret z⟩) e) (hc : t.1.val = c) (hr : Reads k t.1 (wp t) (ln t) (el t)) (hs : v % 2 = s) : Touch W c s e

theorem touch (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) (hp : 352 ≤ p ∧ p < 384) : Touch W c ((p - 352) / 16) e := by
  have slot {c' s : Nat} (h : sm c p ∈ by_ c' (respAt s) 16) : c = c' ∧ s = (p - 352) / 16 := by
    have := sm_mem.1 h; unfold respAt at this; omega
  cases he : W.H.ev e with
  | init l v => exact absurd ⟨l, v, he⟩ hi
  | own t r j y =>
    have hl : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨i, rc, n, rfl, -, hn, ⟨-, -, h⟩ | ⟨x, h⟩ | ⟨x, -, -, -, h⟩⟩ := R.own he
    · exfalso
      rcases h with h | ⟨st, h, hq⟩
      · simp [h] at hn
      obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      rw [h] at h1
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1)
      have := hq y (List.mem_of_getElem? h2)
      unfold QuietEv at this
      split at this
      · obtain ⟨-, h | h⟩ := this
        · obtain ⟨_, h⟩ := h _ hl; exact sm_param h
        · exact sm_given (h _ hl)
      · cases hl
      · exact this
    · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨m, hd⟩ := h.did
      have hm := (R.mem ⟨h.tag, he⟩).1
      obtain ⟨s, v, z, hx, rfl⟩ := did_own hd h.ptr (off hm) (List.mem_of_getElem? h1) (List.mem_of_getElem? h2) hp hl
      have hy := only hm
      unfold Only at hy; rw [hx] at hy
      obtain ⟨hr, v', -, rfl⟩ := hy
      obtain ⟨rfl, rfl⟩ := Act.answer.inj hx
      obtain ⟨rfl, hs⟩ := slot hl
      rw [hs] at he
      exact .got ⟨h.tag, he⟩ rfl hr hs
    · exfalso
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact sm_meet (sm_one.1 hl)
  | unit i0 b =>
    have hl : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨t, i, x, r, u, a, b0, h, hi, hi0, -, ⟨n, hb⟩, -, hf, ho⟩ := World.unit_ R he; have D : W.Do _ _ _ _ _ _ := ⟨h.tag, hi⟩
    obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨m, hd⟩ := h.did
    have hm := (R.mem D).1
    obtain ⟨s, hx⟩ := did_unit hd h.ptr (off hm) (List.mem_of_getElem? h1) (List.mem_of_getElem? h2) hp (hf ▸ hl)
    have hy := only hm
    unfold Only at hy; rw [hx] at hy
    obtain ⟨-, -, v, -, rfl⟩ := hy
    cases hx
    obtain ⟨r', hr, n', hn, hi', rfl | ⟨_, rfl⟩⟩ := ask_unit R D rfl he
    · cases hn
      obtain ⟨rfl, hs⟩ := slot hl
      have hrk := W.set.rk_bl t.1.isLt hr
      rw [hs] at he
      exact .ask D (by rw [hrk]) (by rw [hrk]; exact hi') hs he
    · have := sm_mem.1 (show sm c p ∈ mb _ _ from hl); unfold ansAt at this; omega

end Lachesis.GemmListener.Ans
