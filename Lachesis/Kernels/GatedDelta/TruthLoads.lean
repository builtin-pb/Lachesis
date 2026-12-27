import Kernels.GatedDelta.TruthLoader

/-! # The lanes of the loader's warp meet at the same lines -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The lines of warp 9. -/
def loadS : List (Nat × Nat) := [(0, 363), (2131, 2140), (3892, 3893), (4600, 4601), (5306, 6425), (7596, 7597)]
/-- The other lines, and the ways to them. -/
def loadN : List (Nat × Nat) := [(364, 2130), (2141, 3891), (3894, 4599), (4602, 5305), (6426, 7595)]
def loadX : List (Nat × Nat) := [(363, 364), (2140, 2141), (3893, 3894), (4601, 4602), (6425, 6426)]

theorem loadN_closed : closed loadN loadX = true := by decide +kernel
theorem load_lines_easy : (List.range Site.length).all (fun p => !inS loadS p || ((line p).2.mask.isNone || easy (line p).2) && (!infoLoads.contains p || p == 5395 || p == 5396)) = true := by decide +kernel

namespace History
variable (H : History k d) {t t' u : Thread k} {i i' j n : Nat} {r s : Rec}

theorem load_lines (hw : wp t = 9) (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) : inS loadS (H.st t i).pc = true := by
  have T := H.st_tape t
  have K0 := H.known_warp hn past
  rw [hw] at K0
  have K := ((((K0.alu hn 360 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2138 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2139 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 3892 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 4600 rfl (by decide +kernel) rfl (by decide +kernel) |>.alu hn 6424 rfl (by decide +kernel) rfl (by decide +kernel)
  have no : inS loadN (H.st t i).pc = false := by
    by_contra h
    refine T.hold H.setup loadN_closed [] [] rfl hn (fun _ => False) (fun _ h => h) (fun h => by simp [inS, loadN] at h) (fun {i r} hi hr hx => ?_) (fun _ _ h => by cases h) hi hp (by simpa using h)
    have cd := T.fetch H.setup hr
    have go : ∀ {p q c v}, (H.st t i).pc = p → line p = (some (c, true), .bra q) → (H.st t i).regs c = some v → v ≠ 0 → (H.st t (i + 1)).pc = q := fun {p q c v} hp hl hv h0 => by
      rw [hp, hl] at cd
      have := (bra_step (b := true) (by rw [hp]; exact cd) hv (T.next hr)).1
      rw [this]; simp [h0]
    have not : ∀ {p q c v}, (H.st t i).pc = p → line p = (some (c, true), .bra q) → (H.st t i).regs c = some v → v = 0 → (H.st t (i + 1)).pc = p + 1 := fun {p q c v} hp hl hv h0 => by
      rw [hp, hl] at cd
      have := (bra_step (b := true) (by rw [hp]; exact cd) hv (T.next hr)).1
      rw [this]; simp [h0, hp]
    simp only [loadX, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [go h1 rfl (K.get hi.le h1 292 rfl (by decide +kernel)) (by decide +kernel)] at h2; cases h2
    · rw [go h1 rfl (K.get hi.le h1 2306 rfl (by decide +kernel)) (by decide +kernel)] at h2; cases h2
    · rw [go h1 rfl (K.get hi.le h1 4915 rfl (by decide +kernel)) (by decide +kernel)] at h2; cases h2
    · rw [go h1 rfl (K.get hi.le h1 5677 rfl (by decide +kernel)) (by decide +kernel)] at h2; cases h2
    · rw [go h1 rfl (K.get hi.le h1 7306 rfl (by decide +kernel)) (by decide +kernel)] at h2; cases h2
  have hlen : Site.length = 7598 := by decide
  rw [hlen] at hp
  rw [← Bool.not_eq_true, inS_iff] at no
  rw [inS_iff]
  by_contra h
  simp only [loadN, loadS, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at no h
  omega

theorem load_line (hw : wp t = 9) (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) :
    ((line (H.st t i).pc).2.mask.isSome → easy (line (H.st t i).pc).2 = true) ∧ (infoLoads.contains (H.st t i).pc = true → (H.st t i).pc = 5395 ∨ (H.st t i).pc = 5396) := by
  have h := List.all_eq_true.1 load_lines_easy _ (List.mem_range.2 hp)
  rw [H.load_lines hw hn past hi hp] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨fun hs => h.1.resolve_left (by cases hm : (line (H.st t i).pc).2.mask <;> simp [hm] at hs ⊢), fun hs => ?_⟩
  rw [hs] at h; simpa using h.2

theorem load_fine (hw : wp t = 9) (hn : n ≤ (H.runs t).length) (past : H.Past t n) : Fine (H.runs t) (H.st t) n := fun hi hr hm =>
  H.easy_meets hr ((H.load_line hw hn past hi.le ((H.st_tape t).lt H.setup hr)).1 hm)

theorem load_told (hw : wp t = 9) (h1 : t'.1 = t.1) (h2 : wp t' = wp t) {I I' : Nat} (hI : I ≤ (H.runs t).length) (hI' : I' ≤ (H.runs t').length)
    (past : H.Past t I) (past' : H.Past t' I') (well : H.Well t I) (well' : H.Well t' I') : Told2 (H.st t) (H.st t') I I' :=
  H.told2 h1 h2 hI hI' past past' well well' fun {i i'} hi hi' g hp h x hx _ => by
    refine H.read_info (by omega) (by omega) (past.mono (by omega)) (past'.mono (by omega)) g hp ?_ x hx
    rcases (H.load_line hw hI past hi.le ((H.st_tape t).lt H.setup (List.getElem?_eq_getElem (by omega)))).2 h with h | h <;> rw [h] <;> rfl

theorem load_well (hw : wp t = 9) (past : H.Past t n) : H.Well t n := by
  rcases H.whole with all | clean
  · have here : ∀ (u : Thread k) (m : Nat), H.Past u m := fun u m _ _ _ _ _ _ _ hz => all hz
    have key : ∀ m, ∀ (u : Thread k) i r, u.1 = t.1 → wp u = 9 → (H.runs u)[i]? = some r → (line (H.st u i).pc).2.mask.isSome → (H.st u i).meets = m → r.fails = false := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        have wl : ∀ (u : Thread k) i r, u.1 = t.1 → wp u = 9 → (H.runs u)[i]? = some r → (line (H.st u i).pc).2.mask.isSome → (H.st u i).meets = m → H.Well u i := by
          intro u i r h1 h2 hr hm hc j hj s hs hms
          have hi := (List.getElem?_eq_some_iff.1 hr).1
          have T := H.st_tape u
          have := T.counts H.setup hs (H.load_fine h2 hi.le (here u i) hj hs hms)
          have := T.mono H.setup (i := j + 1) (j := i) hj hi.le
          exact ih _ (by omega) u j s h1 h2 hs hms rfl
        intro u i r h1 h2 hr hm hc
        have hi := (List.getElem?_eq_some_iff.1 hr).1
        refine H.easy_good hr ((H.load_line h2 hi.le (here u i) le_rfl ((H.st_tape u).lt H.setup hr)).1 hm) (here u (i + 1)).here fun {v j s l o ins} h3 h4 hs hx hc' => ?_
        have hj := (List.getElem?_eq_some_iff.1 hs).1
        have hmv : (line (H.st v j).pc).2.mask.isSome := by rw [(H.offer hs hx).2.2.1]; rfl
        have h5 := wl u i r h1 h2 hr hm hc
        have h6 := wl v j s (h3.trans h1) (h4.trans h2) hs hmv (hc'.trans hc)
        exact (agree H.setup (H.st_tape u) (H.st_tape v) h3 h4 hi hj hm hmv hc'.symm (H.load_fine h2 hi.le (here u i)) (H.load_fine (h4.trans h2) hj.le (here v j))
          (H.load_told h2 h3 h4 hi.le hj.le (here u i) (here v j) h5 h6)).1.2.symm
    exact fun i _ r hr hm => key _ t i r rfl hw hr hm rfl
  · exact fun i hi r hr _ => H.clean_of clean hr (past i hi)

/-- **At a common count** two lanes of the output warp are at one line with the same shared numbers, and so all the way there. -/
theorem load_agree (hw : wp t = 9) (h1 : t'.1 = t.1) (h2 : wp t' = wp t) {I I' : Nat} (hI : I < (H.runs t).length) (hI' : I' < (H.runs t').length)
    (past : H.Past t I) (past' : H.Past t' I') (hm : (line (H.st t I).pc).2.mask.isSome) (hm' : (line (H.st t' I').pc).2.mask.isSome) (hc : (H.st t I).meets = (H.st t' I').meets) :
    (Tog (H.st t) (H.st t') I I' ∧ (H.st t I).pc = (H.st t' I').pc) ∧ (∀ i ≤ I, ∃ i' ≤ I', Tog (H.st t) (H.st t') i i') ∧ ∀ i' ≤ I', ∃ i ≤ I, Tog (H.st t) (H.st t') i i' :=
  agree H.setup (H.st_tape t) (H.st_tape t') h1 h2 hI hI' hm hm' hc (H.load_fine hw hI.le past) (H.load_fine (h2.trans hw) hI'.le past')
    (H.load_told hw h1 h2 hI.le hI'.le past past' (H.load_well hw past) (H.load_well (h2.trans hw) past'))

end History
end Lachesis.GatedDelta
