import Kernels.MegaMoeEightGpus.Meet
import Kernels.MegaMoeEightGpus.Crew
import Kernels.MegaMoeEightGpus.Crowd
import Kernels.MegaMoeEightGpus.World
import Kernels.MegaMoeEightGpus.SmallDef

/-!
# The lanes of a warp meet

By induction on the number of a meeting: where the meetings before went well, the lanes that come to the next come to one line with the same shared numbers (`agree`), so it goes well (`Nx.meets_well`). What is asked besides, `Prem`, is what the lanes read of others' words. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} (W : World k C)

/-- Lanes that are together offer one operand where they must. -/
theorem arg_alike {e e' : Env Nat Loc} {ρ ρ' : Valuation} {s s' z z' : State} {r r' : Rec} (N : Nx e ρ s r s') (N' : Nx e' ρ' z r' z') (hp : s.pc = z.pc) (h : Same ρ ρ') {i : Instr Nat} (hl : line s.pc = (none, i)) (hk : askI i = true) : argOf e s i = argOf e' z i := by
  have hu := line_unif N.lt
  have hc : together s.pc = true := meets_tog N.lt (by rw [hl]; cases i <;> first | rfl | (exfalso; simp [askI] at hk; done))
  unfold Un.lineU at hu
  rw [hl] at hu
  simp only [show un.cv s.pc = true from hc, ↓reduceIte, Option.isNone_none, Bool.true_and] at hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hu
  have ha := hu.2.1.resolve_left (by cases i <;> first | (exfalso; simp [askI] at hk; done) | (intro h; simp [Instr.mask] at h; done))
  have ha := (Bool.and_eq_true_iff.1 ha).1
  have key : ∀ {a : Src Nat}, un.src (bankAt s.pc) a = true → s.val e a = z.val e' a := fun hs => by
    obtain ⟨t, h1, h2⟩ := h.src hs
    rw [rd_ok N.win N.lt32 N.on.2 h1, rd_ok N'.win N'.lt32 N'.on.2 (hp ▸ h1), h2]
  cases i <;> first | (exfalso; simp [askI] at hk; done) | skip
  all_goals simp only [Un.alike, Bool.and_eq_true] at ha
  all_goals simp only [argOf, TState.barId]
  all_goals first | rw [key ha] | rw [key ha.1, key ha.2]

namespace World

abbrev pc (t : Thread k) (i : Nat) : Nat := (W.st t i).pc

theorem way (t : Thread k) : Way (env k t) (W.runs t) (W.last t) (W.st t) (W.ρ t) := ⟨W.tape t, W.set.text t, W.set.win_lt t⟩
/-- What any thread of the program issued, another launch's too. -/
theorem later (u : k.Th) : Prog.Later (k.prog.env u) (k.prog.env u).start (W.X.all u) := W.X.issues u
theorem nx {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) : Nx (env k t) (W.ρ t i) (W.st t i) r (W.st t (i + 1)) := (W.way t).nx' hr

/-- All that a thread issued before record `i` is in the execution. -/
def Past (t : Thread k) (i : Nat) : Prop := ∀ m < i, W.Done t m

/-- Two threads of one warp. -/
def Mate (t u : Thread k) : Prop := t.1 = u.1 ∧ wp t = wp u

variable {W}

theorem past_of {e : W.E} {t : Thread k} {i k' : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) k' y) : W.Past t i := fun _ hm _ _ _ hz => W.back h (.inl hm) hz

theorem Past.mono {t : Thread k} {i j : Nat} (h : W.Past t i) (hj : j ≤ i) : W.Past t j := fun m hm => h m (by omega)

theorem covered : Crew.Covered W.X.all W.H := fun ha hk hw => W.X.back ha (.inr ⟨rfl, hk⟩) hw

theorem mates (W : World k C) {t u : Thread k} (h : Mate t u) : Mates (env k t) (env k u) := by
  obtain ⟨h1, h2⟩ := h
  have hw : (env k t).window = (env k u).window := by rw [W.set.window, W.set.window, h1]
  have len : (env k t).code.length = (env k u).code.length ∧ (env k t).entry = (env k u).entry := by rw [env_code, env_code, env_entry, env_entry]; exact ⟨rfl, rfl⟩
  have hl : (env k t).elected = (env k u).elected := by
    have h3 : (env k t).leader = (env k u).leader := by
      rw [env_leader, env_leader]
      change k.ℓ.leader t.1 (t.2.val / 32) = k.ℓ.leader u.1 (u.2.val / 32)
      rw [h1, show t.2.val / 32 = u.2.val / 32 from h2]
    funext m
    simp only [Env.elected, Env.peers, Env.mates, W.set.lanes, h3]
  refine ⟨W.set.text t, W.set.text u, len.1, hw, W.set.win_lt t, ?_, ?_, rfl, len.2, hl⟩
  · funext m n
    rw [env_meet, env_meet, h1, show t.2.val / 32 = u.2.val / 32 from h2]
  · intro v hv
    by_cases h4 : v < 4
    · have hne : v ≠ 1 ∧ v ≠ 2 := by
        constructor <;> rintro rfl <;> exact absurd hv (by decide +kernel)
      have hv' : v = 0 ∨ v = 3 := by omega
      simp only [first, h4, ite_true]
      change ((env k t).start.regs v).getD 0 = ((env k u).start.regs v).getD 0
      rw [W.set.initial t, W.set.initial u, h1]
      rcases hv' with rfl | rfl <;> rfl
    · simp only [first, h4, ite_false, hw]

theorem meet_word {t : Thread k} {n : Nat} : (env k t).meet full n = k.own (.meet t.1 (wp t) full n) := env_meet t full n

/-- A meeting that a record has is at its thread's warp's word of its count, at its line. -/
theorem meets_at {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) {l : Loc} {o : Offer} {y : Offers} (h : MeetR r l o y) : (line (W.pc t i)).2.mask.isSome ∧ l = k.own (.meet t.1 (wp t) full (W.st t i).meets) ∧ o.site = W.pc t i ∧ (checkedI (line (W.pc t i)).2 = true → argOf (env k t) (W.st t i) (line (W.pc t i)).2 = some o.arg) ∧ Valid (env k t) (W.st t i) r (W.st t (i + 1)) := by
  have N := W.nx hr
  rcases N.next with hv | hf
  · obtain ⟨g, i0, hc, F⟩ := stepFacts hv
    rw [N.fetch] at hc
    have := F.meet l o y h
    cases hl : line (W.pc t i) with
    | mk g' i' =>
      rw [show line (W.st t i).pc = (g', i') from hl] at hc; cases hc
      exact ⟨this.1, by rw [this.2.2.1, N.whole hl this.1]; exact meet_word, this.2.2.2.1, this.2.2.2.2.1, hv⟩
  · exfalso
    have := (N.fails rfl hf).1
    obtain ⟨a, b, h⟩ := h
    rw [this] at h
    rcases a with _ | a
    · rcases b with _ | b <;> simp at h
    · simp at h

/-- The records at meeting lines before `i` went well. -/
def Clean (t : Thread k) (i : Nat) : Prop := ∀ {j r}, j < i → (W.runs t)[j]? = some r → (line (W.pc t j)).2.mask.isSome → r.fails = false

/-- What the lanes of a warp are owed besides their meetings. -/
structure Prem (W : World k C) (S : Thread k → Nat → Prop) : Prop where
  mate : ∀ {t u : Thread k} {n : Nat}, Mate t u → S t n → S u n
  down : ∀ {t : Thread k} {m n : Nat}, m ≤ n → S t n → S t m
  spec : ∀ {t u : Thread k} {i i' : Nat}, Mate t u → S t (W.st t i).meets → i < (W.runs t).length → i' < (W.runs u).length → W.Past t (i + 1) → W.Past u (i' + 1) → W.Clean t (i + 1) → W.Clean u (i' + 1) → Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i' → W.pc t i = W.pc u i' → Spec (W.pc t i) →
    Alike (W.pc t i) (W.st t (i + 1)) (W.st u (i' + 1))
  valid : ∀ {t : Thread k} {i : Nat} {r : Rec}, (W.runs t)[i]? = some r → (line (W.pc t i)).2.mask.isSome → S t (W.st t i).meets → W.Past t i → W.Clean t i → Valid (env k t) (W.st t i) r (W.st t (i + 1))
  side : ∀ {t : Thread k} {i : Nat} {r : Rec}, (W.runs t)[i]? = some r → (line (W.pc t i)).2.mask.isSome → S t (W.st t i).meets → W.Past t i → W.Clean t i →
    (∀ {l o y}, MeetR r l o y → ∀ q x, y q = some x → ∃ u i', Mate t u ∧ (ln u = q.val) ∧ i' < (W.runs u).length ∧ W.Past u i' ∧ W.Clean u i' ∧ W.pc u i' = W.pc t i ∧ ∃ r', (W.runs u)[i']? = some r' ∧ ∃ l y', MeetR r' l x y') →
    ((∃ (k' : Nat) (sm : Strength Rd) (v : Val), r.own[k']? = some [Ev.acc ⟨[(env k t).meet full (W.st t i).meets], .read sm (.wait (.reached ((env k t).peers full))) v⟩]) → ∀ {l o y}, MeetR r l o y → ∀ q, (y q).isSome) →
    Side (env k t) (W.st t i) r (line (W.pc t i)).2

variable {S : Thread k → Nat → Prop} (P : Prem W S)
include P

theorem Prem.counts {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hm : (line (W.pc t i)).2.mask.isSome) (hS : S t (W.st t i).meets) (hp : W.Past t i) (hc : W.Clean t i) : (W.st t (i + 1)).meets = (W.st t i).meets + 1 := by
  have N := W.nx hr
  obtain ⟨g, i0, hf, F⟩ := stepFacts (P.valid hr hm hS hp hc)
  have hl : line (W.st t i).pc = (g, i0) := Option.some.inj (N.fetch.symm.trans hf)
  have h1 := (line_tog N.lt (meets_tog N.lt hm) hl).1.resolve_left (by intro h; rw [show line (W.pc t i) = (g, i0) from hl, h] at hm; cases hm)
  subst h1
  rw [F.meets]; simp only [Guard.eval, true_and]
  rw [ite_eq_left]
  rw [show line (W.pc t i) = _ from hl] at hm; exact hm

/-- Where the meetings of smaller number went well, those before one of number `n` did. -/
theorem Prem.clean {n : Nat} (ih : ∀ m < n, ∀ {t : Thread k} {i : Nat} {r : Rec}, (W.runs t)[i]? = some r → (line (W.pc t i)).2.mask.isSome → W.Done t i → W.Past t i → S t m → (W.st t i).meets = m → r.fails = false)
    {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hS : S t n) (hn : (W.st t i).meets = n) : W.Clean t i := by
  classical
  have hi : i < (W.runs t).length := hi
  intro j r hj hr hm
  by_contra hf
  have hlt : ∀ j < i, (W.st t j).meets ≤ n := fun j hj => hn ▸ (W.way t).mono (W.way t).code (W.way t).small hj.le (by omega)
  have ex : ∃ j, j < i ∧ (line (W.pc t j)).2.mask.isSome ∧ ∃ r, (W.runs t)[j]? = some r ∧ r.fails ≠ false := ⟨j, hj, hm, r, hr, hf⟩
  obtain ⟨h1, h2, r', h3, h4⟩ := Nat.find_spec ex
  have hmin := fun m (hm : m < Nat.find ex) => Nat.find_min ex hm
  generalize Nat.find ex = j0 at h1 h2 h3 hmin
  have hcl : W.Clean t j0 := fun {a ra} ha hra hma => by
    by_contra hx
    exact hmin a ha ⟨by omega, hma, ra, hra, hx⟩
  have hSj : S t (W.st t j0).meets := P.down (hlt j0 h1) hS
  have h5 := P.counts h3 h2 hSj (hp.mono h1.le) hcl
  have h6 := (W.way t).mono (W.way t).code (W.way t).small (i := j0 + 1) (j := i) (by omega) hi.le
  exact h4 (ih _ (by omega) h3 h2 (hp j0 h1) (hp.mono h1.le) hSj rfl)

theorem Prem.meet {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hc : W.Clean t i) (hc' : W.Clean u i')
    (h1 : (line (W.pc t i)).2.mask.isSome) (h2 : (line (W.pc u i')).2.mask.isSome) (hS : S t (W.st t i).meets) (hn : (W.st t i).meets = (W.st u i').meets) :
    (Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i' ∧ W.pc t i = W.pc u i') ∧ ∀ j ≤ i, ∃ j' ≤ i', Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) j j' := by
  refine agree (W.tape t) (W.tape u) (W.mates hm) hi hi' h1 h2 hn (fun h h3 h4 => hc h h3 h4) (fun h h3 h4 => hc' h h3 h4) ?_ ?_
  · intro j j' r r' hj hj' hr hr' hnn l o o' y y' h3 h4
    obtain ⟨-, hl, -⟩ := meets_at hr h3
    obtain ⟨⟨a, b, h3'⟩, a', b', h4'⟩ := And.intro h3 h4
    have e1 : ownAt W.X.all t j a b = some (.meet l o y) := by simp only [ownAt, hr, Option.bind_eq_bind, Option.bind_some]; exact h3'
    have e2 : ownAt W.X.all u j' a' b' = some (.meet l o' y') := by simp only [ownAt, hr', Option.bind_eq_bind, Option.bind_some]; exact h4'
    refine ⟨⟨(env k t).lane, o, (W.met _ _ _ _ _ _ _ e1 _ _).2 ⟨t, j, a, b, y, e1, rfl⟩⟩, ?_⟩
    funext q
    apply Option.ext
    intro x
    change y q = some x ↔ y' q = some x
    rw [W.met _ _ _ _ _ _ _ e1 q x, W.met _ _ _ _ _ _ _ e2 q x]
  · intro j j' hj hj' hT hpc hSp
    exact P.spec hm (P.down ((W.way t).mono (W.way t).code (W.way t).small hj.le hi.le) hS) (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) (fun h3 h4 h5 => hc (by omega) h4 h5) (fun h3 h4 h5 => hc' (by omega) h4 h5) hT hpc hSp

omit P in
theorem _root_.Lachesis.MegaMoeEightGpus.own_of {runs : k.Th → List Rec} {t : Thread k} {i : Nat} {r : Rec} (hr : (runs t)[i]? = some r) {a b : Nat} {x : Ev Loc} : ownAt runs t i a b = some x ↔ (r.own[a]?).bind (·[b]?) = some x := by
  simp only [ownAt, hr, Option.bind_eq_bind, Option.bind_some]

/-- **Every meeting goes well.** -/
theorem Prem.good : ∀ n, ∀ {t : Thread k} {i : Nat} {r : Rec}, (W.runs t)[i]? = some r → (line (W.pc t i)).2.mask.isSome → W.Done t i → W.Past t i → S t n → (W.st t i).meets = n → r.fails = false := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t i r hr hm hd hp hS hn
  rcases W.X.whole with hw | hw
  swap
  · rw [fails_iff]
    intro st hst hf
    obtain ⟨a, h1⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨b, h2⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h1]; exact h2) : ownAt W.X.all t i a b = some .fail)
    exact hw he
  have ih' := fun m hm {t i r} => @ih m hm t i r
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have hc : W.Clean t i := P.clean ih' hil hp hS hn
  have N := W.nx hr
  have mates : ∀ {l o y}, MeetR r l o y → ∀ q x, y q = some x → ∃ u i', Mate t u ∧ (ln u = q.val) ∧ i' < (W.runs u).length ∧ W.Past u i' ∧ W.Clean u i' ∧ W.pc u i' = W.pc t i ∧ x.site = W.pc t i ∧ Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i' ∧ (∃ r', (W.runs u)[i']? = some r' ∧ ∃ l y', MeetR r' l x y') ∧ (checkedI (line (W.pc t i)).2 = true → argOf (env k u) (W.st u i') (line (W.pc t i)).2 = some x.arg) := by
    intro l o y h q x hx
    obtain ⟨-, hl, -⟩ := meets_at hr h
    obtain ⟨a, b, h'⟩ := h
    obtain ⟨u, i', a', b', y', e2, hq⟩ := (W.met _ _ _ _ _ _ _ ((own_of hr).2 h') q x).1 hx
    obtain ⟨u, rfl⟩ := Crew.whose W.later e2 (l := .meet t.1 (wp t) full (W.st t i).meets) (by rw [hl]; exact List.mem_singleton_self _)
    obtain ⟨r', hr'⟩ : ∃ r', (W.runs u)[i']? = some r' := by
      simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at e2; exact e2.imp fun _ h => h.1
    obtain ⟨h1, h2, h3, h4, -⟩ := meets_at hr' ⟨a', b', (own_of hr').1 e2⟩
    rw [hl] at h2
    obtain ⟨c1, c2, -, c3⟩ := Front.Loc.meet.inj (Prod.mk.inj h2).2
    have hM : Mate t u := ⟨Fin.ext c1, c2⟩
    have hil' : i' < (W.runs u).length := (List.getElem?_eq_some_iff.1 hr').1
    have hpu : W.Past u i' := fun m _ _ _ _ hz => hw u m hz
    have hcu : W.Clean u i' := P.clean ih' hil' hpu (P.mate hM hS) (by rw [← c3]; exact hn)
    obtain ⟨⟨hT, hpc⟩, -⟩ := P.meet hM hil hil' hp hpu hc hcu hm h1 (hn ▸ hS) c3
    refine ⟨u, i', hM, by rw [← hq]; exact Setup.lane u |>.symm, hil', hpu, hcu, hpc.symm, by rw [h3, ← hpc], hT, ⟨r', hr', _, _, a', b', (own_of hr').1 e2⟩, fun hk => ?_⟩
    rw [hpc] at hk ⊢; exact h4 hk
  have full : (∃ (k' : Nat) (sm : Strength Rd) (v : Val), r.own[k']? = some [Ev.acc ⟨[(env k t).meet full (W.st t i).meets], .read sm (.wait (.reached ((env k t).peers full))) v⟩]) → ∀ {l o y}, MeetR r l o y → ∀ q, (y q).isSome := by
    rintro ⟨k', sm, v, hk⟩ l o y h
    obtain ⟨-, rfl, -⟩ := meets_at hr h
    rw [W.set.peers, meet_word] at hk
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [hk]; rfl) : ownAt W.X.all t i k' 0 = some _)
    obtain ⟨a, b, h'⟩ := h
    exact Crew.instance_full W.set W.later W.met W.he covered W.ha ((own_of hr).2 h') he
  have hsd := P.side hr hm (hn ▸ hS) hp hc (fun h q x hx => ?_) full
  swap
  · obtain ⟨u, i', h1, h2, h3, h4, h5, h6, -, -, h7, -⟩ := mates h q x hx
    exact ⟨u, i', h1, h2, h3, h4, h5, h6, h7⟩
  generalize hl : line (W.pc t i) = l at hm hsd; obtain ⟨g, i0⟩ := l
  have hg := (line_tog N.lt (meets_tog N.lt (by rw [show line (W.st t i).pc = _ from hl]; exact hm)) hl).1.resolve_left (by intro h; rw [h] at hm; cases hm)
  subst hg
  refine N.meets_well hl hm ?_ ?_ hsd (W.set.lanes t) full
  · have h := List.all_eq_true.1 meet_forms (W.pc t i) (List.mem_range.2 N.lt)
    rw [hl, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · simp only [Option.isNone_iff_eq_none] at h; rw [h] at hm; cases hm
    · exact h.1
  · intro l o y h q x hx
    obtain ⟨u, i', h1, h2, h3, h4, h5, h6, h7, hT, -, h8⟩ := mates h q x hx
    refine ⟨h7, fun hk => ?_⟩
    have hk' : checkedI i0 = true := by cases i0 <;> first | rfl | (exfalso; simp [askI] at hk; done)
    have h9 := h8 (by rw [hl]; exact hk')
    obtain ⟨-, -, -, h10, -⟩ := meets_at hr h
    have h10 := h10 (by rw [hl]; exact hk')
    rw [hl] at h9 h10
    obtain ⟨r', hr'⟩ : ∃ r', (W.runs u)[i']? = some r' := ⟨_, List.getElem?_eq_getElem h3⟩
    have := arg_alike N (W.nx hr') h6.symm hT.same hl hk
    rw [h9, h10] at this
    exact (Option.some.inj this).symm
end World
end Lachesis.MegaMoeEightGpus
