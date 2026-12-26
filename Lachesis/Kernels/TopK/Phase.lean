import Kernels.TopK.Writes
import Kernels.TopK.Ticks

/-! # One phase of a block: where its writes can be, whatever it is told -/

namespace Lachesis.TopK
open Front Exec Phased World

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- An event of record `i` of thread `t`, or of the copy issued there. -/
def Of (G : Exec (ids (Thread k) Nat Nat Loc) E) (w : E) (t : Thread k) (i : Nat) : Prop := (∃ k' x, G.ev w = .own t (t, i) k' x) ∨ ∃ j a k' x, G.ev w = .unit j a ∧ G.ev j = .own t (t, i) k' x

/-- Block `c`'s events before its phase `b` in step `σ` of its cluster, and the cluster's before the step. -/
def Old (k : KLaunch) (runs : Thread k → List Rec) (c b σ : Nat) (t : Thread k) (i : Nat) : Prop := t.1.val = c ∧ rnd (runs t) i < b ∨ rw_ k t.1 = rw_ k c ∧ cr (runs t) i < σ
def Past (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (c b σ : Nat) (w : E) : Prop := G.IsInit w ∨ ∃ t i, Of G w t i ∧ Old k runs c b σ t i
def Later (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (c b σ : Nat) (e : E) : Prop := ∃ (t : Thread k) (i k' : Nat) (fp : Fp) (o : Op Empty .thread), G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ (t.1.val = c ∧ b ≤ rnd (runs t) i ∧ σ ≤ cr (runs t) i ∨ rw_ k t.1 = rw_ k c ∧ σ < cr (runs t) i)

theorem Later.mk {c b σ : Nat} {e : E} {t : Thread k} {i k' : Nat} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩)) (hc : t.1.val = c) (h1 : b ≤ rnd (runs t) i) (h2 : σ ≤ cr (runs t) i) : Later runs G c b σ e :=
  ⟨t, i, k', fp, o, he, .inl ⟨hc, h1, h2⟩⟩

theorem Of.unique {w : E} {t t' : Thread k} {i i' : Nat} (h : Of G w t i) (h' : Of G w t' i') : t = t' ∧ i = i' := by
  rcases h with ⟨_, _, h⟩ | ⟨j, _, _, _, h, hj⟩ <;> rcases h' with ⟨_, _, h'⟩ | ⟨j', _, _, _, h', hj'⟩
  · rw [h] at h'; simp at h'; exact ⟨h'.1, h'.2.1.2⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'
  · rw [h] at h'; obtain ⟨rfl, -⟩ := Event.unit.inj h'; rw [hj] at hj'; simp at hj'; exact ⟨hj'.1, hj'.2.1.2⟩

theorem World.WriteAt.of {w : E} {l : Loc} {t : Thread k} {i : Nat} (h : World.WriteAt d runs G n w l t i) : Of G w t i ∧ i < n t := by
  cases h with
  | own he _ hi => exact ⟨.inl ⟨_, _, he⟩, hi⟩
  | copy hi _ _ _ hj hc => rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ⟨.inr ⟨_, _, _, _, h, hj⟩, hi⟩

theorem World.WriteAt.writes {w : E} {l : Loc} {t : Thread k} {i : Nat} (h : World.WriteAt d runs G n w l t i) : G.Writes w ∧ G.In w l := by
  cases h with
  | own he ho _ _ hl => exact ⟨by simp [Exec.Writes, Exec.acc?, he, ho], by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl⟩
  | copy _ _ _ _ _ hc => rcases hc with ⟨h, hl⟩ | ⟨h, hl⟩ <;> exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Access.signal], by simpa [Exec.In, Exec.fp, h, Ev.fp, Access.signal] using hl⟩

/-- The threads of a cluster's row and what all threads do, whatever they are told: `Gx i` is where row `i` writes global memory, `D t` where `t`'s copies go. -/
structure Rules (k : KLaunch) (d : KDecoded) (T0 : Thread k → Tree) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (M0 : Mem) (Inp : Loc → Prop) (Gx : Nat → Loc → Prop) (D : Nat → Loc → Prop) : Prop where
  world : World k d T0 runs G n
  told : Told k d runs n M0 Inp
  glob : ∀ {w l t i}, World.WriteAt d runs G n w l t i → (∃ i o, l = .heap i o) ∨ (∃ v o, l = .byte v none o) → Gx (rw_ k t.1) l
  once : ∀ {w l t i}, World.WriteAt d runs G n w l t i → (∀ x, G.ev w ≠ .own t (t, i) 0 x) → rnd (runs t) i = 1 ∧ cr (runs t) i = 0 ∧ D t.1 l
  inp : ∀ {w l t i}, World.WriteAt d runs G n w l t i → ¬Inp l ∧ ¬∃ b, l = .byte parameter.name none b

/-- **Where the threads of block `c` stand at the start of a phase**: at `Ts`, or, stopped, in no record from there on. -/
structure Begin (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (M0 : Mem) (Inp X : Loc → Prop) (S : Nat → Nat → Option (List Nat)) (c b σ : Nat) (I : Thread k → Nat) (L0 : Nat → List Nat) (m0 : Nat → Nat) (Ts : Thread k → Tree) (t : Thread k) : Prop where
  stand : Stand k d runs n M0 Inp X (S (t.2.val / 32)) t (I t) (L0 (t.2.val / 32)) (Ts t) (m0 (t.2.val / 32)) (2 * σ)
  bars : rnd (runs t) (I t) = b
  le : I t ≤ n t
  first : ∀ j < I t, rnd (runs t) j < b ∨ cr (runs t) j < σ

structure Gone (runs : Thread k → List Rec) (n : Thread k → Nat) (b σ : Nat) (I : Thread k → Nat) (m0 : Nat → Nat) (t : Thread k) : Prop where
  le : n t ≤ I t
  safe : ¬Stall runs n
  none : ∀ j r, j ≤ n t → (runs t)[j]? = some r → rnd (runs t) j < b ∨ cr (runs t) j < σ
  met : ∀ j r, j ≤ n t → (runs t)[j]? = some r → isMeet r = true → mc (runs t) j < m0 (t.2.val / 32)
  bar : ∀ j r, j ≤ n t → (runs t)[j]? = some r → r.isBar = true → rnd (runs t) j < b
  arr : ∀ j r, j ≤ n t → (runs t)[j]? = some r → isArr r = true → cc (runs t) j < 2 * σ

section
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} (Ru : Rules k d T0 runs G n M0 Inp Gx D)
  {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {c b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree}
  (Bg : ∀ t : Thread k, t.1.val = c → Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∨ Gone runs n b σ I m0 t)
include Ru Bg

omit Ru in
theorem Begin.start {t : Thread k} (hc : t.1.val = c) : Start k d runs n M0 Inp X (S (t.2.val / 32)) t I (L0 (t.2.val / 32)) Ts (m0 (t.2.val / 32)) (2 * σ) := by
  intro u hu hw
  rcases Bg u (by rw [hu, hc]) with h | h
  · left; have := h.stand; rwa [hw] at this
  · right; intro hn j r hr hm
    have := h.met j r (by rw [hn]; exact (List.getElem?_eq_some_iff.1 hr).1.le) hr hm
    rwa [hw] at this

omit Ru Bg in
theorem cr_mono {rs : List Rec} {i j : Nat} (h : i ≤ j) : cr rs i ≤ cr rs j := count_mono h
omit Ru Bg in
theorem cc_mono {rs : List Rec} {i j : Nat} (h : i ≤ j) : cc rs i ≤ cc rs j := count_mono h

/-- **A record of the phase is seen.** -/
theorem seen {t : Thread k} (hc : t.1.val = c) {j : Nat} {r : Rec} (hr : (runs t)[j]? = some r) (hj : j ≤ n t) (h1 : rnd (runs t) j = b) (h2 : cr (runs t) j = σ) :
    I t ≤ j ∧ Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∧ Seen k d runs n (S (t.2.val / 32)) t (I t) (L0 (t.2.val / 32)) (Ts t) (m0 (t.2.val / 32)) (2 * σ) j r := by
  rcases Bg t hc with h | h
  · have hi : I t ≤ j := by
      by_contra hn
      have := h.first j (by omega); omega
    refine ⟨hi, h, Ru.world.cover Ru.told (Begin.start Bg hc) h.stand (by omega) hr hj ?_ hi⟩
    have := Ru.world.cr_eq (t := t) (i := j); omega
  · have := h.none j r hj hr; omega

omit Bg in
/-- A write is at a node, its action not a meeting. -/
theorem seen_node {w : E} {l : Loc} {t : Thread k} {i0 j m0 c0 : Nat} {S : Nat → Option (List Nat)} {L0 : List Nat} {T : Tree} {r : Rec} (hB : IsB l) (hw : World.WriteAt d runs G n w l t j) (hr : (runs t)[j]? = some r) (hs : Seen k d runs n S t i0 L0 T m0 c0 j r) :
    ∃ i L a K ans, Vis k d runs n S t i0 L0 T m0 c0 i L (.act a K) (mc (runs t) j) ∧ i ≤ j ∧
      Did (env k d t) (mc (runs t) j) (cc (runs t) j) a ans r ∧ cc (runs t) j = c0 ∧ a.meets = 0 ∧ (∀ R : Loc → Prop, a.into (env k d t) R → R l) ∧ ∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r' := by
  have none (h : In' (env k d t) (·.into (env k d t) fun _ => False) (mc (runs t) j) (cc (runs t) j) r) : False := hw.into Ru.world hr h
  cases hs with
  | quiet h => exact (none (.quiet h)).elim
  | fail h => exact (none (.fail h)).elim
  | bad h => 
    cases hw with
    | own he ho hi hr' hl hR =>
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      obtain ⟨_, q, _, h0, -, hr2, hx, -⟩ := Ru.world.own he
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain rfl := Option.some.inj (hr.symm.trans hr2)
      cases h with
      | off | arg => rcases q with _ | q <;> simp [StepOut.fail] at hx
      | lone => rcases q with _ | _ | q <;> simp [meetRec, StepOut.fail] at hx
                obtain ⟨rfl, rfl⟩ := hx; simp at hl; subst hl; exact hB.elim
    | copy _ hr' => obtain rfl := Option.some.inj (hr.symm.trans hr'); cases h
  | @node i L a K ans v hij hd hcc hq =>
    rw [← hcc] at hd
    have hinto (R : Loc → Prop) (hR : a.into (env k d t) R) : R l := hw.into Ru.world hr (.did hd hR)
    refine ⟨i, L, a, K, ans, v, hij, hd, hcc, ?_, hinto, hq⟩
    by_contra ha
    exact hinto (fun _ => False) (by cases a <;> first | trivial | exact (ha rfl).elim)
  | @await s ans hd =>
    exfalso
    cases hw with
    | own he ho hi hr' hl hR =>
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      obtain ⟨_, q, _, h0, -, hr2, hx, -⟩ := Ru.world.own he
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      obtain rfl := Option.some.inj (hr.symm.trans hr2)
      exact (hd.wrote (R := fun _ => False) trivial (.inr ⟨_, rfl⟩) (fun n => ⟨_, Ru.world.set.round t n⟩) (fun _ => id) hx ho hl hB).1
    | copy _ hr' =>
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      obtain ⟨_, _, _, _, _, _, _, _, _, h, -⟩ := hd.unit (by simp [tileRec]); cases h

/-- A write of the phase is at a node, its action not a meeting. -/
theorem write_node {w : E} {l : Loc} {t : Thread k} {j : Nat} (hB : IsB l) (hw : World.WriteAt d runs G n w l t j) (hc : t.1.val = c) (h1 : rnd (runs t) j = b) (h2 : cr (runs t) j = σ) :
    I t ≤ j ∧ Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t ∧ ∃ r i L a K ans, (runs t)[j]? = some r ∧ Vis k d runs n (S (t.2.val / 32)) t (I t) (L0 (t.2.val / 32)) (Ts t) (m0 (t.2.val / 32)) (2 * σ) i L (.act a K) (mc (runs t) j) ∧ i ≤ j ∧
      Did (env k d t) (mc (runs t) j) (cc (runs t) j) a ans r ∧ cc (runs t) j = 2 * σ ∧ a.meets = 0 ∧ (∀ R : Loc → Prop, a.into (env k d t) R → R l) ∧ ∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r' := by
  obtain ⟨-, hj⟩ := hw.of
  obtain ⟨r, hr⟩ : ∃ r, (runs t)[j]? = some r := by cases hw <;> exact ⟨_, ‹_›⟩
  obtain ⟨hi, hb, hs⟩ := seen Ru Bg hc hr hj.le h1 h2
  obtain ⟨i, L, a, K, ans, h⟩ := seen_node Ru hB hw hr hs
  exact ⟨hi, hb, r, i, L, a, K, ans, hr, h⟩

omit Ru Bg in
theorem bytes_ne {e : Env Reg Loc} {w : Win} {al q a : Nat} {fp : Fp} (he : e.bytes w al (q + 1) a = some fp) : fp ≠ [] := by
  rintro rfl
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨_, -, he⟩ := he
  have := (mapM_getElem? he).1; simp at this

/-- The record of a one added to the word `x`. -/
def xrec (x : Fp) (v : Val) : Rec := ⟨[[.acc ⟨x, atomOp (.alu (.add 32)) 1 v⟩]], []⟩

/-- Whether the record is an atomic's. -/
def isAtom (r : Rec) : Bool := match r.own with | [[.acc ⟨_, .rmw _ (.atom ..) _ _⟩]] => true | _ => false

omit Ru Bg in
theorem Did.isAtom {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec} (hd : Did e m c a ans r) (h : TopK.isAtom r = true) : ∃ op p v, a = .atom op p v := by
  cases hd with
  | atom => exact ⟨_, _, _, rfl⟩
  | @ld _ _ _ _ fps cs =>
    exfalso; unfold TopK.isAtom at h
    cases hz : fps.zip cs with
    | nil => simp [hz] at h
    | cons z zs => cases zs <;> simp [hz] at h
  | @st _ _ _ vs fps =>
    exfalso; unfold TopK.isAtom at h
    cases hz : fps.zip vs with
    | nil => simp [hz] at h
    | cons z zs => cases zs <;> simp [hz] at h
  | _ => first | (simp [TopK.isAtom, failRec, meetRec, barRec, arrRec, awaitRec, tileRec] at h; done) | exact ⟨_, _, _, rfl⟩

omit Ru Bg in
theorem Quiet.isAtom {r : Rec} (h : Quiet r) : TopK.isAtom r = false := by
  obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := h
  · simp [TopK.isAtom, h1]
  · unfold TopK.isAtom
    split
    · rename_i h2; rw [h1] at h2; simp only [List.cons.injEq, and_true] at h2; subst h2
      exact (hq _ (.head _)).elim
    · rfl

open Classical in
/-- The ones added to `x` before record `i`. -/
noncomputable def xc (x : Fp) (rs : List Rec) (i : Nat) : Nat := ((rs.take i).filter fun r => decide (∃ v, r = xrec x v)).length

/-- What thread `t` was told at `x` in the phase before record `i` is less than `B`. -/
def Small (runs : Thread k → List Rec) (I : Thread k → Nat) (x : Fp) (B : Nat) (t : Thread k) (i : Nat) : Prop := ∀ j v, I t ≤ j → j < i → (runs t)[j]? = some (xrec x v) → ∃ m, v = .num m ∧ m < B

omit Ru Bg in
theorem Small.mono {x : Fp} {B : Nat} {t : Thread k} {i i' : Nat} (h : Small runs I x B t i) (hi : i' ≤ i) : Small runs I x B t i' := fun j v h1 h2 => h j v h1 (by omega)

omit Bg in
/-- **Along a phase's nodes what the thread may still do is bounded**, by what it is told in the phase. -/
theorem fine_vis {M1 : Mem} {Inp1 : Loc → Prop} {R A : Loc → Prop} {x : Fp} {B r0 : Nat} (hx : x = [] ∨ B ≤ 2 ^ 32) {t : Thread k} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) (hto : ∀ {j m c' : Nat} {r : Rec} {a : Act} {ans : List Nat}, I t ≤ j → j < n t → rnd (runs t) j = b → cc (runs t) j = 2 * σ → (runs t)[j]? = some r → Did (env k d t) m c' a ans r → a.told (env k d t) M1 Inp1 ans) (hf : Free (env k d t) M1 Inp1 R A x B r0 (Ts t))
    {i L T m} (v : Vis k d runs n (S (t.2.val / 32)) t (I t) (L0 (t.2.val / 32)) (Ts t) (m0 (t.2.val / 32)) (2 * σ) i L T m) : rnd (runs t) i = b → Small runs I x B t i → ∃ r', Free (env k d t) M1 Inp1 R A x B r' T ∧ r' + xc x (runs t) i = r0 + xc x (runs t) (I t) := by
  classical
  have hq0 {j : Nat} {r : Rec} (hr : (runs t)[j]? = some r) (h : ∀ v, r ≠ xrec x v) : xc x (runs t) (j + 1) = xc x (runs t) j := by
    have := count_succ (p := fun r => decide (∃ v, r = xrec x v)) hr
    rw [xc, xc, this, ite_eq_right (by simpa using h), Nat.add_zero]
  have far {r : Rec} (h : isAtom r = false) : ∀ v, r ≠ xrec x v := by rintro v rfl; cases h
  have quiet {i j : Nat} (hij : i ≤ j) (h : ∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r') : xc x (runs t) j = xc x (runs t) i := by
    induction hij with
    | refl => rfl
    | @step j hij ih =>
      rw [← ih fun i' h1 h2 => h i' h1 (by omega)]
      cases hr : (runs t)[j]? with
      | none => rw [xc, xc, List.take_add_one, hr]; simp
      | some r => exact hq0 hr (far (h j hij (by omega) r hr).isAtom)
  induction v with
  | start => exact fun _ _ => ⟨r0, hf, rfl⟩
  | tau _ ih => intro h1 h2; obtain ⟨r', h3, h4⟩ := ih h1 h2; exact ⟨r', h3, h4⟩
  | @step i L a K m j r ans L' h hj hn hr hm hd hc hl hq ih =>
    intro h1 h2
    have hij : rnd (runs t) i ≤ rnd (runs t) (j + 1) := rnd_mono _ (by omega)
    have hib : b ≤ rnd (runs t) i := by rw [← hb.bars]; exact rnd_mono _ (h.stand Ru.told hb.stand).2.1
    have hnb : r.isBar = false := by
      by_contra hb'
      have := rnd_lt hr (by simpa using hb') (show j < j + 1 by omega)
      have := rnd_mono (runs t) hj; omega
    obtain ⟨r', h3, h4⟩ := ih (by omega) (h2.mono (by omega))
    have hsh := (hd.shape (words Ru.world.set t)).2.2.2
    have hIi := (h.stand Ru.told hb.stand).2.1
    have ht := hto (by omega) hn (by have := rnd_mono (runs t) hj; have := rnd_mono (runs t) (show j ≤ j + 1 by omega); omega) (by have h1 := (h.stand Ru.told hb.stand).1.cur.cc; have h2 := hc.cc; have h3 := cc_mono (rs := runs t) hj; have h4 := cc_mono (rs := runs t) (show j ≤ j + 1 by omega); omega) hr hd
    have same (hr' : ∀ v, r ≠ xrec x v) : xc x (runs t) (j + 1) = xc x (runs t) i := (hq0 hr hr').trans (quiet hj hq)
    have other (ha : ∀ op p v, a ≠ .atom op p v) : ∀ v, r ≠ xrec x v := far (Bool.eq_false_iff.2 fun h => by obtain ⟨_, _, _, h⟩ := hd.isAtom h; exact ha _ _ _ h)
    have he : a.ends = false := by
      cases a with
      | bar s => rw [hsh.2 ⟨_, rfl⟩] at hnb; cases hnb
      | arr | await => exact hl.elim
      | _ => rfl
    rcases h3 with h3 | ⟨h5, h6⟩ | ⟨p, rfl, h5, h6, h7⟩
    · rw [he] at h3; cases h3
    · suffices hne : ∀ w, r ≠ xrec x w from ⟨r', h6 _ ht, by rw [same hne]; exact h4⟩
      rintro w rfl
      obtain ⟨op, p, v, rfl⟩ := hd.isAtom rfl
      generalize hrr : xrec x w = r1 at hd
      cases hd with
      | atomNot he => cases hrr
      | @atom _ _ _ fp v' y he hy =>
        simp only [xrec, StepOut.mk.injEq, List.cons.injEq, and_true, Ev.acc.injEq, Access.mk.injEq] at hrr
        obtain ⟨rfl, -⟩ := hrr
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (bytes_ne he)
        exact (h5 _ he l hl).2 hl
    · cases hd with
      | atomNot he => rw [h5] at he; cases he
      | @atom _ _ _ fp v' y he hy =>
        obtain rfl := Option.some.inj (h5.symm.trans he)
        have hrx : (⟨[[.acc ⟨x, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1 % 2 ^ 32] 4) (some .ret) v'⟩]], []⟩ : Rec) = xrec x v' := rfl
        rw [hrx] at hr
        obtain ⟨q, rfl, hq1⟩ := h2 j v' (by have := (h.stand Ru.told hb.stand).2.1; omega) (by omega) hr
        have hB : B ≤ 2 ^ 32 := hx.resolve_left (bytes_ne he)
        obtain rfl : y = q := by rw [Loaded.eq hy]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨r' - 1, h7 _ hq1, ?_⟩
        have := count_succ (p := fun r => decide (∃ v, r = xrec x v)) hr
        rw [ite_eq_left (decide_eq_true ⟨_, rfl⟩)] at this
        have hj' := quiet hj hq
        change xc x (runs t) (j + 1) = xc x (runs t) j + 1 at this
        omega
  | @over i L s g f K m j r y L' h hj hn hr hm hbd hc hl hq ih =>
    intro h1 h2
    have hij : rnd (runs t) i ≤ rnd (runs t) (j + 1) := rnd_mono _ (by omega)
    have hib : b ≤ rnd (runs t) i := by rw [← hb.bars]; exact rnd_mono _ (h.stand Ru.told hb.stand).2.1
    obtain ⟨r', h3, h4⟩ := ih (by omega) (h2.mono (by omega))
    have h5 := (h3.resolve_left (by simp [Act.ends])).resolve_right (by rintro ⟨_, h, -⟩; cases h)
    have h6 : (Act.coll s g f).told (env k d t) M1 Inp1 [y] := ⟨rfl, trivial⟩
    refine ⟨r', h5.2 [y] h6, ?_⟩
    rw [← h4]; congr 1
    refine Eq.trans ?_ (quiet hj hq)
    exact hq0 hr (far (by
      cases hbd with
      | off => rfl
      | lone => rfl))
omit Bg in
/-- The same by what it is told ever. -/
theorem free_vis {R A : Loc → Prop} {x : Fp} {B r0 : Nat} (hx : x = [] ∨ B ≤ 2 ^ 32) {t : Thread k} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts t) (hf : Free (env k d t) M0 Inp R A x B r0 (Ts t))
    {i L T m} (v : Vis k d runs n (S (t.2.val / 32)) t (I t) (L0 (t.2.val / 32)) (Ts t) (m0 (t.2.val / 32)) (2 * σ) i L T m) : rnd (runs t) i = b → Small runs I x B t i → ∃ r', Free (env k d t) M0 Inp R A x B r' T ∧ r' + xc x (runs t) i = r0 + xc x (runs t) (I t) :=
  fine_vis Ru hx hb (fun _ h _ _ h1 h2 => Ru.told _ _ _ _ _ _ _ h h1 h2) hf v

end

/-! ## Where a read's value comes from -/

/-- A byte that nobody but block `c`'s own threads in this phase, or its copies, may be writing now. -/
structure Open (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Gx : Nat → Loc → Prop) (D : Nat → Loc → Prop) (c b σ : Nat) (l : Loc) : Prop where
  byte : IsB l
  away : (∃ i o, l = .heap i o) ∨ (∃ v o, l = .byte v none o) → ∀ i, i ≠ rw_ k c → ¬Gx i l
  others : ∀ (u : Thread k) i w, rw_ k u.1 = rw_ k c → u.1.val ≠ c → cr (runs u) i = σ → ¬WriteAt d runs G n w l u i

/-- Nor a copy, now or later. -/
structure Clear (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Gx : Nat → Loc → Prop) (D : Nat → Loc → Prop) (c b σ : Nat) (l : Loc) : Prop extends Open k d runs G n Gx D c b σ l where
  early : σ = 0 → b ≤ 1 → ¬D c l

def rowOf (k : KLaunch) : Loc → Option Nat | .byte _ (some (c, _)) _ => some (rw_ k c) | _ => none

theorem Reach.rowOf (h : Setup k d) {t : Thread k} {l : Loc} (h1 : Reach k t l) (hB : IsB l) : ((∃ i o, l = .heap i o) ∨ (∃ v o, l = .byte v none o)) ∨ TopK.rowOf k l = some (rw_ k t.1) := by
  cases h1 with
  | sh hr => right; simp [TopK.rowOf, h.rw_ctaOf (h.rw_lt _)]
  | lc => right; rfl
  | gv => exact .inl (.inr ⟨_, _, rfl⟩)
  | hp => exact .inl (.inl ⟨_, _, rfl⟩)
  | cl => exact hB.elim

theorem Reach.row (h : Setup k d) {t u : Thread k} {l : Loc} (h1 : Reach k t l) (h2 : Reach k u l) (hB : IsB l) : ((∃ i o, l = .heap i o) ∨ (∃ v o, l = .byte v none o)) ∨ rw_ k t.1 = rw_ k u.1 := by
  rcases h1.rowOf h hB with h1 | h1
  · exact .inl h1
  · rcases h2.rowOf h hB with h2 | h2
    · exact .inl h2
    · right; rw [h1] at h2; exact Option.some.inj h2

theorem World.WriteAt.reach (W : World k d T0 runs G n) {w : E} {l : Loc} {t : Thread k} {i : Nat} (hB : IsB l) (h : WriteAt d runs G n w l t i) : Reach k t l := by
  obtain ⟨⟨_, _, he⟩ | ⟨j, a, _, _, he, hj⟩, -⟩ := h.of
  · cases h with
    | own he' ho hi hr hl => 
      obtain ⟨_, _, -, -, -, h⟩ := W.acc he'
      cases h with
      | data h => exact h l hl
      | _ => simp at hl; subst hl; exact hB.elim
    | copy _ _ _ _ _ hc => rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [he] at h <;> cases h
  · cases h with
    | own he' => rw [he] at he'; cases he'
    | copy hi hr hd _ _ hc =>
      obtain ⟨_, _, _, _, _, _, _, _, _, -, h0, -, h2, h3⟩ := hd.unit (by simp [tileRec])
      obtain ⟨-, rfl, rfl, -⟩ := tile_inj h0
      rcases hc with ⟨-, h⟩ | ⟨-, h⟩
      · exact bytes_reach W.set h2 l h
      · exact bytes_reach W.set h3 l h

section
variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} (Ru : Rules k d T0 runs G n M0 Inp Gx D) {c b σ : Nat}
include Ru

/-- **The source of a read** in phase `b` of block `c`: a past write, or one of the block's in the phase. -/
theorem source {e w : E} {l : Loc} {t : Thread k} {j k' : Nat} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own t (t, j) k' (.acc ⟨fp, o⟩)) (hk : k' < 2) (hc : t.1.val = c) (h1 : rnd (runs t) j = b) (h2 : cc (runs t) j = 2 * σ)
    (hcl : Open k d runs G n Gx D c b σ l) (hea : σ = 0 → b = 0 → ¬D c l) (hrf : G.rf w l e) : Past runs G c b σ w ∨ ∃ t' i, WriteAt d runs G n w l t' i ∧ t'.1.val = c ∧ rnd (runs t') i = b ∧ cr (runs t') i = σ := by
  have W := Ru.world
  by_cases hi : G.IsInit w
  · exact .inl (.inl hi)
  obtain ⟨hww, hre, hwl, hel⟩ := W.adm.wf.rf_wf w l e hrf
  obtain ⟨u, i, hw⟩ := W.write_at hww hwl hcl.byte hi
  have hcr := W.cr_eq (t := t) (i := j)
  have hte : Reach k t l := by
    obtain ⟨_, _, -, -, -, h⟩ := W.acc he
    have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, he, Ev.fp] using hel
    cases h with
    | data h => exact h l hl
    | _ => simp at hl; subst hl; exact hcl.byte.elim
  -- a copy, or a write that the read would come before
  have copy_or : (∀ x, G.ev w ≠ .own u (u, i) 0 x) ∨ ∃ fp' o', G.ev w = .own u (u, i) 0 (.acc ⟨fp', o'⟩) := by
    cases hw with
    | own he' => exact .inr ⟨_, _, he'⟩
    | copy _ _ _ _ _ hc => left; intro x h; rcases hc with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h] at h' <;> cases h'
  have main (hr : rw_ k u.1 = rw_ k c) : Past runs G c b σ w ∨ ∃ t' i, WriteAt d runs G n w l t' i ∧ t'.1.val = c ∧ rnd (runs t') i = b ∧ cr (runs t') i = σ := by
    have hold (h : Old k runs c b σ u i) : Past runs G c b σ w := .inr ⟨u, i, hw.of.1, h⟩
    rcases Nat.lt_trichotomy (cr (runs u) i) σ with h3 | h3 | h3
    · exact .inl (hold (.inr ⟨hr, h3⟩))
    · by_cases hu : u.1.val = c
      swap
      · exact (hcl.others u i w hr hu h3 hw).elim
      rcases Nat.lt_trichotomy (rnd (runs u) i) b with h4 | h4 | h4
      · exact .inl (hold (.inl ⟨hu, h4⟩))
      · exact .inr ⟨u, i, hw, hu, h4, h3⟩
      · rcases copy_or with h5 | ⟨fp', o', h5⟩
        · obtain ⟨h6, h7, h8⟩ := Ru.once hw h5
          rw [hu] at h8; exact (hea (by omega) (by omega) h8).elim
        · exact (W.adm.not_cause_rf hrf (W.cause_bar he h5 hk (Fin.ext (by rw [hc, hu])) (by omega))).elim
    · rcases copy_or with h5 | ⟨fp', o', h5⟩
      · obtain ⟨h6, h7, h8⟩ := Ru.once hw h5; omega
      · exact (W.adm.not_cause_rf hrf (W.cause_clu he h5 hk (by rw [hc, hr]) (by omega) (by omega))).elim
  rcases Reach.row W.set hte (hw.reach W hcl.byte) hcl.byte with hg | hrow
  · by_cases hr : rw_ k u.1 = rw_ k c
    · exact main hr
    · exact (hcl.away hg _ hr (Ru.glob hw hg)).elim
  · exact main (by rw [← hrow, hc])

omit Ru in
/-- **A past source left what the memory says.** -/
theorem past_source (ha : G.Admitted) {e w : E} {l : Loc} {x : Nat} (hL : Left G (Past runs G c b σ) l x) (hC : Clean G (Past runs G c b σ) (Later runs G c b σ) l) (he : Later runs G c b σ e) (hne : ∀ w, Past runs G c b σ w → w ≠ e) (hrf : G.rf w l e)
    (hw : Past runs G c b σ w) : Byte G w l x := by
  obtain ⟨-, w0, h1, h2, h3, h4, h5⟩ := hL
  obtain ⟨hww, -, hwl, -⟩ := ha.wf.rf_wf w l e hrf
  rcases h5 w hw hww hwl with rfl | hco
  · exact h4
  exfalso
  have hne0 : w0 ≠ w := by rintro rfl; exact ha.wf.co_irrefl _ hco
  rcases (hC w0 h1 h2 h3).2 with hi | hc
  · exact ha.co_cycle hco (ha.wf.co_init w0 w hi hww ⟨l, h3, hwl⟩ hne0)
  · exact ha.co_cycle hco (ha.co_of_cause_rf hrf h2 h3 hne0 (hne _ h1) (hc e he))

omit Ru in
theorem past_ne {e : E} {t : Thread k} {j k' : Nat} {x : Ev Loc} (he : G.ev e = .own t (t, j) k' x) (h1 : t.1.val = c → b ≤ rnd (runs t) j) (h2 : rw_ k t.1 = rw_ k c → σ ≤ cr (runs t) j) : ∀ w, Past runs G c b σ w → w ≠ e := by
  rintro w (⟨_, _, h⟩ | ⟨t', i, h, h3⟩) rfl
  · rw [he] at h; cases h
  · obtain ⟨rfl, rfl⟩ := h.unique (.inl ⟨_, _, he⟩)
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := h1 h3; omega
    · have := h2 h3; omega
end
end Lachesis.TopK
