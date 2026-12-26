import Kernels.TopK.Lanes

/-! # Where a warp's lanes come, whatever they are told

From a start that the lanes of a warp share, the lines where they meet are the same up to the cluster's next barrier as far as they lead there (`Stay`): so no lane fails at that barrier, and none runs ahead of it.
-/

namespace Lachesis.TopK
open Front Exec

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

theorem all_site {ins : Offers} {p : Offer → Bool} (h : ins.all p = true) {q : Fin 32} {o : Offer} (ho : ins q = some o) : p o = true := by
  have := List.all_eq_true.1 h q (List.mem_finRange q)
  rw [ho] at this; exact this

/-- What a node leaves of the lines to come. -/
def Lbl (S : Nat → Option (List Nat)) : Act → List Nat → List Nat → Prop
  | .bar s, L, L' => L = [] ∧ S s = some L'
  | .coll s _ _, L, L' => S s = none ∧ (L = s :: L' ∧ L' ≠ [] ∨ L' = [] ∧ L = [])
  | .arr _, _, _ | .await _, _, _ => False
  | _, L, L' => L' = L

theorem Lbl.coll_eq {S : Nat → Option (List Nat)} {s g s' g' f f' L L1 L2} (h1 : Lbl S (.coll s g f) L L1) (h2 : Lbl S (.coll s' g' f') L L2) : L1 = L2 := by
  obtain ⟨-, h1 | h1⟩ := h1 <;> obtain ⟨-, h2 | h2⟩ := h2 <;> simp_all

/-- The nodes where thread `t` comes from its start, along records that are done. -/
inductive Vis (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (S : Nat → Option (List Nat)) (t : Thread k) (i0 : Nat) (L0 : List Nat) (T0 : Tree) (m0 c0 : Nat) : Nat → List Nat → Tree → Nat → Prop
  | start : Vis k d runs n S t i0 L0 T0 m0 c0 i0 L0 T0 m0
  | tau {i L T m} (h : Vis k d runs n S t i0 L0 T0 m0 c0 i L (.tau T) m) : Vis k d runs n S t i0 L0 T0 m0 c0 i L T m
  | step {i L a K m j r ans L'} (h : Vis k d runs n S t i0 L0 T0 m0 c0 i L (.act a K) m) (hj : i ≤ j) (hn : j < n t) (hr : (runs t)[j]? = some r) (hm : mc (runs t) j = m) (hd : Did (env k d t) m c0 a ans r)
      (hc : Cur k d runs n t (j + 1) (K ans) (m + a.meets) c0) (hl : Lbl S a L L') (hq : ∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r') : Vis k d runs n S t i0 L0 T0 m0 c0 (j + 1) L' (K ans) (m + a.meets)
  | over {i L s g f K m j r x L'} (h : Vis k d runs n S t i0 L0 T0 m0 c0 i L (.act (.coll s g f) K) m) (hj : i ≤ j) (hn : j < n t) (hr : (runs t)[j]? = some r) (hm : mc (runs t) j = m) (hb : Bad (env k d t) m (.coll s g f) r)
      (hc : Cur k d runs n t (j + 1) (K [x]) (m + 1) c0) (hl : Lbl S (.coll s g f) L L') (hq : ∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r') : Vis k d runs n S t i0 L0 T0 m0 c0 (j + 1) L' (K [x]) (m + 1)

/-- A thread stands at `T`, the lines to come `L`. -/
structure Stand (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (M0 : Mem) (Inp X : Loc → Prop) (S : Nat → Option (List Nat)) (t : Thread k) (i : Nat) (L : List Nat) (T : Tree) (m c : Nat) : Prop where
  cur : Cur k d runs n t i T m c
  stay : Stay (env k d t) M0 Inp X S L T

theorem Did.answers {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec} (h : Did e m c a ans r) : ans.length = a.answers := by
  cases h <;> simp_all [Act.answers]

section
variable {M0 : Mem} {Inp X : Loc → Prop} {S : Nat → Option (List Nat)} {t u : Thread k} {i0 i1 : Nat} {L0 : List Nat} {T T1 : Tree} {m0 c0 : Nat}

/-- The label after a step, and that the thread stays. -/
theorem Stay.next {e : Env Reg Loc} {L : List Nat} {a : Act} {K : List Nat → Tree} (h : Stay e M0 Inp X S L (.act a K)) (ha : ∀ s, a ≠ .arr s) : ∃ L', Lbl S a L L' ∧ ∀ ans : List Nat, a.told e M0 Inp ans → Stay e M0 Inp X S L' (K ans) := by
  cases a with
  | bar s => obtain ⟨rfl, L', h1, h2⟩ := h; exact ⟨L', ⟨rfl, h1⟩, fun ans h => by obtain rfl := List.length_eq_zero_iff.1 h.1; exact h2⟩
  | arr s => exact (ha s rfl).elim
  | await s => exact h.elim
  | coll s g f => obtain ⟨h1, L', h2, h3⟩ := h; exact ⟨L', ⟨h1, h2⟩, fun ans h => by obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h.1; exact h3 x⟩
  | _ => exact ⟨L, rfl, h.2⟩

/-- Loads of the input are told what it holds. -/
def Told (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (M0 : Mem) (Inp : Loc → Prop) : Prop :=
  ∀ (t : Thread k) (j : Nat) (r : Rec) (m c : Nat) (a : Act) (ans : List Nat), j < n t → (runs t)[j]? = some r → Did (env k d t) m c a ans r → a.told (env k d t) M0 Inp ans

theorem Vis.stand (hT : Told k d runs n M0 Inp) (hs : Stand k d runs n M0 Inp X S t i0 L0 T m0 c0) {i L T' m} (h : Vis k d runs n S t i0 L0 T m0 c0 i L T' m) : Stand k d runs n M0 Inp X S t i L T' m c0 ∧ i0 ≤ i ∧ m0 ≤ m := by
  have lbl {a L L1 L2} (h1 : Lbl S a L L1) (h2 : Lbl S a L L2) : L1 = L2 := by
    cases a with
    | bar => obtain ⟨-, h1⟩ := h1; obtain ⟨-, h2⟩ := h2; rw [h1] at h2; exact Option.some.inj h2
    | coll => 
      exact h1.coll_eq h2
    | arr | await => exact h1.elim
    | _ => exact h1.trans h2.symm
  have ne {a L L1} (h1 : Lbl S a L L1) : ∀ s, a ≠ .arr s := by rintro s rfl; exact h1
  induction h with
  | start => exact ⟨hs, le_rfl, le_rfl⟩
  | tau _ ih => exact ⟨⟨ih.1.cur.tau, ih.1.stay⟩, ih.2⟩
  | step h hj hn hr hm hd hc hl hq ih =>
    obtain ⟨L1, h1, h2⟩ := ih.1.stay.next (ne hl)
    obtain rfl := lbl h1 hl
    exact ⟨⟨hc, h2 _ (hT _ _ _ _ _ _ _ hn hr hd)⟩, by omega, by omega⟩
  | over h hj hn hr hm hb hc hl hq ih =>
    obtain ⟨L1, h1, h2⟩ := ih.1.stay.next (ne hl)
    obtain rfl := lbl h1 hl
    exact ⟨⟨hc, h2 _ ⟨rfl, trivial⟩⟩, by omega, by omega⟩

/-- The meeting before a node. -/
theorem Vis.back {i L T' m} (h : Vis k d runs n S t i0 L0 T m0 c0 i L T' m) : m = m0 ∧ L = L0 ∨
    ∃ i1 L1 a K m1 j r, Vis k d runs n S t i0 L0 T m0 c0 i1 L1 (.act a K) m1 ∧ m = m1 + 1 ∧ a.meets = 1 ∧ Lbl S a L1 L ∧ j < n t ∧ (runs t)[j]? = some r ∧ ((∃ ans, Did (env k d t) m1 c0 a ans r) ∨ ∃ s g f, a = .coll s g f) := by
  induction h with
  | start => exact .inl ⟨rfl, rfl⟩
  | tau _ ih => exact ih
  | @step i L a K m j r ans L' h hj hn hr hm hd hc hl hq ih =>
    by_cases ha : a.meets = 1
    · exact .inr ⟨_, _, _, _, _, _, _, h, by rw [ha], ha, hl, hn, hr, .inl ⟨_, hd⟩⟩
    · have h0 : a.meets = 0 := by cases a <;> simp [Act.meets] at ha ⊢
      have : L' = L := by cases a <;> first | exact hl | (simp [Act.meets] at h0; done)
      rw [h0, Nat.add_zero, this]; exact ih
  | over h hj hn hr hm hb hc hl hq ih => exact .inr ⟨_, _, _, _, _, _, _, h, rfl, rfl, hl, hn, hr, .inr ⟨_, _, _, rfl⟩⟩

/-- Every meeting on the way to a node. -/
theorem Vis.prev {i L T' m} (h : Vis k d runs n S t i0 L0 T m0 c0 i L T' m) {m'} (h1 : m0 ≤ m') (h2 : m' < m) : ∃ i1 L1 a K L2, Vis k d runs n S t i0 L0 T m0 c0 i1 L1 (.act a K) m' ∧ a.meets = 1 ∧ Lbl S a L1 L2 := by
  induction hm : m generalizing i L T' m with
  | zero => omega
  | succ q ih =>
    subst hm
    rcases h.back with ⟨rfl, -⟩ | ⟨i1, L1, a, K, m1, j, r, h3, h4, h5, h6, -⟩
    · omega
    · obtain rfl : m1 = q := by omega
      rcases Nat.lt_or_ge m' m1 with h | h
      · exact ih h3 h rfl
      · obtain rfl : m' = m1 := by omega
        exact ⟨_, _, _, _, _, h3, h5, h6⟩

theorem not_out_await {c0 s : Nat} (h0 : c0 % 2 = 0) : ¬Out (c0 + 1) (.await s) := by
  rintro (⟨⟨_, h⟩, -⟩ | ⟨-, h⟩)
  · cases h
  · omega
theorem offer_of_meets {a : Act} (h : a.meets = 1) : ∃ o, a.offer = some o := by cases a <;> simp [Act.meets] at h <;> exact ⟨_, rfl⟩
theorem not_out {L : List Nat} {e : Env Reg Loc} {a : Act} {K : List Nat → Tree} (h : Stay e M0 Inp X S L (.act a K)) (hc : c0 % 2 = 0) : ¬Out c0 a := by
  rintro (⟨⟨s, rfl⟩, h1⟩ | ⟨⟨s, rfl⟩, -⟩)
  · omega
  · exact h.elim
end

namespace World
variable (W : World k d T0 runs G n) {M0 : Mem} {Inp X : Loc → Prop} {S : Nat → Option (List Nat)} {t u : Thread k} {i0 i1 : Nat} {L0 : List Nat} {T T1 : Tree} {m0 c0 : Nat}
include W

/-- A done meeting has heard every lane: this one too, and where it stands. -/
theorem sees (hc : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) {j : Nat} {r : Rec} (hn : j < n t) (hr : (runs t)[j]? = some r) {m c : Nat} {a : Act} {ans : List Nat} (hd : Did (env k d t) m c a ans r) (ha : a.meets = 1) :
    ∃ i' o' ins, ownAt runs u i' 0 0 = some (.meet (.meet u.1 (u.2.val / 32) full m) o' ins) ∧ ownAt runs t j 0 0 = some (.meet (.meet u.1 (u.2.val / 32) full m) (a.offer.getD o') ins) ∧ ∀ o, a.offer = some o → o'.site = o.site := by
  obtain ⟨o, ho⟩ := offer_of_meets ha
  obtain ⟨ins, hm⟩ := hd.is_meet ho
  obtain ⟨-, -, -, -, hall, v, hv⟩ := hd.meeting hm
  have h1 : ownAt runs t j 0 0 = some (.meet ((env k d t).meet full m) o ins) := by simpa [ownAt, hr] using hm
  have h2 : ownAt runs t j 1 0 = some (.acc ⟨[(env k d t).meet full m], .read .weak (.wait (.reached 32)) v⟩) := by rw [W.set.peers] at hv; simpa [ownAt, hr] using hv
  rw [Warp.env_meet, ← hc, ← hw] at h1 h2
  obtain ⟨b, hb⟩ := W.event hn h2
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (Warp.instance_full (.unpaired W.set.dec.paired) W.later W.met W.up W.joined W.adm h1 (by rw [W.set.peers]; exact hb) (env k d u).lane (W.set.lanes t ▸ full_names _) (full_names _))
  obtain ⟨u', i', k', j', ins', hu, hlane⟩ := (W.met t j 0 0 _ _ _ h1 _ o').1 ho'
  obtain ⟨rfl, rfl, h3⟩ := W.meet_first hu
  simp only [Loc.meet.injEq] at h3
  have : u' = u := by
    rw [mate_eq W.set (t := t) (u := u') (Fin.ext (by rw [← h3.1, hc])) (by rw [← h3.2.1, hw]), mate_eq W.set hc hw]
    unfold mate; rw [show (env k d u').lane = (env k d u).lane from hlane]
  subst this
  obtain rfl := Warp.met_eq W.met (Warp.meetIn_of_ownAt h1) (Warp.meetIn_of_ownAt hu)
  refine ⟨i', o', ins, hu, by rw [ho]; exact h1, fun o1 h => ?_⟩
  rw [ho] at h; cases h
  simpa using all_site hall ho'

/-- The lanes of `t`'s warp stand at a common start; or they have come to no meeting from it on. -/
def Start (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (M0 : Mem) (Inp X : Loc → Prop) (S : Nat → Option (List Nat)) (t : Thread k) (I : Thread k → Nat) (L0 : List Nat) (Tr : Thread k → Tree) (m0 c0 : Nat) : Prop :=
  ∀ u : Thread k, u.1 = t.1 → u.2.val / 32 = t.2.val / 32 → Stand k d runs n M0 Inp X S u (I u) L0 (Tr u) m0 c0 ∨ (n u = (runs u).length → ∀ j r, (runs u)[j]? = some r → isMeet r = true → mc (runs u) j < m0)

variable {I : Thread k → Nat} {Tr : Thread k → Tree}

variable (hT : Told k d runs n M0 Inp)
include hT

/-- **The lines to come are the same for every lane.** -/
theorem agree (Ht : Stand k d runs n M0 Inp X S t (I t) L0 (Tr t) m0 c0) (Hu : Stand k d runs n M0 Inp X S u (I u) L0 (Tr u) m0 c0) (h0 : c0 % 2 = 0) (hc : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) : ∀ {m i L T i' L' T'}, Vis k d runs n S t (I t) L0 (Tr t) m0 c0 i L T m →
    Vis k d runs n S u (I u) L0 (Tr u) m0 c0 i' L' T' m → L = L' := by
  intro m
  induction m with
  | zero =>
    intro i L T i' L' T' h h'
    rcases h.back with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, h1, _⟩
    · rcases h'.back with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, h1, _⟩
      · rfl
      · omega
    · omega
  | succ q ih =>
    intro i L T i' L' T' h h'
    rcases h.back with ⟨e, rfl⟩ | ⟨i1, L1, a, K, m1, j, r, v1, h1, h2, h3, h4, h5, h6⟩
    · rcases h'.back with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, v1, h1, _⟩
      · rfl
      · have := (v1.stand hT Hu).2.2; omega
    rcases h'.back with ⟨e, rfl⟩ | ⟨i1', L1', a', K', m1', j', r', v1', h1', h2', h3', h4', h5', h6'⟩
    · have := (v1.stand hT Ht).2.2; omega
    obtain rfl : m1 = q := by omega
    obtain rfl : m1' = m1 := by omega
    have hL := ih v1 v1'
    subst hL
    have st := (v1.stand hT Ht).1
    have st' := (v1'.stand hT Hu).1
    -- a barrier passed by one is where the other stands
    have side {t u : Thread k} (hc : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) {s j r ans i' a' K' L2} (hn : j < n t) (hr : (runs t)[j]? = some r) (hd : Did (env k d t) m1' c0 (.bar s) ans r)
        (st' : Stand k d runs n M0 Inp X S u i' L1 (.act a' K') m1' c0) (ha' : a'.meets = 1) (hs : S s = some L2) : a' = .bar s := by
      obtain ⟨i2, o', ins, h7, -, h8⟩ := W.sees hc hw hn hr hd rfl
      obtain ⟨o2, ho2⟩ := offer_of_meets ha'
      obtain ⟨rfl, -⟩ := W.offered st'.cur ho2 (not_out st'.stay h0) h7 rfl
      have h9 := h8 _ rfl
      have := st'.stay
      cases a' <;> simp [Act.offer] at ho2 <;> subst ho2 <;> simp only at h9 <;> subst h9
      · have := this.1; rw [hs] at this; cases this
      · rfl
      · have := this.2.1; rw [hs] at this; cases this
      · exact this.elim
    have pick {t u : Thread k} (hc : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) {s j r i' K' a' L2 L3} (hn : j < n t) (hr : (runs t)[j]? = some r) (h6 : (∃ ans, Did (env k d t) m1' c0 (.bar s) ans r) ∨ ∃ s' g f, Act.bar s = .coll s' g f)
        (st' : Stand k d runs n M0 Inp X S u i' L1 (.act a' K') m1' c0) (ha' : a'.meets = 1) (h3 : Lbl S (.bar s) L1 L2) (h3' : Lbl S a' L1 L3) : L2 = L3 := by
      rcases h6 with ⟨ans, hd⟩ | ⟨_, _, _, h⟩
      · obtain rfl := side hc hw hn hr hd st' ha' h3.2
        exact Option.some.inj (h3.2.symm.trans h3'.2)
      · cases h
    cases a with
    | bar s => exact pick hc hw h4 h5 h6 st' h2' h3 h3'
    | coll s g f =>
      cases a' with
      | bar s' => exact (pick hc.symm hw.symm h4' h5' h6' st h2 h3' h3).symm
      | coll s' g' f' => exact Lbl.coll_eq h3 h3'
      | arr | await => exact h3'.elim
      | _ => simp [Act.meets] at h2'
    | arr | await => exact h3.elim
    | _ => simp [Act.meets] at h2

/-- **Where one lane has come, the others that meet there have come.** -/
theorem reach (ends : ∀ t, n t = (runs t).length) (Ht : Stand k d runs n M0 Inp X S t (I t) L0 (Tr t) m0 c0) (Hu : Stand k d runs n M0 Inp X S u (I u) L0 (Tr u) m0 c0) (h0 : c0 % 2 = 0) (hc : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) {m i L a K} (v : Vis k d runs n S t (I t) L0 (Tr t) m0 c0 i L (.act a K) m) (ha : a.meets = 1)
    {iu : Nat} {ru : Rec} (hr : (runs u)[iu]? = some ru) (hm : mc (runs u) iu = m) (hmt : isMeet ru = true) : ∃ i' a' K', Vis k d runs n S u (I u) L0 (Tr u) m0 c0 i' L (.act a' K') m ∧ a'.meets = 1 ∧ i' ≤ iu := by
  have key : ∀ (q : Nat) (T : Tree) {i' L' m'}, iu - i' < q → i' ≤ iu → Vis k d runs n S u (I u) L0 (Tr u) m0 c0 i' L' T m' → ∃ i' L' a' K', Vis k d runs n S u (I u) L0 (Tr u) m0 c0 i' L' (.act a' K') m ∧ a'.meets = 1 ∧ i' ≤ iu := by
    intro q
    induction q with
    | zero => intro _ _ _ _ h; omega
    | succ q ih =>
      intro T
      induction T with
      | done => intro i' L' m' _ hi v'; have := ((v'.stand hT Hu).1.cur.spent (.inl rfl) iu ru hi hr).shape.1; rw [hmt] at this; cases this
      | more => intro i' L' m' _ hi v'; have := ((v'.stand hT Hu).1.cur.spent (.inr rfl) iu ru hi hr).shape.1; rw [hmt] at this; cases this
      | tau T ihT => intro i' L' m' hq hi v'; exact ihT hq hi v'.tau
      | act a' K' _ =>
        intro i' L' m' hq hi v'
        obtain ⟨st, -, hm0⟩ := v'.stand hT Hu
        have lt {j : Nat} (hj : iu < j) : m < mc (runs u) j := hm ▸ count_lt (p := isMeet) hr hmt hj
        have hle : m' ≤ m := by
          rw [← st.cur.mc, ← hm]; exact count_mono (p := isMeet) hi
        rcases st.cur.step W.set with ⟨h, -⟩ | ⟨j, r, h1, h2, h3, h4, h5, hwent⟩
        · have := (h iu ru hi hr).shape.1; rw [hmt] at this; cases this
        rcases Nat.lt_trichotomy iu j with h | h | h
        · have := (h3 iu hi h ru hr).shape.1; rw [hmt] at this; cases this
        · subst h
          obtain rfl := Option.some.inj (hr.symm.trans h2)
          obtain rfl : m' = m := h4.symm.trans hm
          refine ⟨i', L', a', K', v', ?_, hi⟩
          cases hwent with
          | did hd => exact (hd.shape (words W.set u)).1.1 hmt
          | bad hb => obtain ⟨o, _, h, -⟩ := hb.is_meet; cases a' <;> simp [Act.offer] at h <;> rfl
          | out ho => exact (not_out st.stay h0 ho).elim
        · have hjn : j < n u := by rw [ends]; exact (List.getElem?_eq_some_iff.1 h2).1
          -- the label where `t` has passed
          have passed (hmj : isMeet r = true) : ∀ s, a' ≠ .arr s := by
            rintro s rfl
            have hlt : m' < m := by rw [← h4, ← hm]; exact count_lt (p := isMeet) h2 hmj h
            obtain ⟨_, L1, a1, _, L2, v1, h6, h7⟩ := v.prev hm0 hlt
            obtain rfl := W.agree hT Ht Hu h0 hc hw v1 v'
            obtain ⟨rfl, -⟩ := st.stay
            cases a1 with
            | bar => simp [Lbl] at h7
            | coll => obtain ⟨-, ⟨h7, h8⟩ | ⟨-, h7⟩⟩ := h7
                      · simp only [List.cons.injEq] at h7; exact h8 h7.2.symm
                      · cases h7
            | arr | await => exact h7
            | _ => simp [Act.meets] at h6
          cases hwent with
          | @did ans hd hcu =>
            have ne : ∀ s, a' ≠ .arr s := by
              rintro s rfl
              exact passed ((hd.shape (words W.set u)).1.2 rfl) s rfl
            obtain ⟨L2, h6, -⟩ := st.stay.next ne
            have hcl : a'.clus = 0 := by cases a' <;> first | rfl | exact (ne _ rfl).elim | exact st.stay.elim
            rw [hcl, Nat.add_zero] at hcu
            exact ih _ (by omega) (by omega) (v'.step h1 hjn h2 h4 hd hcu h6 h3)
          | bad hb hbar hcoll =>
            have ne := passed hb.shape.1
            obtain ⟨L2, h6, -⟩ := st.stay.next ne
            cases a' with
            | coll s g f =>
              obtain ⟨x, hcu⟩ := hcoll _ _ _ rfl
              exact ih _ (by omega) (by omega) (v'.over h1 hjn h2 h4 hb hcu h6 h3)
            | bar s => exact (hbar s rfl iu ru h hr).elim
            | arr s => exact (ne s rfl).elim
            | await s => exact st.stay.elim
            | _ => obtain ⟨_, _, h8, _⟩ := hb.is_meet; cases h8
          | out ho => exact (not_out st.stay h0 ho).elim
  have h1 := Hu
  have hi : I u ≤ iu := by
    by_contra hn
    have h2 := count_lt (p := isMeet) hr hmt (Nat.not_le.1 hn)
    change mc _ _ < mc _ _ at h2
    have := (v.stand hT Ht).2.2
    have := h1.cur.mc; omega
  obtain ⟨i', L', a', K', v', h3, h4⟩ := key _ _ (Nat.lt_succ_self _) hi .start
  obtain rfl := W.agree hT Ht Hu h0 hc hw v v'
  exact ⟨i', a', K', v', h3, h4⟩

omit hT in
/-- A meeting that failed for its place has no wait in its record, so it is done. -/
theorem bad_done {j : Nat} {r : Rec} (hr : (runs t)[j]? = some r) (hj : j ≤ n t) {m a} (hb : Bad (env k d t) m a r) (ha : ∀ s g f, a ≠ .coll s g f) : j < n t ∧ ∀ t, n t = (runs t).length := by
  have hlt : j < n t := by
    refine lt_of_le_of_ne hj fun h => ?_
    subst h
    obtain ⟨-, st, hst, a', ha', hbl⟩ := W.half hr
    cases hb with
    | lone => exact ha _ _ _ rfl
    | _ => simp [StepOut.fail] at hst; rcases hst with rfl | rfl <;> simp at ha'
  refine ⟨hlt, ?_⟩
  by_contra hn
  have hst : Stall runs n := by push Not at hn; exact hn
  exact absurd (W.mode hst hlt hr) (by rw [hb.fails]; decide)

/-- **No lane fails at the cluster's barrier.** -/
theorem arr_good (H : Start k d runs n M0 Inp X S t I L0 Tr m0 c0) (Ht : Stand k d runs n M0 Inp X S t (I t) L0 (Tr t) m0 c0) (h0 : c0 % 2 = 0) {m i L s K} (v : Vis k d runs n S t (I t) L0 (Tr t) m0 c0 i L (.act (.arr s) K) m) {j : Nat} {r : Rec} (hr : (runs t)[j]? = some r) (hj : j ≤ n t) : ¬Bad (env k d t) m (.arr s) r := by
  intro hb
  obtain ⟨hlt, ends⟩ := W.bad_done hr hj hb nofun
  obtain ⟨o, ins, ho, hm⟩ := hb.is_meet
  obtain ⟨-, -, -, -, hbad⟩ := hb.meeting hm
  cases ho
  have hbad : ins.all (·.site == s) = false := by
    rcases hbad with h | ⟨-, s', h⟩ | ⟨⟨_, _, _, h, -⟩, -⟩
    · exact h
    · cases h
    · cases h
  have hown : ownAt runs t j 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full m) ⟨s, 0⟩ ins) := by rw [← Warp.env_meet]; simpa [ownAt, hr] using hm
  obtain ⟨q, -, hq⟩ := List.all_eq_false.1 hbad
  obtain ⟨o', ho', hne⟩ : ∃ o', ins q = some o' ∧ o'.site ≠ s := by
    cases h : ins q with
    | none => simp [h] at hq
    | some o' => exact ⟨o', rfl, by simpa [h] using hq⟩
  obtain ⟨u, iu, k', j', ins', hu, hlane⟩ := (W.met t j 0 0 _ _ _ hown q o').1 ho'
  obtain ⟨rfl, rfl, h3⟩ := W.meet_first hu
  simp only [Loc.meet.injEq] at h3
  have hc : u.1 = t.1 := Fin.ext h3.1.symm
  obtain ⟨ru, hru, hu'⟩ := Option.bind_eq_some_iff.1 hu
  have hle := (v.stand hT Ht).2.2
  have Hu := (H u hc h3.2.1.symm).resolve_right fun h => by have := h (ends u) iu ru hru (meeting_isMeet hu'); omega
  obtain ⟨i', a', K', v', ha', hi'⟩ := W.reach hT ends Ht Hu h0 hc h3.2.1.symm v rfl hru h3.2.2.2.symm (meeting_isMeet hu')
  have st' := (v'.stand hT Hu).1
  obtain ⟨o2, ho2⟩ := offer_of_meets ha'
  obtain ⟨rfl, -⟩ := W.offered st'.cur ho2 (not_out st'.stay h0) hu (by rw [h3.1, h3.2.1])
  obtain ⟨rfl, -⟩ := (v.stand hT Ht).1.stay
  have hst := st'.stay
  cases a' with
  | bar => exact absurd hst.1 (by simp)
  | coll => obtain ⟨-, L', ⟨h7, h8⟩ | ⟨-, h7⟩, -⟩ := hst
            · simp only [List.cons.injEq] at h7; exact h8 h7.2.symm
            · cases h7
  | arr s' => cases ho2; have := hst.1; simp only [List.cons.injEq] at this; exact hne this.1.symm
  | await => exact hst
  | _ => simp [Act.meets] at ha'

/-- Past its arrival, a thread stands at the wait. -/
theorem after_arr (H : Start k d runs n M0 Inp X S t I L0 Tr m0 c0) (Ht : Stand k d runs n M0 Inp X S t (I t) L0 (Tr t) m0 c0) (h0 : c0 % 2 = 0) {m i L s K} (v : Vis k d runs n S t (I t) L0 (Tr t) m0 c0 i L (.act (.arr s) K) m) {j : Nat} (hj : j < n t) (h1 : i ≤ j) (hm : m < mc (runs t) (j + 1)) :
    ∃ j' K' ans r, i ≤ j' ∧ j' ≤ j ∧ (∀ i', i ≤ i' → i' < j' → ∀ r', (runs t)[i']? = some r' → Quiet r') ∧ (runs t)[j']? = some r ∧ mc (runs t) j' = m ∧ Did (env k d t) m c0 (.arr s) ans r ∧ Cur k d runs n t (j' + 1) (.act (.await (s + 1)) K') (m + 1) (c0 + 1) := by
  obtain ⟨st, -, -⟩ := v.stand hT Ht
  obtain ⟨-, -, K', hK⟩ := st.stay
  rcases st.cur.step W.set with ⟨h, -⟩ | ⟨j', r, h1, h2, h3, h4, h5, hwent⟩
  · exfalso
    have : ∀ q, i ≤ q → mc (runs t) q = m := fun q hq => by
      induction hq with
      | refl => exact st.cur.mc
      | @step q hq ih =>
        cases hr : (runs t)[q]? with
        | none => have e : (runs t).take (q + 1) = (runs t).take q := by rw [List.take_add_one, hr]; simp
                  rw [mc, e]; exact ih
        | some r => rw [mc_succ hr, (h q r hq hr).shape.1]; simpa using ih
    have := this (j + 1) (by omega); omega
  · have hjj : j' ≤ j := by
      by_contra hn
      have := count_mono (p := isMeet) (rs := runs t) (show j + 1 ≤ j' by omega)
      change mc _ _ ≤ mc _ _ at this; omega
    cases hwent with
    | did hd hcu =>
      have ha := hd.answers
      obtain rfl := List.length_eq_zero_iff.1 ha
      exact ⟨j', K', _, r, h1, hjj, h3, h2, h4, hd, hK ▸ hcu⟩
    | bad hb => exact (W.arr_good hT H Ht h0 v h2 (by omega) hb).elim
    | out ho => exact (not_out st.stay h0 ho).elim

/-- **Nor at its wait.** -/
theorem await_good (H : Start k d runs n M0 Inp X S t I L0 Tr m0 c0) (Ht : Stand k d runs n M0 Inp X S t (I t) L0 (Tr t) m0 c0) (h0 : c0 % 2 = 0) {m i L s K} (v : Vis k d runs n S t (I t) L0 (Tr t) m0 c0 i L (.act (.arr s) K) m) {j0 : Nat} {r0 : Rec} {ans} (hr0 : (runs t)[j0]? = some r0) (hj0 : j0 < n t)
    (hd : Did (env k d t) m c0 (.arr s) ans r0) {j : Nat} {r : Rec} (hr : (runs t)[j]? = some r) (hj : j ≤ n t) : ¬Bad (env k d t) (m + 1) (.await (s + 1)) r := by
  intro hb
  obtain ⟨hlt, ends⟩ := W.bad_done hr hj hb nofun
  obtain ⟨o, ins, ho, hm⟩ := hb.is_meet
  obtain ⟨-, -, -, -, hbad⟩ := hb.meeting hm
  cases ho
  have hbad : ins.all (·.site == s + 1) = false := by
    rcases hbad with h | ⟨-, s', h⟩ | ⟨⟨_, _, _, h, -⟩, -⟩
    · exact h
    · cases h
    · cases h
  have hown : ownAt runs t j 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full (m + 1)) ⟨s + 1, 0⟩ ins) := by rw [← Warp.env_meet]; simpa [ownAt, hr] using hm
  obtain ⟨q, -, hq⟩ := List.all_eq_false.1 hbad
  obtain ⟨o', ho', hne⟩ : ∃ o', ins q = some o' ∧ o'.site ≠ s + 1 := by
    cases h : ins q with
    | none => simp [h] at hq
    | some o' => exact ⟨o', rfl, by simpa [h] using hq⟩
  obtain ⟨u, iu, k', j', ins', hu, hlane⟩ := (W.met t j 0 0 _ _ _ hown q o').1 ho'
  obtain ⟨rfl, rfl, h3⟩ := W.meet_first hu
  simp only [Loc.meet.injEq] at h3
  have hc : u.1 = t.1 := Fin.ext h3.1.symm
  have hw := h3.2.1.symm
  -- where the lane arrived
  obtain ⟨i1, o1, ins1, hu1, -, hs1⟩ := W.sees hc hw hj0 hr0 hd rfl
  obtain ⟨-, -, h4⟩ := W.meet_first hu1
  simp only [Loc.meet.injEq, true_and] at h4
  obtain ⟨ru1, hru1, hu1'⟩ := Option.bind_eq_some_iff.1 hu1
  have hle := (v.stand hT Ht).2.2
  have Hu := (H u hc hw).resolve_right fun h => by have := h (ends u) i1 ru1 hru1 (meeting_isMeet hu1'); omega
  obtain ⟨i', a', K', v', ha', hi'⟩ := W.reach hT ends Ht Hu h0 hc hw v rfl hru1 h4.symm (meeting_isMeet hu1')
  have st' := (v'.stand hT Hu).1
  obtain ⟨o2, ho2⟩ := offer_of_meets ha'
  obtain ⟨rfl, -⟩ := W.offered st'.cur ho2 (not_out st'.stay h0) hu1 rfl
  obtain ⟨rfl, -⟩ := (v.stand hT Ht).1.stay
  have hs1 := hs1 _ rfl
  have hst := st'.stay
  obtain ⟨ru, hru, hu'⟩ := Option.bind_eq_some_iff.1 hu
  have hiu : i1 < iu := by
    by_contra hn
    have := count_mono (p := isMeet) (rs := runs u) (Nat.not_lt.1 hn)
    change mc _ _ ≤ mc _ _ at this; omega
  have hiun : iu < n u := by rw [ends]; exact (List.getElem?_eq_some_iff.1 hru).1
  cases a' with
  | bar => exact absurd hst.1 (by simp)
  | coll => obtain ⟨-, L', ⟨h7, h8⟩ | ⟨-, h7⟩, -⟩ := hst
            · simp only [List.cons.injEq] at h7; exact h8 h7.2.symm
            · cases h7
  | arr s' =>
    cases ho2
    obtain rfl : s' = s := hs1
    obtain ⟨_, _, _, _, -, -, -, -, -, -, hcu⟩ := W.after_arr hT (fun v h1 h2 => H v (h1.trans hc) (h2.trans hw)) Hu h0 v' (j := i1) (by omega) hi' (by rw [mc_succ hru1, meeting_isMeet hu1', ← h4]; simp)
    obtain ⟨rfl, -⟩ := W.offered hcu rfl (not_out_await h0) hu (by rw [h3.1, h3.2.1])
    exact hne rfl
  | await => exact hst
  | _ => simp [Act.meets] at ha'

/-- What a record before the cluster's next barrier is: quiet, failed, or that of a node where the thread stood; or the wait at the barrier. -/
inductive Seen (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (S : Nat → Option (List Nat)) (t : Thread k) (i0 : Nat) (L0 : List Nat) (T0 : Tree) (m0 c0 j : Nat) (r : Rec) : Prop
  | quiet (h : Quiet r)
  | fail (h : r = failRec)
  | bad {a m} (h : Bad (env k d t) m a r)
  | node {i L a K ans} (v : Vis k d runs n S t i0 L0 T0 m0 c0 i L (.act a K) (mc (runs t) j)) (hj : i ≤ j) (hd : Did (env k d t) (mc (runs t) j) c0 a ans r) (hc : cc (runs t) j = c0) (hq : ∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r')
  | await {s ans} (hd : Did (env k d t) (mc (runs t) j) (c0 + 1) (.await s) ans r)

/-- **Every record up to the cluster's next barrier is seen.** -/
theorem cover (H : Start k d runs n M0 Inp X S t I L0 Tr m0 c0) (Ht : Stand k d runs n M0 Inp X S t (I t) L0 (Tr t) m0 c0) (h0 : c0 % 2 = 0) {j : Nat} {r : Rec} (hr : (runs t)[j]? = some r) (hj : j ≤ n t) (hc : cc (runs t) j ≤ c0 + 1) (hi : I t ≤ j) : Seen k d runs n S t (I t) L0 (Tr t) m0 c0 j r := by
  have key : ∀ (q : Nat) (T : Tree) {i L m}, j - i < q → i ≤ j → Vis k d runs n S t (I t) L0 (Tr t) m0 c0 i L T m → Seen k d runs n S t (I t) L0 (Tr t) m0 c0 j r := by
    intro q
    induction q with
    | zero => intro _ _ _ _ h; omega
    | succ q ih =>
      intro T
      induction T with
      | done => intro i L m _ hi v; exact .quiet ((v.stand hT Ht).1.cur.spent (.inl rfl) j r hi hr)
      | more => intro i L m _ hi v; exact .quiet ((v.stand hT Ht).1.cur.spent (.inr rfl) j r hi hr)
      | tau T ihT => intro i L m hq hi v; exact ihT hq hi v.tau
      | act a K _ =>
        intro i L m hq hi v
        obtain ⟨st, -, -⟩ := v.stand hT Ht
        rcases st.cur.step W.set with ⟨h, -⟩ | ⟨j', r', h1, h2, h3, h4, h5, hwent⟩
        · exact .quiet (h j r hi hr)
        rcases Nat.lt_trichotomy j j' with h | h | h
        · exact .quiet (h3 j hi h r hr)
        · subst h
          obtain rfl := Option.some.inj (hr.symm.trans h2)
          subst h4
          cases hwent with
          | did hd => exact .node v hi hd h5 h3
          | bad hb => exact .bad hb
          | out _ h => exact .fail h
        · cases hwent with
          | @did ans hd hcu =>
            by_cases ha : ∃ s, a = .arr s
            · obtain ⟨s, rfl⟩ := ha
              have ha := hd.answers
              obtain rfl := List.length_eq_zero_iff.1 ha
              obtain ⟨-, -, K', hK⟩ := st.stay
              rw [hK] at hcu
              rcases hcu.step W.set with ⟨h, -⟩ | ⟨j2, r2, h6, h7, h8, h9, h10, hw2⟩
              · exact .quiet (h j r (by omega) hr)
              rcases Nat.lt_trichotomy j j2 with h' | h' | h'
              · exact .quiet (h8 j (by omega) h' r hr)
              · subst h'
                obtain rfl := Option.some.inj (hr.symm.trans h7)
                cases hw2 with
                | did hd2 => rw [← h9] at hd2; exact .await hd2
                | bad hb => exact .bad hb
                | out _ h => exact .fail h
              · cases hw2 with
                | did hd2 hc2 =>
                  have := count_mono (p := fun r => isArr r || isAwait r) (rs := runs t) (show j2 + 1 ≤ j by omega)
                  change cc _ _ ≤ cc _ _ at this
                  rw [hc2.cc] at this; simp [Act.clus] at this; omega
                | bad hb => exact (W.await_good hT H Ht h0 v h2 (by omega) hd h7 (by omega) hb).elim
                | out ho => rcases ho with ⟨⟨_, h⟩, -⟩ | ⟨-, h⟩
                            · cases h
                            · have : (c0 + 1) % 2 = 0 := h; omega
            · have ne : ∀ s, a ≠ .arr s := fun s h => ha ⟨s, h⟩
              obtain ⟨L2, h6, -⟩ := st.stay.next ne
              have hcl : a.clus = 0 := by cases a <;> first | rfl | exact (ne _ rfl).elim | exact st.stay.elim
              rw [hcl, Nat.add_zero] at hcu
              exact ih _ (by omega) (by omega) (v.step h1 (by omega) h2 h4 hd hcu h6 h3)
          | bad hb hbar hcoll =>
            cases a with
            | coll s g f =>
              obtain ⟨L2, h6, -⟩ := st.stay.next nofun
              obtain ⟨x, hcu⟩ := hcoll _ _ _ rfl
              exact ih _ (by omega) (by omega) (v.over h1 (by omega) h2 h4 hb hcu h6 h3)
            | bar s => exact (hbar s rfl j r h hr).elim
            | arr s => exact (W.arr_good hT H Ht h0 v h2 (by omega) hb).elim
            | await s => exact st.stay.elim
            | _ => obtain ⟨_, _, h8, _⟩ := hb.is_meet; cases h8
          | out ho => exact (not_out st.stay h0 ho).elim
  exact key _ _ (Nat.lt_succ_self _) hi .start
end World
end Lachesis.TopK
