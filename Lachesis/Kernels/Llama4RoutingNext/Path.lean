import Kernels.Llama4RoutingNext.Tree

/-! # What a path says of a record: its entry, its round, what came before it -/

namespace Lachesis.Llama4RoutingNext
open Front

def Item.meets : Item → Nat | .act a _ => a.meets | .free _ _ => 0
def Item.bars : Item → Nat | .act a _ => a.bars | .free _ _ => 0

/-- The counts of a trace: each entry holds the barriers and the meetings before it, from `p` and `m` on. -/
def Counts : Nat → Nat → List Entry → Prop
  | _, _, [] => True
  | p, m, x :: F => x.ph = p ∧ x.mt = m ∧ Counts (p + x.item.bars) (m + x.item.meets) F

/-- The counts after a trace. -/
def after (F : List Entry) (f : Item → Nat) : Nat := (F.map fun x => f x.item).sum

def Up (F : List Entry) : Prop := F.Pairwise (·.label < ·.label)

theorem Tree.run_counts {A : Nat → List Nat} : ∀ (T : Tree) (p m : Nat), Counts p m (T.run A p m)
  | .done, _, _ => trivial
  | .act _ a k, p, m => ⟨rfl, rfl, (k _).run_counts _ _⟩
  | .free _ _ _ k, p, m => ⟨rfl, rfl, k.run_counts p m⟩

theorem Tree.Asc.up {A : Nat → List Nat} : ∀ {T : Tree} {n p m : Nat}, T.Asc n → Up (T.run A p m)
  | .done, _, _, _, _ => .nil
  | .act σ a k, n, p, m, h => .cons (fun y hy => (h.2 _).label y hy) (h.2 _).up
  | .free σ R D k, n, p, m, h => .cons (fun y hy => Tree.Asc.label (T := k) h.2 y hy) (Tree.Asc.up (T := k) h.2)

theorem Up.eq {F : List Entry} (h : Up F) {x y : Entry} (hx : x ∈ F) (hy : y ∈ F) (he : x.label = y.label) : x = y := by
  induction F with
  | nil => simp at hx
  | cons z F ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · have := h1 _ hy'; omega
    · have := h1 _ hx'; omega
    · exact ih h2 hx' hy'

/-- Entries are counted in the order of their labels. -/
theorem Counts.le : ∀ {F : List Entry} {p m : Nat}, Counts p m F → ∀ x ∈ F, p ≤ x.ph ∧ m ≤ x.mt
  | [], _, _, _, x, hx => by simp at hx
  | z :: F, p, m, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h.1.ge, h.2.1.ge⟩
    · have := Counts.le h.2.2 x hx; omega

theorem Counts.lt {F : List Entry} {p m : Nat} (h : Counts p m F) (hu : Up F) {x y : Entry} (hx : x ∈ F) (hy : y ∈ F)
    (hl : x.label < y.label) : x.ph + x.item.bars ≤ y.ph ∧ x.mt + x.item.meets ≤ y.mt := by
  induction F generalizing p m with
  | nil => simp at hx
  | cons z F ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hu
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · omega
    · have := Counts.le h.2.2 y hy'; rw [h.1, h.2.1]; exact this
    · have := h1 _ hx'; omega
    · exact ih h.2.2 h2 hx' hy'

/-- Below an entry's round there is each earlier barrier. -/
theorem Counts.bar {F : List Entry} {p m : Nat} (h : Counts p m F) (hu : Up F) {q : Nat} (hp : p ≤ q)
    (hq : q < p + after F Item.bars) : ∃ y ∈ F, y.item.bars = 1 ∧ y.ph = q := by
  induction F generalizing p m with
  | nil => simp [after] at hq; omega
  | cons z F ih =>
    have hz : z.item.bars ≤ 1 := by cases z.item with | act a => cases a <;> simp [Item.bars, Act.bars] | free => simp [Item.bars]
    by_cases hc : z.item.bars = 1 ∧ q = p
    · exact ⟨z, .head _, hc.1, by rw [h.1, hc.2]⟩
    · obtain ⟨y, hy, h'⟩ := ih h.2.2 (List.pairwise_cons.1 hu).2 (by omega) (by simp [after] at hq ⊢; omega)
      exact ⟨y, .tail _ hy, h'⟩

theorem Counts.meet {F : List Entry} {p m : Nat} (h : Counts p m F) (hu : Up F) {q : Nat} (hp : m ≤ q)
    (hq : q < m + after F Item.meets) : ∃ y ∈ F, y.item.meets = 1 ∧ y.mt = q := by
  induction F generalizing p m with
  | nil => simp [after] at hq; omega
  | cons z F ih =>
    have hz : z.item.meets ≤ 1 := by cases z.item with | act a => cases a <;> simp [Item.meets, Act.meets] | free => simp [Item.meets]
    by_cases hc : z.item.meets = 1 ∧ q = m
    · exact ⟨z, .head _, hc.1, by rw [h.2.1, hc.2]⟩
    · obtain ⟨y, hy, h'⟩ := ih h.2.2 (List.pairwise_cons.1 hu).2 (by omega) (by simp [after] at hq ⊢; omega)
      exact ⟨y, .tail _ hy, h'⟩

theorem Counts.top {F : List Entry} {p m : Nat} (h : Counts p m F) {x : Entry} (hx : x ∈ F) :
    x.ph + x.item.bars ≤ p + after F Item.bars ∧ x.mt + x.item.meets ≤ m + after F Item.meets := by
  induction F generalizing p m with
  | nil => simp at hx
  | cons z F ih =>
    simp only [after, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h.1, h.2.1]; omega
    · have := ih h.2.2 hx; simp only [after] at this; omega

/-! ## Records -/

def Tag.label? : Tag → Option Nat | .quiet => none | .free σ | .did σ | .failed σ => some σ

variable {k : KLaunch} {e : Env Reg Loc}

theorem Quiet.noBar {r : Rec} (h : Quiet k r) : r.isBar = false := by
  obtain ⟨-, h | ⟨xs, h, -⟩⟩ := h <;> simp [StepOut.isBar, h]
theorem Stores.noBar {R r} (h : Stores R r) : r.isBar = false := by
  obtain ⟨-, xs, h, -⟩ := h; simp [StepOut.isBar, h]
theorem Failed.noBar {m a r} (h : Failed e m a r) : r.isBar = false := by
  cases h <;> simp [StepOut.isBar, meetRec, StepOut.fail]
theorem Did.isBar {c : Nat} {b : BarId} (hc : e.bar 0 = .bar c b) {m a ans r} (h : Did e m a ans r) : r.isBar = (a.bars == 1) := by
  cases h <;> simp [StepOut.isBar, meetRec, barRec, Act.bars, hc]

/-- What a tag says of its record. -/
def Says (k : KLaunch) (e : Env Reg Loc) (F : List Entry) (ph : Nat) (r : Rec) (last : Prop) : Tag → Prop
  | .quiet => Quiet k r
  | .free σ => ∃ x ∈ F, ∃ R D, x.label = σ ∧ x.item = .free R D ∧ x.ph = ph ∧ Stores R r
  | .did σ => ∃ x ∈ F, ∃ a ans, x.label = σ ∧ x.item = .act a ans ∧ x.ph = ph ∧ Did e x.mt a ans r
  | .failed σ => ∃ x ∈ F, ∃ a ans, x.label = σ ∧ x.item = .act a ans ∧ x.ph = ph ∧ Failed e x.mt a r ∧ last

theorem Says.cons {F ph r z} {last : Prop} : ∀ {tg}, Says k e F ph r last tg → Says k e (z :: F) ph r last tg
  | .quiet, h => h
  | .free _, ⟨x, h, h'⟩ => ⟨x, .tail _ h, h'⟩
  | .did _, ⟨x, h, h'⟩ => ⟨x, .tail _ h, h'⟩
  | .failed _, ⟨x, h, h'⟩ => ⟨x, .tail _ h, h'⟩

theorem Up.swap {F σ p m R D D'} (h : Up (⟨σ, p, m, .free R D⟩ :: F)) : Up (⟨σ, p, m, .free R D'⟩ :: F) := List.pairwise_cons.2 (List.pairwise_cons.1 h)
/-- An action is not the region before it. -/
theorem act_swap {F : List Entry} {σ p m : Nat} {R D D' : Words} {x : Entry} {a as} (h : x ∈ (⟨σ, p, m, .free R D⟩ :: F : List Entry)) (ha : x.item = .act a as) : x ∈ (⟨σ, p, m, .free R D'⟩ :: F : List Entry) := by
  rcases List.mem_cons.1 h with rfl | h
  · cases ha
  · exact .tail _ h

/-- What it says does not ask what the region holds already. -/
theorem Says.swap {F ph r σ p m R D D'} {last : Prop} : ∀ {tg}, Says k e (⟨σ, p, m, .free R D⟩ :: F) ph r last tg → Says k e (⟨σ, p, m, .free R D'⟩ :: F) ph r last tg
  | .quiet, h => h
  | .free _, ⟨x, h, R', D1, h1, h2, h3⟩ => by
    rcases List.mem_cons.1 h with rfl | h
    · cases h2; exact ⟨_, .head _, _, _, h1, rfl, h3⟩
    · exact ⟨x, .tail _ h, _, _, h1, h2, h3⟩
  | .did _, ⟨x, h, a, b, h1, h2, h3⟩ => by
    rcases List.mem_cons.1 h with rfl | h
    · cases h2
    · exact ⟨x, .tail _ h, _, _, h1, h2, h3⟩
  | .failed _, ⟨x, h, a, b, h1, h2, h3⟩ => by
    rcases List.mem_cons.1 h with rfl | h
    · cases h2
    · exact ⟨x, .tail _ h, _, _, h1, h2, h3⟩

theorem rnd_cons (r : Rec) (rs : List Rec) (i : Nat) : rnd (r :: rs) (i + 1) = (if r.isBar then 1 else 0) + rnd rs i := by
  simp only [rnd, List.take_succ_cons, List.filter_cons]; split <;> simp; omega

theorem Path.length {F rs ts F'} (h : Path k e F rs ts F') : ts.length = rs.length := by
  induction h <;> simp_all

theorem Path.at {c : Nat} {b : BarId} (hc : e.bar 0 = .bar c b) {F rs ts F'} (h : Path k e F rs ts F') : ∀ {p m : Nat}, Counts p m F → ∀ {i tg}, ts[i]? = some tg →
    ∃ r, rs[i]? = some r ∧ Says k e F (p + rnd rs i) r (i + 1 = rs.length) tg := by
  induction h with
  | nil => intro p m _ i tg h; simp at h
  | quiet hq _ ih =>
    intro p m hF i tg h
    rcases i with _ | i
    · cases h; exact ⟨_, rfl, hq⟩
    · obtain ⟨r, hr, hs⟩ := ih hF (i := i) h
      exact ⟨r, hr, by simpa [rnd_cons, hq.noBar] using hs⟩
  | free hq _ _ ih =>
    intro p m hF i tg h
    rcases i with _ | i
    · cases h; exact ⟨_, rfl, _, .head _, _, _, rfl, rfl, by simp [rnd, hF.1.symm], hq⟩
    · obtain ⟨r, hr, hs⟩ := ih (p := p) (m := m) hF (i := i) h
      exact ⟨r, hr, by simpa [rnd_cons, hq.noBar] using hs.swap⟩
  | leave _ _ ih =>
    intro p m hF i tg h
    obtain ⟨r, hr, hs⟩ := ih hF.2.2 h
    exact ⟨r, hr, by simpa [Item.bars] using hs.cons⟩
  | @did σ ph mt a ans F r rs ts F' hd _ ih =>
    intro p m hF i tg h
    rcases i with _ | i
    · cases h; exact ⟨_, rfl, _, .head _, _, _, rfl, rfl, by simp [rnd, hF.1.symm], hd⟩
    · obtain ⟨r', hr, hs⟩ := ih hF.2.2 (i := i) h
      refine ⟨r', hr, ?_⟩
      have : p + rnd (r :: rs) (i + 1) = p + (Item.act a ans).bars + rnd rs i := by
        rw [rnd_cons, hd.isBar hc]
        cases a <;> simp [Item.bars, Act.bars] <;> omega
      rw [this]; simpa using hs.cons
  | failed hd =>
    intro p m hF i tg h
    rcases i with _ | i
    · cases h; exact ⟨_, rfl, _, .head _, _, _, rfl, rfl, by simp [rnd, hF.1.symm], hd, rfl⟩
    · simp at h

/-- A path's entries are its trace's, so the labels of its tags are. -/
theorem Path.mem {F rs ts F'} (h : Path k e F rs ts F') {tg σ} (ht : tg ∈ ts) (hl : tg.label? = some σ) : ∃ x ∈ F, x.label = σ := by
  induction h with
  | nil => simp at ht
  | quiet _ _ ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [Tag.label?] at hl
    · exact ih ht
  | free _ _ _ ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, .head _, by simpa [Tag.label?] using hl⟩
    · obtain ⟨x, hx, h⟩ := ih ht
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, .head _, h⟩
      · exact ⟨x, .tail _ hx, h⟩
  | leave _ _ ih => obtain ⟨x, hx, h⟩ := ih ht; exact ⟨x, .tail _ hx, h⟩
  | did _ _ ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, .head _, by simpa [Tag.label?] using hl⟩
    · obtain ⟨x, hx, h⟩ := ih ht; exact ⟨x, .tail _ hx, h⟩
  | failed => obtain rfl := List.mem_singleton.1 ht; exact ⟨_, .head _, by simpa [Tag.label?] using hl⟩

/-- **Order**: an action comes before what comes after it. -/
theorem Path.order {F rs ts F'} (h : Path k e F rs ts F') (hu : Up F) {i j σ τ : Nat} {tg : Tag} (hi : ts[i]? = some (.did σ)) (hj : ts[j]? = some tg)
    (hl : tg.label? = some τ) (hij : i < j) : σ < τ := by
  induction h generalizing i j with
  | nil => simp at hi
  | quiet _ _ ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases i with _ | i
    · simp at hi
    · exact ih hu hi hj (by omega)
  | free _ _ _ ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases i with _ | i
    · simp at hi
    · exact ih hu.swap hi hj (by omega)
  | leave _ _ ih => exact ih (List.pairwise_cons.1 hu).2 hi hj hij
  | did _ p ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases i with _ | i
    · cases hi
      obtain ⟨x, hx, rfl⟩ := p.mem (List.mem_of_getElem? (i := j) hj) hl
      exact (List.pairwise_cons.1 hu).1 _ hx
    · exact ih (List.pairwise_cons.1 hu).2 hi hj (by omega)
  | failed =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp at hj

/-- **Nothing is skipped**: before an entry's record come the actions before it in the trace. -/
theorem Path.past {F rs ts F'} (h : Path k e F rs ts F') (hu : Up F) {j τ : Nat} {tg : Tag} (hj : ts[j]? = some tg)
    (hl : tg.label? = some τ) {x : Entry} (hx : x ∈ F) {a ans} (ha : x.item = .act a ans) (hlt : x.label < τ) :
    ∃ i < j, ts[i]? = some (.did x.label) := by
  induction h generalizing j with
  | nil => simp at hj
  | quiet _ _ ih =>
    rcases j with _ | j
    · cases hj; simp [Tag.label?] at hl
    · obtain ⟨i, hi, h⟩ := ih hu hj hx; exact ⟨i + 1, by omega, h⟩
  | free _ _ _ ih =>
    rcases j with _ | j
    · cases hj
      cases hl
      rcases List.mem_cons.1 hx with rfl | hx
      · simp at hlt
      · have := (List.pairwise_cons.1 hu).1 _ hx; simp only at this; omega
    · obtain ⟨i, hi, h⟩ := ih hu.swap hj (act_swap hx ha); exact ⟨i + 1, by omega, h⟩
  | leave _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · simp at ha
    · exact ih (List.pairwise_cons.1 hu).2 hj hx
  | did _ p ih =>
    rcases j with _ | j
    · cases hj
      cases hl
      rcases List.mem_cons.1 hx with rfl | hx
      · simp at hlt
      · have := (List.pairwise_cons.1 hu).1 _ hx; simp only at this; omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨i, hi, h⟩ := ih (List.pairwise_cons.1 hu).2 hj hx; exact ⟨i + 1, by omega, h⟩
  | failed =>
    rcases j with _ | j
    · cases hj
      cases hl
      rcases List.mem_cons.1 hx with rfl | hx
      · simp at hlt
      · have := (List.pairwise_cons.1 hu).1 _ hx; simp only at this; omega
    · simp at hj

/-- A path through the whole trace has a record for each action. -/
theorem Path.all {F rs ts F'} (h : Path k e F rs ts F') (hF : F' = []) (hf : ∀ σ, .failed σ ∉ ts) {x : Entry} (hx : x ∈ F) {a ans} (ha : x.item = .act a ans) :
    ∃ i : Nat, ts[i]? = some (.did x.label) := by
  induction h with
  | nil => subst hF; simp at hx
  | quiet _ _ ih => obtain ⟨i, h⟩ := ih hF (fun σ h => hf σ (.tail _ h)) hx; exact ⟨i + 1, h⟩
  | free _ _ _ ih => obtain ⟨i, h⟩ := ih hF (fun σ h => hf σ (.tail _ h)) (act_swap hx ha); exact ⟨i + 1, h⟩
  | leave _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · simp at ha
    · exact ih hF hf hx
  | did _ _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨0, rfl⟩
    · obtain ⟨i, h⟩ := ih hF (fun σ h => hf σ (.tail _ h)) hx; exact ⟨i + 1, h⟩
  | failed => exact (hf _ (.head _)).elim

/-- **A region is written whole** before a thread goes on: each of its words had been, or a record of the region's stores it. -/
theorem Path.wrote {F rs ts F'} (h : Path k e F rs ts F') (hu : Up F) {x : Entry} (hx : x ∈ F) {R D} (hR : x.item = .free R D)
    (hl : (F' = [] ∧ ∀ σ, .failed σ ∉ ts) ∨ ∃ (j τ : Nat) (tg : Tag), ts[j]? = some tg ∧ tg.label? = some τ ∧ x.label < τ) {f : Fp} {n : Nat} (hf : R f n) :
    D f n ∨ ∃ (j : Nat) (r : Rec), ts[j]? = some (.free x.label) ∧ rs[j]? = some r ∧ Stored r f n := by
  induction h generalizing x D with
  | nil =>
    rcases hl with ⟨rfl, -⟩ | ⟨j, τ, tg, hj, -⟩
    · cases hx
    · simp at hj
  | quiet hq p ih =>
    have := ih hu hx hR (hl.imp (fun h => ⟨h.1, fun σ hm => h.2 σ (.tail _ hm)⟩) fun ⟨j, τ, tg, hj, h1, h2⟩ => by
      rcases j with _ | j
      · cases hj; cases h1
      · exact ⟨j, τ, tg, hj, h1, h2⟩)
    exact this.imp_right fun ⟨j, r, h⟩ => ⟨j + 1, r, h⟩
  | @free σ ph mt R' D1 D2 F r rs ts F' hs hD p ih =>
    have go {y : Entry} (hy : y ∈ (⟨σ, ph, mt, .free R' D2⟩ :: F : List Entry)) (hyl : y.label = x.label) {D} (hyR : y.item = .free R D) : D f n ∨ ∃ (j : Nat) (r' : Rec), (Tag.free σ :: ts)[j]? = some (.free x.label) ∧ (r :: rs)[j]? = some r' ∧ Stored r' f n := by
      have := ih hu.swap hy hyR (hl.imp (fun h => ⟨h.1, fun σ hm => h.2 σ (.tail _ hm)⟩) fun ⟨j, τ, tg, hj, h1, h2⟩ => by
        rcases j with _ | j
        · cases hj; cases h1
          rcases List.mem_cons.1 hx with rfl | hx
          · exact (Nat.lt_irrefl _ h2).elim
          · exact absurd ((List.pairwise_cons.1 hu).1 _ hx) (Nat.lt_asymm h2)
        · exact ⟨j, τ, tg, hj, h1, by rw [hyl]; exact h2⟩)
      rw [hyl] at this
      exact this.imp_right fun ⟨j, r, h⟩ => ⟨j + 1, r, h⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hR
      rcases go (.head _) rfl rfl with h | h
      · rcases hD _ _ h with h | h
        · exact .inl h
        · exact .inr ⟨0, r, rfl, rfl, h⟩
      · exact .inr h
    · exact go (.tail _ hx) rfl hR
  | leave hlv p ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hR; exact .inl (hlv _ _ hf)
    · exact ih (List.pairwise_cons.1 hu).2 hx hR hl
  | @did σ ph mt a ans F r rs ts F' hd p ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hR
    · have := ih (List.pairwise_cons.1 hu).2 hx hR (hl.imp (fun h => ⟨h.1, fun σ hm => h.2 σ (.tail _ hm)⟩) fun ⟨j, τ, tg, hj, h1, h2⟩ => by
        rcases j with _ | j
        · cases hj; cases h1
          exact absurd ((List.pairwise_cons.1 hu).1 _ hx) (Nat.lt_asymm h2)
        · exact ⟨j, τ, tg, hj, h1, h2⟩)
      exact this.imp_right fun ⟨j, r, h⟩ => ⟨j + 1, r, h⟩
  | @failed σ ph mt a ans F r hd =>
    rcases hl with ⟨-, h⟩ | ⟨j, τ, tg, hj, h1, h2⟩
    · exact (h _ (.head _)).elim
    · rcases j with _ | j
      · cases hj; cases h1
        rcases List.mem_cons.1 hx with rfl | hx
        · cases hR
        · exact absurd ((List.pairwise_cons.1 hu).1 _ hx) (Nat.lt_asymm h2)
      · simp at hj
#print axioms Path.wrote
end Lachesis.Llama4RoutingNext
