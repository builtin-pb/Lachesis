import Kernels.MegaMhc.Dues
import Kernels.MegaMhc.Begin

/-! # The clock holds at every turn

What `rounds_all` checks of two rounds of a role's loop is so of each turn (`turns_good`), since a round adds a constant to where a thread stands at each word, and as much time. -/

namespace Lachesis.MegaMhc
open Front Flow

set_option maxRecDepth 100000

/-! ## Marks and tables -/
theorem Cnt.step_act {x : Nat} {s : Cnt} {m m' : Mark} (h : m.act = m'.act) : s.step x m = s.step x m' := by
  obtain ⟨o, a, k⟩ := m; obtain ⟨o', a', k'⟩ := m'
  cases h; rfl
theorem Cnt.run_act {x : Nat} : ∀ {l l' : List Mark} {s : Cnt}, l.map Mark.act = l'.map Mark.act → s.run x l = s.run x l'
  | [], [], _, _ => rfl
  | m :: l, m' :: l', s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    change (s.step x m).run x l = (s.step x m').run x l'
    rw [Cnt.step_act h.1]; exact run_act h.2
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
theorem Cnt.run_snoc {x : Nat} {s : Cnt} {l : List Mark} {m : Mark} : s.run x (l ++ [m]) = (s.run x l).step x m := by simp [run]
theorem Cnt.run_le (x : Nat) : ∀ (l : List Mark) (s : Cnt), s.a ≤ (s.run x l).a ∧ s.h ≤ (s.run x l).h
  | [], _ => ⟨le_rfl, le_rfl⟩
  | m :: l, s => by
    have h1 := Cnt.step_le x s m
    have h2 := run_le x l (s.step x m)
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2⟩

/-- What is so of the marks `l` of a turn of split `q`, where the thread stands at `σ` as it begins. -/
def Good (w q : Nat) (el : Bool) (l : List Mark) (σ : Nat → Cnt) : Prop := ∀ l1 m l2, l = l1 ++ m :: l2 →
  (m.k.hops = true → m.a ∈ words → waits m.a w = true ∧ ( ∀ z ∈ minds w el, Sound w m.a z q el ((σ m.a).run m.a (l1 ++ [m])) ((σ z).run z (l1 ++ [m])))) ∧
    (m.k.ends = true → m.a ∈ minds w el → ((σ m.a).run m.a l1).c = (parts m.a).length)
/-- And as the split ends. -/
def Over (w q : Nat) (el : Bool) (σ : Nat → Cnt) : Prop := ∀ z ∈ minds w el, holds z w el = true → q + 1 ≤ part z (σ z).a

def tab (w : Nat) (el : Bool) (σ : Nat → Cnt) : Table := (minds w el).map fun x => (x, σ x)
theorem tab_step {w : Nat} {el : Bool} {σ : Nat → Cnt} {m : Mark} : (tab w el σ).step m = tab w el fun x => (σ x).step x m := by simp [tab, Table.step, List.map_map, Function.comp_def]
theorem tab_run {w : Nat} {el : Bool} : ∀ {l : List Mark} {σ : Nat → Cnt}, (tab w el σ).run l = tab w el fun x => (σ x).run x l
  | [], _ => rfl
  | m :: l, σ => by change ((tab w el σ).step m).run l = _; rw [tab_step, tab_run]; rfl
theorem tab_fine {w q : Nat} {el : Bool} : ∀ {l : List Mark} {σ : Nat → Cnt}, (tab w el σ).fine w q el l = true → Good w q el l σ
  | [], _, _ => fun l1 m l2 h => by cases l1 <;> cases h
  | m0 :: l, σ, h => by
    simp only [Table.fine, tab_step, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro l1 m l2 e
    cases l1 with
    | nil =>
      cases e
      refine ⟨fun hk => ?_, fun hk hm => ?_⟩
      · intro hx
        obtain ⟨h1, h4⟩ := h1.resolve_left (by simp [hk])
        have hm : m0.a ∈ minds w el := List.mem_filter.2 ⟨hx, by simp [h1]⟩
        refine ⟨h1, fun z hz => ?_⟩
        have h5 := (List.all_eq_true.1 h4 _ (List.mem_map.2 ⟨m0.a, hm, rfl⟩))
        simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at h5
        exact soundB_iff.1 (List.all_eq_true.1 h5 _ (List.mem_map.2 ⟨z, hz, rfl⟩))
      · have h5 := List.all_eq_true.1 (h2.resolve_left (by simp [hk])) _ (List.mem_map.2 ⟨m0.a, hm, rfl⟩)
        simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at h5
        exact Nat.eq_of_beq_eq_true h5
    | cons a l1 =>
      cases e
      exact tab_fine h3 l1 m l2 rfl
theorem tab_over {w q : Nat} {el : Bool} {σ : Nat → Cnt} (h : (tab w el σ).over w q el = true) : Over w q el σ := fun z hz hh => by
  have := List.all_eq_true.1 h _ (List.mem_map.2 ⟨z, hz, rfl⟩)
  simpa [hh, Nat.ble_eq] using this

/-! ## Two rounds -/
theorem cond_some {α : Type} {b : Bool} {o : Option α} {a : α} : (bif b then o else none) = some a ↔ b = true ∧ o = some a := by cases b <;> simp
theorem per_pos (x : Nat) : 0 < per x := by unfold per; simp only [Bool.cond_eq_ite]; (repeat' split) <;> decide
theorem laps_says {w : Nat} {el : Bool} : ∀ {n i : Nat} {T : Table}, laps w el false n i (tab w el fun x => stand w el false x i) = some T →
    T = tab w el (fun x => stand w el false x (i + n)) ∧ ∀ k < n, (∀ last, Good w ((i + k) / pace w) el (turnTag w el false (last && Nat.beq w 3) ((i + k) % 24)).marks fun x => stand w el false x (i + k)) ∧
      ((i + k + 1) % pace w = 0 → Over w ((i + k) / pace w) el fun x => (stand w el false x (i + k)).run x (turnTag w el false (Nat.beq w 3) ((i + k) % 24)).marks)
  | 0, i, T, h => by cases h; exact ⟨rfl, nofun⟩
  | n + 1, i, T, h => by
    unfold laps at h
    obtain ⟨hb, h⟩ := cond_some.1 h
    simp only [tab_run, Bool.and_eq_true] at hb
    rw [tab_run] at h
    obtain ⟨h1, h2⟩ := laps_says (i := i + 1) h
    refine ⟨by rw [h1, Nat.add_assoc, Nat.add_comm 1 n], fun k hk => ?_⟩
    cases k with
    | zero =>
      obtain ⟨⟨b1, b2⟩, b3⟩ := hb
      rw [Bool.or_eq_true] at b2 b3
      constructor
      · intro last
        cases hw : Nat.beq w 3
        · rw [Bool.and_false]; exact tab_fine b1
        · cases last
          · exact tab_fine b1
          · exact tab_fine (b2.resolve_left (by simp [hw]))
      · intro hp
        have b3 := b3.resolve_left (by simp [show (i + 1) % pace w = 0 from hp])
        cases hw : Nat.beq w 3 <;> rw [hw] at b3 <;> exact tab_over b3
    | succ k =>
      have := h2 k (by omega)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this
theorem rates_says {w : Nat} {el : Bool} {σ σ' : Nat → Cnt} : ∀ {l : List Nat}, rates w el (l.map fun x => (x, σ x)) (l.map fun x => (x, σ' x)) = true → ∀ x ∈ l, rate w el x (σ x) (σ' x) = true
  | y :: l, h, x, hx => by
    simp only [List.map_cons, rates, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx <;> [exact h.1; exact rates_says h.2 x hx]
theorem rounds_says {w : Nat} {el : Bool} (h : rounds w el = true) :
    (∀ k < 48, (∀ last, Good w (k / pace w) el (turnTag w el false (last && Nat.beq w 3) (k % 24)).marks fun x => stand w el false x k) ∧
      ((k + 1) % pace w = 0 → Over w (k / pace w) el fun x => (stand w el false x k).run x (turnTag w el false (Nat.beq w 3) (k % 24)).marks)) ∧
    ∀ x ∈ minds w el, rate w el x (stand w el false x 24) (stand w el false x 48) = true := by
  unfold rounds at h
  split at h
  · cases h
  rename_i T h1
  obtain ⟨rfl, g1⟩ := laps_says (i := 0) h1
  split at h
  · cases h
  rename_i T' h2
  obtain ⟨rfl, g2⟩ := laps_says (i := 24) (n := 24) h2
  refine ⟨fun k hk => ?_, rates_says h⟩
  by_cases h3 : k < 24
  · have := g1 k h3; rwa [Nat.zero_add] at this
  · have := g2 (k - 24) (by omega); rwa [show 24 + (k - 24) = k by omega] at this

/-! ## Each round -/
theorem stand_more {w : Nat} {el h : Bool} {x : Nat} (hl : (stand w el h x 24).like (stand w el h x 48) = true) (r : Nat) {c : Nat} (hc : c ≤ 24) :
    stand w el h x (24 * (r + 1) + c) = (stand w el h x (24 + c)).more (r * ((stand w el h x 48).a - (stand w el h x 24).a)) (r * ((stand w el h x 48).h - (stand w el h x 24).h)) := by
  obtain ⟨A, H, hH, e⟩ := Cnt.like_more hl
  have hA : (stand w el h x 48).a - (stand w el h x 24).a = A := by rw [e]; simp [Cnt.more]
  have hB : (stand w el h x 48).h - (stand w el h x 24).h = H := by rw [e]; simp [Cnt.more]
  rw [hA, hB]
  have h0 : ∀ r, stand w el h x (24 * (r + 1)) = (stand w el h x 24).more (r * A) (r * H) := by
    intro r
    induction r with
    | zero => simp [Cnt.more]
    | succ r ih =>
      have e2 : ∀ r, r * H % 2 = 0 := fun r => by rw [Nat.mul_mod, hH, Nat.mul_zero, Nat.zero_mod]
      rw [show 24 * (r + 1 + 1) = 24 * (r + 1) + 24 by omega, stand_on _ _ le_rfl, ih, on_more (e2 r), ← stand_on 1 24 le_rfl, show 24 * 1 + 24 = 48 from rfl, e, Cnt.more_more, Nat.succ_mul, Nat.succ_mul, Nat.add_comm A, Nat.add_comm H]
  have e2 : r * H % 2 = 0 := by rw [Nat.mul_mod, hH, Nat.mul_zero, Nat.zero_mod]
  rw [stand_on _ _ hc, h0, on_more e2, ← stand_on 1 c hc]

theorem due_more {x n H k : Nat} (h0 : 0 < n) (h : per x * H = 16 * k) : due x (n + H) = due x n + 16 * k := by
  unfold due
  rw [show Nat.beq (n + H) 0 = false from by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega, show Nat.beq n 0 = false from by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; omega, Bool.cond_false, Bool.cond_false, show n + H - 1 = n - 1 + H by omega, Nat.mul_add, h]; omega
theorem part_more {x n H k : Nat} (h : per x * H = 16 * k) : part x (n + H) = part x n + k := by
  unfold per part at *; simp only [Bool.cond_eq_ite, Nat.blt_eq] at *
  by_cases h1 : x < 227424
  · simp only [h1, ite_true] at *; omega
  by_cases h2 : x < 227456
  · simp only [h1, h2, ite_true, ite_false] at *; omega
  by_cases h3 : x < 227520
  · simp only [h1, h2, h3, ite_true, ite_false] at *; omega
  by_cases h4 : x < 227584
  · simp only [h1, h2, h3, h4, ite_true, ite_false] at *; omega
  · simp only [h1, h2, h3, h4, ite_false] at *; omega

theorem part_mono (x : Nat) {n n' : Nat} (h : n ≤ n') : part x n ≤ part x n' := by
  unfold part; simp only [Bool.cond_eq_ite]; (repeat' split) <;> omega

/-- A turn is as good some rounds later. -/
theorem Good.more {w q k : Nat} {el : Bool} {l : List Mark} {σ σ' : Nat → Cnt} (g : Good w q el l σ) (A H : Nat → Nat) (e : ∀ x ∈ minds w el, σ' x = (σ x).more (A x) (H x) ∧ H x % 2 = 0 ∧
      (waits x w = true → 0 < (σ x).h ∧ per x * H x = 16 * k ∧ per (back x w).1 = per x) ∧ (holds x w el = true → per x * A x = 16 * k)) : Good w (q + k) el l σ' := by
  intro l1 m l2 hl
  obtain ⟨g1, g2⟩ := g l1 m l2 hl
  refine ⟨fun hk hx => ⟨(g1 hk hx).1, fun z hz => ?_⟩, fun hk hm => ?_⟩
  · have S := (g1 hk hx).2 z hz
    obtain ⟨hw, -⟩ := g1 hk hx
    have hm : m.a ∈ minds w el := List.mem_filter.2 ⟨hx, by simp [hw]⟩
    obtain ⟨e1, e2, e3, -⟩ := e _ hm
    obtain ⟨e4, e5, e6⟩ := e3 hw
    obtain ⟨f1, f2, -, f3⟩ := e _ hz
    rw [e1, f1, Cnt.run_more e2, Cnt.run_more f2]
    have h0 : 0 < ((σ m.a).run m.a (l1 ++ [m])).h := e4.trans_le (Cnt.run_le ..).2
    refine ⟨fun hh => ?_, fun hb hh => ?_, fun _ => ?_⟩
    · have := S.clock hh; have := f3 hh
      change due m.a (_ + _) ≤ per z * (_ + _) + _
      rw [due_more h0 e5, Nat.mul_add]; omega
    · have := S.back hb hh; have h1 := f3 hh
      change _ + A z + _ ≤ _ + H m.a
      have : A z = H m.a := by
        rw [hb, e6, ← hb] at h1
        exact Nat.eq_of_mul_eq_mul_left (per_pos m.a) (h1.trans e5.symm)
      omega
    · have := S.part h0
      change part m.a (_ + H m.a - 1) ≤ _
      rw [show ∀ n, 0 < n → n + H m.a - 1 = n - 1 + H m.a from fun n h => by omega]
      · rw [part_more e5]; omega
      · exact h0
  · obtain ⟨e1, e2, -, -⟩ := e _ hm
    rw [e1, Cnt.run_more e2]; exact g2 hk hm

theorem pace_two (w : Nat) : pace w = 1 ∨ pace w = 6 := by unfold pace; split <;> simp
/-- **Every turn of the loop is good**, and so is every end of a split. -/
theorem turns_like {w : Nat} {el : Bool} (h : rounds w el = true) (i : Nat) : (∀ last, Good w (i / pace w) el (turnTag w el false (last && Nat.beq w 3) (i % 24)).marks fun x => stand w el false x i) ∧
    ((i + 1) % pace w = 0 → Over w (i / pace w) el fun x => (stand w el false x i).run x (turnTag w el false (Nat.beq w 3) (i % 24)).marks) := by
  obtain ⟨h1, h2⟩ := rounds_says h
  by_cases hi : i < 48
  · exact h1 i hi
  obtain ⟨r, c, hc, hi⟩ : ∃ r c, c < 24 ∧ i = 24 * (r + 1) + c := ⟨i / 24 - 1, i % 24, Nat.mod_lt _ (by decide), by omega⟩
  have em : i % 24 = (24 + c) % 24 := by omega
  have ed : i / pace w = (24 + c) / pace w + r * (24 / pace w) ∧ (i + 1) % pace w = (24 + c + 1) % pace w := by rcases pace_two w with e | e <;> rw [e] <;> omega
  obtain ⟨g1, g2⟩ := h1 (24 + c) (by omega)
  have key : ∀ x ∈ minds w el, stand w el false x i = (stand w el false x (24 + c)).more (r * ((stand w el false x 48).a - (stand w el false x 24).a)) (r * ((stand w el false x 48).h - (stand w el false x 24).h)) ∧ r * ((stand w el false x 48).h - (stand w el false x 24).h) % 2 = 0 ∧
      (waits x w = true → 0 < (stand w el false x (24 + c)).h ∧ per x * (r * ((stand w el false x 48).h - (stand w el false x 24).h)) = 16 * (r * (24 / pace w)) ∧ per (back x w).1 = per x) ∧
      (holds x w el = true → per x * (r * ((stand w el false x 48).a - (stand w el false x 24).a)) = 16 * (r * (24 / pace w))) := by
    intro x hx
    have hr := h2 x hx
    simp only [rate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hr
    obtain ⟨⟨r1, r2⟩, r3⟩ := hr
    refine ⟨by rw [hi]; exact stand_more r1 r hc.le, ?_, fun hw => ?_, fun hh => ?_⟩
    · obtain ⟨A, H, hH, e⟩ := Cnt.like_more r1
      rw [e]; simp only [Cnt.more, Nat.add_sub_cancel_left]; rw [Nat.mul_mod, hH, Nat.mul_zero, Nat.zero_mod]
    · obtain ⟨⟨a1, a2⟩, a3⟩ := r2.resolve_left (by simp [hw])
      refine ⟨a1.trans_le ?_, by rw [Nat.mul_left_comm, a2, Nat.mul_left_comm], a3⟩
      have : ∀ c, (stand w el false x 24).h ≤ (stand w el false x (24 + c)).h := fun c => by
        induction c with
        | zero => exact le_rfl
        | succ c ih => exact ih.trans (Cnt.run_le ..).2
      exact this c
    · rw [Nat.mul_left_comm, r3.resolve_left (by simp [hh]), Nat.mul_left_comm]
  constructor
  · intro last
    rw [em, ed.1]
    exact (g1 last).more _ _ key
  · intro hp z hz hh
    rw [ed.2] at hp
    obtain ⟨k1, k2, -, k3⟩ := key z hz
    rw [em, ed.1]
    change _ ≤ part z ((stand w el false z i).run z _).a
    rw [k1, Cnt.run_more k2]
    change _ ≤ part z (_ + _)
    rw [part_more (k3 hh)]
    have := g2 hp z hz hh
    dsimp only at this; omega

/-! ## Each warp -/
theorem like_same {w : Nat} (hw : w < 16) (el : Bool) : pace w = pace (like w) ∧ like w < 16 ∧ turning w el = turning (like w) el ∧ ∀ x ∈ words, waits x w = waits x (like w) ∧ holds x w el = holds x (like w) el ∧ back x w = back x (like w) ∧ begins w el x = begins (like w) el x := by
  have := List.all_eq_true.1 like_all w (List.mem_range.2 hw)
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at this
  have h2 := List.all_eq_true.1 this.2 el (by cases el <;> decide)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨this.1.1, this.1.2, h2.1, fun x hx => ?_⟩
  have h3 := List.all_eq_true.1 h2.2 x hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  exact ⟨h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
theorem acts_same {w : Nat} (hw : w < 16) (el h last : Bool) (i : Nat) : (turnTag w el h last (i % 24)).marks.map Mark.act = (turnTag (like w) el false (last && Nat.beq w 3) (i % 24)).marks.map Mark.act := by
  have hb : ∀ b : Bool, b ∈ [true, false] := by decide
  exact eq_of_beq (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 acts_all w (List.mem_range.2 hw)) el (hb _)) h (hb _)) last (hb _)) _ (List.mem_range.2 (Nat.mod_lt i (by decide))))
theorem stand_same {w : Nat} (hw : w < 16) {el h : Bool} {x : Nat} (hx : x ∈ words) : ∀ i, stand w el h x i = stand (like w) el false x i
  | 0 => ((like_same hw el).2.2.2 x hx).2.2.2
  | i + 1 => by unfold stand; rw [stand_same hw hx i]; exact Cnt.run_act (by simpa using acts_same hw el h false i)
theorem minds_same {w : Nat} (hw : w < 16) (el : Bool) : minds w el = minds (like w) el := List.filter_congr fun x hx => by rw [((like_same hw el).2.2.2 x hx).1, ((like_same hw el).2.2.2 x hx).2.1]
theorem like_three (w : Nat) : Nat.beq (like w) 3 = Nat.beq w 3 := by
  unfold like
  cases h : Nat.blt w 4
  · have : Nat.beq w 3 = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; rw [Bool.eq_false_iff, Ne, Nat.blt_eq] at h; omega
    rw [this]; cases Nat.blt w 8 <;> cases Nat.blt w 12 <;> cases Nat.beq w 12 <;> rfl
  · rfl

theorem minds_word {w : Nat} {el : Bool} {x : Nat} (h : x ∈ minds w el) : x ∈ words := (List.mem_filter.1 h).1

/-- **Every turn of a thread's loop is good**, and so is the end of each split. -/
theorem turns_good {w : Nat} (hw : w < 16) {el h : Bool} (ht : turning w el = true) (i : Nat) : (∀ last, Good w (i / pace w) el (turnTag w el h last (i % 24)).marks fun x => stand w el h x i) ∧
    ((i + 1) % pace w = 0 → Over w (i / pace w) el fun x => (stand w el h x i).run x (turnTag w el h true (i % 24)).marks) := by
  obtain ⟨e1, e2, e3, e4⟩ := like_same hw el
  have hr : rounds (like w) el = true := by
    have h1 := List.all_eq_true.1 rounds_all (like w) (by clear * - hw; interval_cases w <;> decide)
    have h2 := List.all_eq_true.1 h1 el (by cases el <;> decide)
    rw [← e3, ht] at h2; exact h2
  obtain ⟨g1, g2⟩ := turns_like hr i
  constructor
  · intro last l1 m l2 hl
    have ha := acts_same hw el h last i
    have g := g1 last
    rw [← e1] at g
    rw [hl, List.map_append, List.map_cons] at ha
    obtain ⟨l1', l', h1, h2, h3⟩ := List.map_eq_append_iff.1 ha.symm
    obtain ⟨m', l2', rfl, h4, h5⟩ := List.map_eq_cons_iff.1 h3
    rw [like_three] at g
    obtain ⟨g3, g4⟩ := g l1' m' l2' h1
    have ea : m'.a = m.a := congrArg Prod.fst h4
    have ek : m'.k = m.k := congrArg Prod.snd h4
    rw [ea, ek] at g3 g4
    have run1 : ∀ {x} {s : Cnt}, s.run x l1' = s.run x l1 := Cnt.run_act h2
    have run2 : ∀ {x} {s : Cnt}, s.run x (l1' ++ [m']) = s.run x (l1 ++ [m]) := Cnt.run_act (by simp [h2, h4])
    refine ⟨fun hk => ?_, fun hk hm => ?_⟩
    · intro hx
      obtain ⟨g5, g6⟩ := g3 hk hx
      refine ⟨by rw [(e4 _ hx).1]; exact g5, fun z hz => ?_⟩
      have hz' := minds_word hz
      have S := g6 z (minds_same hw el ▸ hz)
      dsimp only at S ⊢
      rw [run2, run2, ← stand_same hw hx (h := h), ← stand_same hw hz' (h := h)] at S
      obtain ⟨b1, b2, -, -⟩ := e4 z hz'
      exact ⟨fun hh => S.clock (b2 ▸ hh), fun hb hh => by rw [(e4 _ hx).2.2.1]; exact S.back (by rw [← (e4 _ hx).2.2.1]; exact hb) (b2 ▸ hh), S.part⟩
    · have := g4 hk (minds_same hw el ▸ hm)
      rw [run1] at this
      change ((stand w el h m.a i).run m.a l1).c = _
      rw [stand_same hw (minds_word hm)]; exact this
  · intro hp z hz hh
    have hx := minds_word hz
    rw [minds_same hw] at hz
    have := g2 (e1 ▸ hp) z hz ((e4 z hx).2.1 ▸ hh)
    rw [like_three, ← e1] at this
    change _ ≤ part z ((stand w el h z i).run z _).a
    rw [stand_same hw hx, Cnt.run_act (acts_same hw el h true i)]; exact this

/-! ## A thread's way -/
namespace Who
variable {u : Who}

theorem pace_turns (h16 : u.w < 16) {i : Nat} (hi : i < u.turns) : i / pace u.w < u.splits ∧ (u.w < 2 → u.el = true) ∧ u.turns = pace u.w * u.splits := by
  unfold turns pace at *
  by_cases h0 : u.w = 0 ∨ u.w = 1
  · rw [ite_eq_left h0] at hi ⊢
    rw [ite_eq_right (by omega)]
    split at hi
    · rename_i he; rw [ite_eq_left he]; exact ⟨by omega, fun _ => he, by omega⟩
    · omega
  rw [ite_eq_right h0] at hi ⊢
  by_cases h2 : u.w = 2
  · rw [ite_eq_left h2] at hi ⊢; rw [ite_eq_left (.inl h2)]; exact ⟨by omega, by omega, rfl⟩
  rw [ite_eq_right h2] at hi ⊢
  by_cases h3 : u.w = 3
  · rw [ite_eq_left h3] at hi ⊢; rw [ite_eq_right (by omega)]; exact ⟨by omega, by omega, by omega⟩
  rw [ite_eq_right h3] at hi ⊢
  by_cases h4 : u.w < 12
  · rw [ite_eq_left h4] at hi ⊢; rw [ite_eq_left (by omega)]; exact ⟨by omega, by omega, rfl⟩
  · rw [ite_eq_right h4, ite_eq_left h16] at hi ⊢; rw [ite_eq_right (by omega)]; exact ⟨by omega, by omega, by omega⟩

theorem go_fine : ([true, false].all fun el => (tab 3 el fun _ => ⟨0, 0, 0⟩).fine 3 0 el (Tag.go 3 (if el then 0 else 1)).marks) = true := by decide +kernel

/-- The legs that do something at a word, once it is made: the last before the loop, of warp 3, and the loop's. -/
theorem marks_when (f : Fits u) {j : Nat} {m : Mark} (hm : m ∈ u.marksAt j) (hk : m.k.inits = false) :
    (j = 6 ∧ u.w = 3 ∧ 0 < u.splits ∧ u.marksAt j = (Tag.go 3 (if u.el then 0 else 1)).marks ∧ ∀ x, u.stands x j = ⟨0, 0, 0⟩) ∨
      ∃ i, j = 7 + i ∧ i < u.turns ∧ u.w < 16 ∧ turning u.w u.el = true ∧ u.marksAt j = (turnTag u.w u.el u.half (decide (i + 1 = u.turns)) (i % 24)).marks ∧ ∀ x, u.stands x j = stand u.w u.el u.half x i := by
  by_cases h7 : j < 7
  · by_cases h6 : j = 6
    · subst h6
      left
      have hm' := hm
      change m ∈ u.goes.marks at hm
      by_cases h3 : u.w = 3
      · have hg : u.goes = .go 3 (if u.splits = 0 then 2 else if u.el then 0 else 1) := by unfold goes; simp [h3]
        by_cases h0 : u.splits = 0
        · rw [hg, ite_eq_left h0] at hm; cases hm
        rw [ite_eq_right h0] at hg
        exact ⟨rfl, h3, by omega, congrArg Tag.marks hg, u.stands_six⟩
      · obtain ⟨r, v, hg, hr⟩ : ∃ r v, u.goes = .go r v ∧ r ≠ 3 := by
          unfold goes; (repeat' split) <;> exact ⟨_, _, rfl, by omega⟩
        rw [hg, go_marks hr] at hm; cases hm
    · exfalso
      by_cases h1 : j = 1
      · subst h1; obtain ⟨n, hn⟩ := u.first_marks m hm; rw [hn] at hk; cases hk
      · have : u.marksAt j = [] := by have : j < 6 := by omega
                                      interval_cases j <;> first | rfl | exact absurd rfl h1
        rw [this] at hm; cases hm
  obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
  by_cases hi : i < u.turns
  · have hs : u.marksAt (7 + i) = (u.turn i).1.marks := by unfold marksAt; rw [sched_turn hi]; rfl
    by_cases h16 : u.w < 16
    · exact .inr ⟨i, rfl, hi, h16, turning_of f (by omega) h16, by rw [hs, turn_tag hi h16], sched_loop hi h16⟩
    · rw [hs, turn_marks f h16] at hm; cases hm
  · exfalso
    unfold marksAt at hm
    rw [show 7 + i = 7 + u.turns + (i - u.turns) by omega, sched_tail] at hm
    cases hx : u.tail (i - u.turns) with
    | none => rw [hx] at hm; cases hm
    | some x => rw [hx] at hm; change m ∈ x.1.marks at hm; rw [tail_marks hx] at hm; cases hm

/-- **What is so at each mark of a leg**, in a split that the block has. -/
theorem marks_good (f : Fits u) {j : Nat} {m : Mark} (hm : m ∈ u.marksAt j) (hk : m.k.inits = false) : ∃ q < u.splits, Good u.w q u.el (u.marksAt j) fun x => u.stands x j := by
  rcases marks_when f hm hk with ⟨-, h3, h0, e, hs⟩ | ⟨i, rfl, hi, h16, ht, e, hs⟩
  · refine ⟨0, h0, ?_⟩
    rw [e, h3, show (fun x => u.stands x j) = fun _ => ⟨0, 0, 0⟩ from funext hs]
    exact tab_fine (List.all_eq_true.1 go_fine u.el (by cases u.el <;> decide))
  · refine ⟨_, (pace_turns h16 hi).1, ?_⟩
    rw [e, show (fun x => u.stands x (7 + i)) = fun x => stand u.w u.el u.half x i from funext hs]
    exact (turns_good h16 ht i).1 _

/-- **After its loop a thread has nothing more to arrive at**: it has all the phases of the block's splits. -/
theorem ended (f : Fits u) {j : Nat} (hj : 7 + u.turns ≤ j) {z : Nat} (hz : z ∈ words) (hh : holds z u.w u.el = true) : u.splits ≤ part z (u.stands z j).a := by
  have h16 := (seat_kind hz f.w hh).2.1
  have h0 : u.splits ≤ part z (u.stands z (7 + u.turns)).a := by
    by_cases h0 : u.turns = 0
    · have : u.splits = 0 := by
        unfold turns at h0
        by_cases h2 : u.w = 0 ∨ u.w = 1
        · have he : u.el = true := by
            obtain ⟨-, -, ⟨h3, -⟩ | ⟨-, h3, -⟩⟩ := seat_kind hz f.w hh
            · have := holds_a h3 hh; omega
            · exact h3
          rw [ite_eq_left h2, ite_eq_left he] at h0; exact h0
        rw [ite_eq_right h2] at h0
        (repeat' split at h0) <;> omega
      rw [this]; exact Nat.zero_le _
    · obtain ⟨i, hi⟩ : ∃ i, u.turns = i + 1 := ⟨u.turns - 1, by omega⟩
      obtain ⟨p1, -, p2⟩ := pace_turns (u := u) h16 (i := i) (by omega)
      have hp : (i + 1) % pace u.w = 0 := by rw [← hi, p2, Nat.mul_mod_right]
      have hq : i / pace u.w + 1 = u.splits := by
        rw [p2] at hi
        rcases pace_two u.w with e | e <;> rw [e] at hi ⊢ <;> omega
      have := (turns_good h16 (turning_of f (by omega) h16) (h := u.half) i).2 hp z (List.mem_filter.2 ⟨hz, by simp [hh]⟩) hh
      rw [hq] at this
      rw [hi, ← Nat.add_assoc]
      change _ ≤ part z ((u.stands z (7 + i)).run z (u.marksAt (7 + i))).a
      rw [sched_loop (by omega) h16, show u.marksAt (7 + i) = (u.turn i).1.marks by unfold marksAt; rw [sched_turn (by omega)]; rfl, turn_tag (by omega) h16, decide_eq_true hi.symm]
      exact this
  obtain ⟨n, rfl⟩ : ∃ n, j = 7 + u.turns + n := ⟨j - (7 + u.turns), by omega⟩
  clear hj
  induction n with
  | zero => exact h0
  | succ n ih =>
    change _ ≤ part z ((u.stands z (7 + u.turns + n)).run z (u.marksAt (7 + u.turns + n))).a
    have : u.marksAt (7 + u.turns + n) = [] := by
      unfold marksAt; rw [sched_tail]
      cases hx : u.tail n with
      | none => rfl
      | some x => exact tail_marks hx
    rw [this]; exact ih
end Who

/-! ## A thread of a run -/
namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {u : Threads S}

/-- What is so at the mark of a step. -/
theorem step_good {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k.inits = false) : ∃ q < (W.who u).splits, ∃ l1 l2 σ, Good (W.who u).w q (W.who u).el (l1 ++ m :: l2) σ ∧ ∀ x, (σ x).run x l1 = W.cnt u x i := by
  obtain ⟨j, y, h1, h2, rfl⟩ := h
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem h2
  have hs := Tag.marks_sorted (W.tag_ok u h1)
  have hma : (W.who u).marksAt (j + (W.who u).skip) = l1 ++ m :: l2 := by unfold Who.marksAt; rw [show (W.who u).sched (j + (W.who u).skip) = some y from h1]; exact hl
  obtain ⟨q, hq, g⟩ := Who.marks_good (W.fits u) (m := m) (by rw [hma]; simp) hk
  rw [hma] at g
  exact ⟨q, hq, l1, l2, _, g, fun x => by rw [W.cnt_leg u _ h1 (Tag.mark_in (W.tag_ok u h1) h2).1.le, hl, (upto_at (hl ▸ hs)).1]⟩

/-- **What is so where a thread waits**: its warp is one of those that wait there, the phase is of a split of the block, and it has yet to arrive nowhere at which it would be waited for before that. -/
theorem hopped {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k.hops = true) : waits m.a (W.who u).w = true ∧ (0 < W.hops u m.a (i + 1) → part m.a (W.hops u m.a (i + 1) - 1) < (W.who u).splits) ∧
    ∀ z ∈ words, holds z (W.who u).w (W.who u).el = true → due m.a (W.hops u m.a (i + 1)) ≤ per z * W.arrs u z (i + 1) + dawn z ∧ (z = (back m.a (W.who u).w).1 → W.arrs u z (i + 1) + (back m.a (W.who u).w).2 ≤ W.hops u m.a (i + 1)) := by
  obtain ⟨q, hq, l1, l2, σ, g, e⟩ := W.step_good h (by cases hm : m.k <;> rw [hm] at hk <;> first | rfl | cases hk)
  have hx := W.marks_word u h
  obtain ⟨g1, g2⟩ := (g l1 m l2 rfl).1 hk hx
  have e1 : ∀ x, (σ x).run x (l1 ++ [m]) = W.cnt u x (i + 1) := fun x => by rw [Cnt.run_snoc, e, W.cnt_at u h]
  simp only [e1] at g2
  refine ⟨g1, fun h0 => ?_, fun z hz hh => ?_⟩
  · exact ((g2 m.a (List.mem_filter.2 ⟨hx, by simp [g1]⟩)).part h0).trans_lt hq
  · have := g2 z (List.mem_filter.2 ⟨hz, by simp [hh]⟩)
    exact ⟨this.clock hh, fun hb => this.back hb hh⟩
/-- An arrival has all its copies before it. -/
theorem copied {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k.ends = true) : (W.cnt u m.a i).c = (parts m.a).length := by
  have hb : m.k.brings = true := by cases hm : m.k <;> rw [hm] at hk <;> first | rfl | cases hk
  obtain ⟨q, hq, l1, l2, σ, g, e⟩ := W.step_good h (by cases hm : m.k <;> rw [hm] at hk <;> first | rfl | cases hk)
  rw [← e]
  exact (g l1 m l2 rfl).2 hk (List.mem_filter.2 ⟨W.marks_word u h, by simp [(W.arrives u h hb).1]⟩)

/-- **What a thread has waited for is over before its next arrival anywhere is due.** -/
theorem clock (i : Nat) (x : Nat) {z : Nat} (hz : z ∈ words) (hh : holds z (W.who u).w (W.who u).el = true) : due x (W.hops u x i) ≤ per z * W.arrs u z i + dawn z := by
  by_cases h0 : W.hops u x i = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨i', h1, m, b, h2, rfl, h4, h5⟩ := W.hop_back u (Nat.pos_of_ne_zero h0) le_rfl
  have := ((W.hopped h2 (by rw [h4]; rfl)).2.2 z hz hh).1
  rw [h5] at this
  exact this.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (W.cnt_mono u z h1).1) _)
/-- Past its loop a thread has made each arrival of the block's splits. -/
theorem spent {i j : Nat} {y : Tag × Spot} (h : W.tag u j = some y) (hj : 7 + (W.who u).turns ≤ j + (W.who u).skip) (hi : W.base u j ≤ i) {z : Nat} (hz : z ∈ words) (hh : holds z (W.who u).w (W.who u).el = true) : (W.who u).splits ≤ part z (W.arrs u z i) := by
  have h1 := Who.ended (W.fits u) hj hz hh
  have h2 := W.cnt_leg u z h (Nat.zero_le _)
  rw [upto_none fun _ _ => Nat.zero_le _] at h2
  have h3 : W.arrs u z (W.base u j) = ((W.who u).stands z (j + (W.who u).skip)).a := congrArg Cnt.a h2
  rw [← h3] at h1
  exact h1.trans (part_mono z (W.cnt_mono u z hi).1)
end Ways
end Lachesis.MegaMhc
