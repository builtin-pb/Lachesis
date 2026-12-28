import Kernels.MegaMhc.Ways
import Kernels.MegaMhc.ActsMeet
import Proofs.Kit.Warp.LaneStep

/-! # Where the lanes of a warp meet

Each leg has its lines where the warp meets, in their order (`Tag.sites`), whichever lane runs it. So lanes that have met equally often come to one line (`Who.one_site`). -/

namespace Lachesis.MegaMhc
open Front Flow

/-- An item where the warp meets. -/
noncomputable def Item.stop (it : Item) : Bool := (lines it.pc).2.mask.isSome

def Tag.sites : Tag → List Nat
  | wait | mix _ | mixR _ | norm _ | normR _ | mulP _ | exit => []
  | first w _ => match w with | 0 => [12, 58] | 1 => [12, 28] | 2 => [12, 144] | 3 => [12, 53] | _ => [12]
  | go r v => match r with
    | 0 => match v with | 0 => [462, 469, 1276] | _ => [462, 469, 1276, 1335]
    | 1 => match v with | 0 => [462, 469, 1340] | _ => [462, 469, 1340, 1392]
    | 2 => [462, 469]
    | 3 => match v with | 0 | 1 => [462, 469, 1405, 1440] | _ => [462, 469]
    | 4 => [462, 3561] | 5 => [462, 1635] | 6 => [462, 2596] | 7 => [462, 3697] | _ => [462]
  | res _ last => bif last then [1335] else []
  | fn last => bif last then [1392] else []
  | mulK .. => [511, 530, 549, 568, 587, 603, 622, 641, 660, 679, 695, 714, 733, 752, 771, 787, 806, 825, 844, 863, 880, 898, 917, 936, 955, 972, 991, 1010, 1029, 1048, 1065, 1084, 1103, 1122, 1141, 1158, 1177, 1196, 1215, 1234, 1245]
  | mulE .. => [1260]
  | coef .. => [1519, 1519, 1519, 1519, 1607, 1611]
  | drain .. => [3597, 3599, 3600, 3626, 3630, 3658, 3662]
  | postP g .. => match g with | 0 => [1680, 1684] | _ => [2641, 2645]
  | postK g .. => match g with | 0 => [1956, 1975, 2134, 2153, 2311, 2330, 2488, 2507, 2510, 2513] | _ => [2919, 2938, 3097, 3116, 3274, 3293, 3451, 3470, 3473, 3476]
  | postE g .. => match g with | 0 => [2539, 2541, 2544, 2546, 2549, 2551, 2554, 2556, 2570, 2574, 2582] | _ => [3502, 3504, 3507, 3509, 3512, 3514, 3517, 3519, 3533, 3537, 3545]
  | postOut g => match g with | 0 => [2592, 2593, 2594] | _ => [3555, 3556, 3557]
  | tok .. => [3754, 3756, 3758, 3760, 3762, 3832, 3834, 3836, 3841, 3843, 3847, 3849]
  | pass _ => [3856, 3858, 3863, 3865]
  | tokE .. => [3882]
  | out | outN | fin => [4179]
  | out3 => [4179, 4183]
  | goN => [3900]
  | tick .. => [3911, 4037, 4038]
  | tickEnd _ => [3911]

/-- How far on from the block's first column a tensor map's column is. -/
def colOf : Term → Option Nat
  | .binary (.add 32) (.var 4) t => if t = .binary (.and 32) (.binary (.shl 32) (.var 3) (.lit 21)) (.lit 6291456) then some 0 else none
  | .binary (.add 32) (.binary (.add 32) (.var 4) t) (.lit k) => if t = .binary (.and 32) (.binary (.shl 32) (.var 3) (.lit 21)) (.lit 6291456) then some k else none
  | .binary (.add 32) (.ternary (.madLo 32) (.lit j) (.lit 24) (.binary (.add 32) t (.var 4))) (.lit k) => if t = .binary (.shl 32) (.binary (.and 32) (.var 3) (.lit 3)) (.lit 21) then some (24 * j + k) else none
  | _ => none

/-- That an item is a meeting of all lanes, by its operands. -/
noncomputable def Item.meets (it : Item) : Bool := it.on.isNone && match (lines it.pc).2, it.args with
  | .barWarp _, [.lit n] => Nat.beq (n % 2 ^ 32) full
  | .tcWait _, _ => true
  | .setmaxnreg, _ => true
  | .elect d p _, [.lit n] => Nat.beq (n % 2 ^ 32) full && !Nat.beq d p
  | .shfl md d p _ _ _ _, [_, .lit b, .lit c, .lit n] => Nat.beq (n % 2 ^ 32) full && !Nat.beq d p && Nat.blt b 32 && Nat.beq c 31 && match md with | .idx | .bfly => true | _ => false
  | .bar _ _ .sync, [.lit b, .lit n] => Nat.blt b 16 && Nat.blt n (2 ^ 32) && Nat.beq (n % 32) 0
  | .alloc .., [.lit a, .lit n] => Nat.beq a (1024 + 226584) && Nat.beq n 256
  | .dealloc .., [.var 4, .lit n] => Nat.beq n 256
  | .tcSt .s16x256b false _ 0 0 xs, a :: _ => (colOf a).any fun c => Nat.ble (c + 2 * xs.length) 256 && Nat.beq (xs.length % 4) 0
  | .tcLd .s16x256b false ds _ 0 0, [a] => (colOf a).any fun c => Nat.ble (c + 2 * ds.length) 256 && Nat.beq (ds.length % 4) 0 && decide ds.Nodup
  | _, _ => false

/-- The first of a path's meetings comes first. -/
def ascends : Nat → List Item → Bool
  | _, [] => true
  | n, it :: l => Nat.ble n it.o && ascends (it.o + 1) l

noncomputable def Tag.stops (t : Tag) : List Item := t.log.items.filter Item.stop

set_option maxRecDepth 100000 in
private theorem stops_all : (Tag.all.all fun t => decide (t.stops.map (·.pc) = t.sites) && ascends 0 t.stops && t.stops.all Item.meets) = true := by decide +kernel

theorem Tag.stops_eq {t : Tag} (h : t.ok = true) : t.stops.map (·.pc) = t.sites ∧ ascends 0 t.stops = true ∧ ∀ it ∈ t.stops, it.meets = true := by
  have := List.all_eq_true.1 stops_all t (mem_all t h)
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, List.all_eq_true.1 this.2⟩

/-- How often a path has met before its step `m`. -/
noncomputable def Tag.met (t : Tag) (m : Nat) : Nat := (t.stops.filter fun it => Nat.blt it.o m).length

theorem ascends_ge : ∀ {l : List Item} {n : Nat}, ascends n l = true → ∀ it ∈ l, n ≤ it.o
  | a :: l, n, h, it, hm => by
    unfold ascends at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · have := ascends_ge h.2 it hm; omega

theorem ascends_at : ∀ {l : List Item} {n : Nat}, ascends n l = true → ∀ it ∈ l, l[(l.filter fun i => Nat.blt i.o it.o).length]? = some it ∧ (l.filter fun i => Nat.blt i.o (it.o + 1)).length = (l.filter fun i => Nat.blt i.o it.o).length + 1
  | a :: l, n, h, it, hm => by
    have h' := h
    unfold ascends at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    have ge := ascends_ge h.2
    have none_ : ∀ m ≤ a.o + 1, l.filter (fun i => Nat.blt i.o m) = [] := fun m hm => List.filter_eq_nil_iff.2 fun i hi => by
      rw [Nat.blt_eq]; have := ge i hi; omega
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simp), none_ _ (by omega), none_ _ (Nat.le_refl _)]
      exact ⟨rfl, rfl⟩
    · have := ge it hm
      obtain ⟨h1, h2⟩ := ascends_at h.2 it hm
      rw [List.filter_cons_of_pos (by rw [Nat.blt_eq]; omega), List.filter_cons_of_pos (by rw [Nat.blt_eq]; omega)]
      exact ⟨h1, by simp [h2]⟩

theorem Tag.site_at {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.stops) : t.sites[t.met it.o]? = some it.pc ∧ t.met (it.o + 1) = t.met it.o + 1 := by
  obtain ⟨h1, h2, -⟩ := t.stops_eq h
  obtain ⟨h3, h4⟩ := ascends_at h2 it hi
  exact ⟨by rw [← h1, List.getElem?_map]; exact congrArg (Option.map _) h3, h4⟩

theorem Tag.met_quiet {t : Tag} {m : Nat} (h : ∀ it ∈ t.stops, it.o ≠ m) : t.met (m + 1) = t.met m := by
  unfold Tag.met; congr 1
  exact List.filter_congr fun it hi => by have := h it hi; rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]; omega

theorem Tag.met_zero (t : Tag) : t.met 0 = 0 := by unfold Tag.met; rw [List.filter_eq_nil_iff.2 (by simp)]; rfl
theorem Tag.met_all {t : Tag} (h : t.ok = true) {m : Nat} (hl : ∀ it ∈ t.stops, it.o < m) : t.met m = t.sites.length := by
  rw [← (t.stops_eq h).1, List.length_map]; unfold Tag.met; congr 1
  exact List.filter_eq_self.2 fun it hi => by rw [Nat.blt_eq]; exact hl it hi

/-! ## What a step does to the count -/
section
variable {L : Type} [DecidableEq L] {e : Env Nat L} {s s' : State} {r : StepOut L}

theorem quiet_meets {g : Guard Nat} {i : Instr Nat} (hn : Next e s r s') (hl : e.code[s.pc]? = some (g, i)) (hm : i.mask = none) : s'.meets = s.meets ∧ ∀ l o ins, ¬Warp.MeetR r l o ins := by
  have key : ∀ {a b : State} {q : StepOut L}, a.pc = s.pc → Valid e a q b → b.meets = a.meets ∧ ∀ l o ins, ¬Warp.MeetR q l o ins := by
    intro a b q ha hv
    obtain ⟨g', i', hc, f⟩ := Warp.stepFacts hv
    rw [ha, hl] at hc; cases hc
    exact ⟨by rw [f.meets, hm]; simp, fun l o ins h => by have := (f.meet l o ins h).1; rw [hm] at this; cases this⟩
  rcases hn with hv | hv
  · exact key rfl hv
  · cases hv with
    | error => exact ⟨rfl, fun l o ins ⟨k, j, h⟩ => by rcases k with _ | k <;> rcases j with _ | j <;> simp [StepOut.fail] at h⟩
    | @unset _ _ r0 b full regs line stuck fill does left =>
      obtain ⟨h1, h2⟩ := key (a := { s with regs := full }) rfl does
      refine ⟨h1, fun l o ins ⟨k, j, h⟩ => h2 l o ins ⟨k, j, ?_⟩⟩
      simp only [StepOut.fail] at h
      by_cases hk : k < r0.own.length
      · rwa [List.getElem?_append_left hk] at h
      · rw [List.getElem?_append_right (by omega)] at h
        generalize k - r0.own.length = z at h
        rcases z with _ | z <;> rcases j with _ | j <;> simp at h

/-- A step's meetings are at one word, its thread's of its count, and name its line. -/
theorem meet_at (hn : Next e s r s') : (∀ l o ins, ¬Warp.MeetR r l o ins) ∨ ∃ g i l, e.code[s.pc]? = some (g, i) ∧ i.mask.isSome ∧ ∀ l' o ins, Warp.MeetR r l' o ins → l' = l ∧ o.site = s.pc := by
  have key : ∀ {a b : State} {q : StepOut L}, a.pc = s.pc → Valid e a q b → (∀ l o ins, ¬Warp.MeetR q l o ins) ∨ ∃ g i l, e.code[s.pc]? = some (g, i) ∧ i.mask.isSome ∧ ∀ l' o ins, Warp.MeetR q l' o ins → l' = l ∧ o.site = s.pc := by
    intro a b q ha hv
    obtain ⟨g', i', hc, f⟩ := Warp.stepFacts hv
    by_cases hm : i'.mask.isSome
    · exact .inr ⟨g', i', _, ha ▸ hc, hm, fun l o ins h => ⟨(f.meet l o ins h).2.2.1, (f.meet l o ins h).2.2.2.1.trans ha⟩⟩
    · exact .inl fun l o ins h => hm (f.meet l o ins h).1
  rcases hn with hv | hv
  · exact key rfl hv
  · cases hv with
    | error => exact .inl fun l o ins ⟨k, j, h⟩ => by rcases k with _ | k <;> rcases j with _ | j <;> simp [StepOut.fail] at h
    | @unset _ _ r0 b full regs line stuck fill does left =>
      have back : ∀ l o ins, Warp.MeetR r0.fail l o ins → Warp.MeetR r0 l o ins := fun l o ins ⟨k, j, h⟩ => ⟨k, j, by
        simp only [StepOut.fail] at h
        by_cases hk : k < r0.own.length
        · rwa [List.getElem?_append_left hk] at h
        · rw [List.getElem?_append_right (by omega)] at h
          generalize k - r0.own.length = z at h
          rcases z with _ | z <;> rcases j with _ | j <;> simp at h⟩
      refine (key (a := { s with regs := full }) rfl does).imp (fun h l o ins h' => h l o ins (back _ _ _ h')) ?_
      rintro ⟨g, i, l, h1, h2, h3⟩
      exact ⟨g, i, l, h1, h2, fun l' o ins h => h3 l' o ins (back _ _ _ h)⟩
end

private theorem warp_and : ∀ w < 24, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [w, 21], 6291456] = 2 ^ 21 * (w % 4) := by decide +kernel
private theorem warp_shl : ∀ w < 24, AluOp.apply (.shl 32) [AluOp.apply (.and 32) [w, 3], 21] = 2 ^ 21 * (w % 4) := by decide +kernel
/-- The leftmost column of what a tensor map names, and its row. -/
theorem col_eval {ρ : Valuation} {w B : Nat} (hw : ρ 3 = w) (h24 : w < 24) (hB : ρ 4 = B) (hb : B ≤ 256) : ∀ {t : Term} {c : Nat}, colOf t = some c → c ≤ 256 → t.eval ρ = 2 ^ 16 * (32 * (w % 4)) + (B + c) := by
  intro t c h hc
  have e1 : (Term.binary (.and 32) (.binary (.shl 32) (.var 3) (.lit 21)) (.lit 6291456)).eval ρ = 2 ^ 21 * (w % 4) := by
    change AluOp.apply (.and 32) [AluOp.apply (.shl 32) [ρ 3, 21], 6291456] = _
    rw [hw]; exact warp_and w h24
  have e2 : (Term.binary (.shl 32) (.binary (.and 32) (.var 3) (.lit 3)) (.lit 21)).eval ρ = 2 ^ 21 * (w % 4) := by
    change AluOp.apply (.shl 32) [AluOp.apply (.and 32) [ρ 3, 3], 21] = _
    rw [hw]; exact warp_shl w h24
  have add : ∀ x y, AluOp.apply (.add 32) [x, y] = (x + y) % 2 ^ 32 := fun _ _ => rfl
  have mad : ∀ x y z, AluOp.apply (.madLo 32) [x, y, z] = (x * y + z) % 2 ^ 32 := fun _ _ _ => rfl
  unfold colOf at h
  have h4 := Nat.mod_lt w (show 0 < 4 by decide)
  split at h
  · split at h <;> cases h
    rename_i h; have h := congrArg (Term.eval ρ) h; rw [e1] at h
    simp only [Term.eval, h, hB, add]; omega
  · split at h <;> cases h
    rename_i h; have h := congrArg (Term.eval ρ) h; rw [e1] at h
    simp only [Term.eval, h, hB, add]; omega
  · split at h <;> cases h
    rename_i h; have h := congrArg (Term.eval ρ) h; rw [e2] at h
    simp only [Term.eval, h, hB, add, mad]; omega
  · cases h

theorem _root_.Option.any_eq_some {α : Type} {p : α → Bool} {o : Option α} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- The number that a lane offers at a meeting. -/
noncomputable def Item.arg (it : Item) (ρ : Valuation) : Nat := match (lines it.pc).2, it.args with
  | .alloc .., [a, n] | .dealloc .., [a, n] => Nat.pair (n.eval ρ) (a.eval ρ)
  | .shfl .., a :: _ => a.eval ρ % 2 ^ 32
  | .bar .., a :: _ | .tcSt .., a :: _ | .tcLd .., a :: _ => a.eval ρ
  | _, _ => 0
/-- What that number goes by, beside the line, where the lanes must offer one. -/
noncomputable def Item.key (it : Item) : Option Nat := match (lines it.pc).2, it.args with
  | .bar .., .lit b :: _ => some b
  | .alloc .., _ | .dealloc .., _ => some 0
  | .tcSt .., a :: _ | .tcLd .., a :: _ => colOf a
  | _, _ => none

theorem span_len {R : Type} {L : Type} [DecidableEq L] {e : Env R L} {a m c : Nat} {l : List L} (h : e.span a m c = some l) : l.length = m * c := by
  unfold Env.span at h
  rw [(mapM_getElem? h).1]
  simp [List.length_flatMap]

/-- What comes past a meeting has no other, does not fail if each lane has offered, and accesses some place. -/
def Sure (ins : Offers) (rest : List (List (Ev Loc))) : Prop := ∀ st ∈ rest, (∀ l o y, Ev.meet l o y ∉ st) ∧ ((∀ q, (ins q).isSome) → Ev.fail ∉ st) ∧ ∀ b, Ev.acc b ∈ st → b.fp ≠ []

theorem sure_shfl {ins : Offers} {j : Fin 32} {rest : List (List (Ev Loc))} {P : Offer → Prop} (h : match ins j with | some o => rest = [] ∧ P o | none => rest = [[.fail]]) : Sure ins rest := by
  intro st hst
  cases ho : ins j with
  | some o => rw [ho] at h; rw [h.1] at hst; cases hst
  | none =>
    rw [ho] at h
    rw [h] at hst; obtain rfl := List.mem_singleton.1 hst
    exact ⟨by simp, fun hq => (by have := hq j; rw [ho] at this; cases this), by simp⟩

/-- **What a warp's meeting line records**: a meeting, after the issue of what it copies, if anything; what comes past the meeting is `Sure`. -/
theorem Item.meets_rec {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {it : Item} {s s' : State} {r : StepOut Loc} (hm : it.meets = true) (hi : it.Is (env k t) ρ (lines it.pc) s)
    (hc : Coded (env k t) lines) (hn : Next (env k t) s r s') (hw : ρ 3 = t.2.val / 32) (hB : (∃ l, (lines it.pc).2 = l ∧ match l with | .dealloc .. | .tcSt .. | .tcLd .. => True | _ => False) → ρ 4 ≤ 256) :
    ∃ pre r0 x ord agree, r.own = pre ++ r0.own ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) ∧ (x = it.arg ρ ∧ (agree = true → it.key.isSome = true)) ∧ Meets k t s s' x ord agree Sure r0 := by
  have sure : ∀ {x ord agree good} {r : StepOut Loc}, Meets k t s s' x ord agree good r → (∀ ins rest, good ins rest → Sure ins rest) → Meets k t s s' x ord agree Sure r :=
    fun ⟨h1, ins, H⟩ hg => ⟨h1, ins, H.imp_left fun ⟨h2, u, v, rest, h3, h4⟩ => ⟨h2, u, v, rest, h3, hg _ _ h4⟩⟩
  have fin : ∀ {x ord agree good} {r : StepOut Loc}, Meets k t s s' x ord agree good r → (∀ ins rest, good ins rest → Sure ins rest) → x = it.arg ρ ∧ (agree = true → it.key.isSome = true) → ∃ pre r0 x ord agree, r.own = pre ++ r0.own ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) ∧ (x = it.arg ρ ∧ (agree = true → it.key.isSome = true)) ∧ Meets k t s s' x ord agree Sure r0 :=
    fun M hg ha => ⟨[], _, _, _, _, rfl, .inl rfl, ha, sure M hg⟩
  unfold Item.meets at hm
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
  obtain ⟨ho, hm⟩ := hm
  have A := hi.at_ hc hn ho
  have hw24 : t.2.val / 32 < 24 := by have := h.tid t; omega
  have h7 : t.2.val % 128 / 32 = t.2.val / 32 % 4 := by omega
  unfold Item.arg Item.key at fin ⊢
  generalize hl : (lines it.pc).2 = l at A hm hB fin ⊢
  generalize it.args = as at A hm fin ⊢
  split at hm
  · rw [Nat.beq_eq] at hm; exact fin (A.barWarp h hm) (by rintro _ _ rfl; simp [Sure]) ⟨rfl, nofun⟩
  · exact fin (A.tcWait h) (by rintro _ _ rfl; simp [Sure]) ⟨rfl, nofun⟩
  · exact fin (A.setmaxnreg h) (by rintro _ _ ⟨_, rfl⟩; simp [Sure]) ⟨rfl, nofun⟩
  · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at hm
    exact fin (A.elect h hm.2 hm.1) (by rintro _ _ ⟨rfl, -⟩; simp [Sure]) ⟨rfl, nofun⟩
  · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at hm
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, h4⟩ := hm
    split at h4
    · exact fin (A.shfl h h2 h1 (j := ⟨_, h3⟩) (shfl_idx (Nat.mod_lt _ (by decide)) h3)) (fun _ _ => sure_shfl) ⟨rfl, nofun⟩
    · exact fin (A.shfl h h2 h1 (j := ⟨_, Nat.xor_lt_two_pow (n := 5) (Nat.mod_lt _ (by decide)) h3⟩) (shfl_bfly (Nat.mod_lt _ (by decide)) h3)) (fun _ _ => sure_shfl) ⟨rfl, nofun⟩
    · cases h4
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hm
    exact fin (A.bar h hm.1.1 hm.1.2 hm.2) (by rintro _ _ ⟨_, _, rfl⟩; simp [Sure]) ⟨rfl, fun _ => rfl⟩
  · simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine fin (At.alloc (o := 226584) h A (by decide) (by decide)) ?_ ⟨rfl, fun _ => rfl⟩
    rintro _ _ ⟨rest', v, rfl, h1⟩ st hst
    rcases List.mem_append.1 hst with h2 | h2
    · split at h1
      · obtain ⟨_, _, _, _, _, h3, -, -, rfl⟩ := h1
        have h4 := span_len h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> simp [smw]
        rintro rfl; simp [tmemLanes] at h4
      · subst h1; cases h2
    · obtain rfl := List.mem_singleton.1 h2; simp
  · rw [Nat.beq_eq] at hm; subst hm
    exact fin (A.dealloc h (by have := hB ⟨_, rfl, trivial⟩; change ρ 4 + 256 ≤ 512; omega)) (by
      intro _ _ h1; split at h1
      · obtain ⟨_, _, rfl⟩ := h1; simp [Sure, cols]
      · rw [h1]; simp [Sure]) ⟨rfl, fun _ => rfl⟩
  · obtain ⟨c, h1, h2⟩ := Option.any_eq_some hm
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h2
    have h3 := hB ⟨_, rfl, trivial⟩
    rw [List.map_cons, col_eval hw hw24 rfl h3 h1 (by omega)] at A
    obtain ⟨r0, rfl, M⟩ := A.tcSt h ⟨⟨by omega, by omega⟩, h2.2, by omega⟩
    exact ⟨[_], _, _, _, _, rfl, .inr ⟨_, rfl⟩, ⟨(col_eval hw hw24 rfl h3 h1 (by omega)).symm, fun _ => by simp only [h1]; rfl⟩, sure M (by rintro _ _ rfl; simp [Sure])⟩
  · obtain ⟨c, h1, h2⟩ := Option.any_eq_some hm
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at h2
    have h3 := hB ⟨_, rfl, trivial⟩
    rw [List.map_cons, col_eval hw hw24 rfl h3 h1 (by omega)] at A
    obtain ⟨u, p, r0, rfl, M⟩ := A.tcLd h h2.2 ⟨⟨by omega, by omega⟩, h2.1.2, by omega⟩
    exact ⟨[_], _, _, _, _, rfl, .inr ⟨_, rfl⟩, ⟨(col_eval hw hw24 rfl h3 h1 (by omega)).symm, fun _ => by simp only [h1]; rfl⟩, sure M (by rintro _ _ ⟨rfl, -⟩; simp [Sure])⟩
  · cases hm

/-- **At each of its meetings a warp's lane counts one more**, whether the meeting goes well or not. -/
theorem Item.meets_ok {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {it : Item} {s s' : State} {r : StepOut Loc} (hm : it.meets = true) (hi : it.Is (env k t) ρ (lines it.pc) s)
    (hc : Coded (env k t) lines) (hn : Next (env k t) s r s') (hw : ρ 3 = t.2.val / 32) (hB : (∃ l, (lines it.pc).2 = l ∧ match l with | .dealloc .. | .tcSt .. | .tcLd .. => True | _ => False) → ρ 4 ≤ 256) :
    s'.meets = s.meets + 1 ∧ ∃ x ins, Warp.MeetR r (k.own (.meet t.1.val (t.2.val / 32) full s.meets)) { site := s.pc, arg := x } ins := by
  obtain ⟨pre, r0, x, ord, agree, h1, -, -, M⟩ := Item.meets_rec h hm hi hc hn hw hB
  obtain ⟨ins, h2⟩ := M.first h
  exact ⟨M.1, _, ins, pre.length, 0, by rw [h1, List.getElem?_append_right le_rfl, Nat.sub_self]; exact h2⟩

/-- What the offered number is, by the line, its key, the warp and the first column. -/
def offered (w B c : Nat) : Instr Nat → Nat
  | .bar .. => c
  | .alloc .. => Nat.pair 256 (1024 + 226584)
  | .dealloc .. => Nat.pair 256 B
  | _ => 2 ^ 16 * (32 * (w % 4)) + (B + c)
theorem Item.arg_key {it : Item} (hm : it.meets = true) {c : Nat} (h : it.key = some c) {ρ : Valuation} (hw : ρ 3 < 24) (hB : ρ 4 ≤ 256) : it.arg ρ = offered (ρ 3) (ρ 4) c (lines it.pc).2 := by
  have hc := fun {t c} => col_eval (ρ := ρ) (w := ρ 3) (B := ρ 4) rfl hw rfl hB (t := t) (c := c)
  unfold Item.meets at hm
  rw [Bool.and_eq_true] at hm
  replace hm := hm.2
  unfold Item.key at h
  unfold Item.arg
  generalize (lines it.pc).2 = l at *
  generalize it.args = as at *
  split at hm <;> first | cases hm; done | skip
  all_goals simp only [reduceCtorEq] at h
  · cases h; rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq] at hm; obtain ⟨rfl, rfl⟩ := hm; rfl
  · rw [Nat.beq_eq] at hm; subst hm; rfl
  · rw [h, Option.any_some, Bool.and_eq_true, Nat.ble_eq] at hm; exact hc h (by omega)
  · rw [h, Option.any_some, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at hm; exact hc h (by omega)

end Lachesis.MegaMhc
