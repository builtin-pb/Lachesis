import Kernels.MegaMoe.Read
import Kernels.MegaMoe.Bars
import Kernels.MegaMoe.Trap

/-!
# How far a thread is in its round

Each task has 16 steps. A loop over them counts in a number of its own; with that number and with the task's count of 2,048 elements known, each of the loops' branches is decided, so a table of the lines says how the steps waited for stand to the rounds. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- What a thread at a line knows of its round's steps: how many are over, by itself or by the numbers `vs`, which are one of `R`, and `d` more; or that no thread comes to the line. -/
inductive Stand
  | is (J : Nat)
  | by_ (vs R : List Nat) (d : Nat)
  | dead

def Stand.Holds (ρ : Valuation) (J : Nat) : Stand → Prop
  | is J' => J = J'
  | by_ vs R d => ∃ x ∈ R, (∀ v ∈ vs, ρ v = x) ∧ J = x + d
  | dead => False

/-- A term of these numbers only. -/
def usesOnly (us : List Nat) : Term → Bool
  | .lit _ => true
  | .var v => us.any (Nat.beq v)
  | .unary _ x | .part x _ _ | .disp x _ _ => usesOnly us x
  | .binary _ x y => usesOnly us x && usesOnly us y
  | .ternary _ x y z => usesOnly us x && usesOnly us y && usesOnly us z

theorem uses_eval {us : List Nat} {ρ σ : Valuation} (h : ∀ u ∈ us, ρ u = σ u) : ∀ {t : Term}, usesOnly us t = true → t.eval ρ = t.eval σ
  | .lit _, _ => rfl
  | .var v, hv => by
    obtain ⟨u, h1, h2⟩ := List.any_eq_true.1 hv
    rw [Nat.beq_eq] at h2; subst h2; exact h v h1
  | .unary _ x, hv => by simp only [Term.eval]; rw [uses_eval h (t := x) hv]
  | .part x _ _, hv => by simp only [Term.eval]; rw [uses_eval h (t := x) hv]
  | .disp x _ _, hv => by simp only [Term.eval]; rw [uses_eval h (t := x) hv]
  | .binary _ x y, hv => by
    simp only [usesOnly, Bool.and_eq_true] at hv
    simp only [Term.eval]; rw [uses_eval h hv.1, uses_eval h hv.2]
  | .ternary _ x y z, hv => by
    simp only [usesOnly, Bool.and_eq_true] at hv
    simp only [Term.eval]; rw [uses_eval h hv.1.1, uses_eval h hv.1.2, uses_eval h hv.2]

/-- The lines that go to `q`. -/
def predsOf (q : Nat) : List Nat := match cutOf q with | some _ => predT q | none => [q - 1]

/-- A loop over the steps: the number that holds the task's count and where it does; its lines that wait for a stage, and the one that waits for a task; and the table. -/
structure Walk where
  L : Nat
  Lk : List (Nat × Nat)
  S : List Nat
  K : Nat
  T : List (Nat × Nat × Stand)

def standAt : List (Nat × Nat × Stand) → Nat → Option Stand
  | [], _ => none
  | (a, b, s) :: l, q => bif Nat.ble a q && Nat.blt q b then some s else standAt l q

namespace Walk
variable (A : Walk)
/-- The numbers known at line `p`, and the values tried for them. -/
def us (p : Nat) (vs : List Nat) : List Nat := bif within A.Lk p then A.L :: vs else vs
def σ (x : Nat) : Nat → Nat := fun u => bif Nat.beq u A.L then 2048 else x
/-- Whether the branch at `p` can go to `q` with these values. -/
def may (p q : Nat) (vs : List Nat) (x : Nat) : Bool := match line p with
  | (some (r, true), .bra u) => (match look (bankAt p) r with
    | some t => !usesOnly (A.us p vs) t || Nat.beq u (p + 1) || (Nat.beq (t.eval (A.σ x)) 0 != Nat.beq q u)
    | none => true)
  | _ => true
/-- What a number is on coming to `q`. -/
def new (p q : Nat) (vs : List Nat) (x v : Nat) : Option Nat := bif ownBy q v then (match (edge p q).find? fun y => Nat.beq y.1 v with
    | some (_, some t) => bif usesOnly (A.us p vs) t && t.avoids (ans p 0) (ans p 8) then some (t.eval (A.σ x)) else none
    | _ => none) else bif vs.any (Nat.beq v) && !Nat.beq v A.L then some x else none
def fits (p q : Nat) (vs : List Nat) (x J : Nat) : Bool := !A.may p q vs x || match standAt A.T q with
  | some (.is J') => Nat.beq (J' + bif Nat.beq p A.K then 16 else 0) (J + bif A.S.any (Nat.beq p) then 1 else 0)
  | some (.by_ vs' R d) => Nat.blt 0 vs'.length && R.any fun y => vs'.all (fun v => Nat.ble 100000 v && (match A.new p q vs x v with | some z => Nat.beq z y | none => false)) && Nat.beq (y + d + bif Nat.beq p A.K then 16 else 0) (J + bif A.S.any (Nat.beq p) then 1 else 0)
  | _ => false
def lineOk (q : Nat) : Bool := match standAt A.T q with
  | none => true
  | some s => bif Nat.beq q 0 then (match s with | .is 16 => true | _ => false) else (predsOf q).all fun p => match standAt A.T p with
    | some (.is J) => A.fits p q [] 0 J
    | some (.by_ vs R d) => !vs.any (Nat.beq A.L) && R.all fun x => A.fits p q vs x (x + d)
    | some .dead => true
    | none => false
def ok : Bool := A.T.all fun (a, b, _) => (List.range (b - a)).all fun j => A.lineOk (a + j)
end Walk

theorem stand_in {l : List (Nat × Nat × Stand)} {q : Nat} {s : Stand} (h : standAt l q = some s) : ∃ x ∈ l, x.1 ≤ q ∧ q < x.2.1 := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b, s'⟩ := x
    simp only [standAt, Bool.cond_eq_ite] at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
      exact ⟨_, .head _, h1⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, .tail _ h1, h2⟩
theorem Walk.ok_line {A : Walk} (h : A.ok = true) {q : Nat} {s : Stand} (hs : standAt A.T q = some s) : A.lineOk q = true := by
  obtain ⟨⟨a, b, s'⟩, h1, h2, h3⟩ := stand_in hs
  have := List.all_eq_true.1 (List.all_eq_true.1 h _ h1) (q - a) (List.mem_range.2 (show q - a < b - a by simp only at h2 h3; omega))
  rwa [show a + (q - a) = q by simp only at h2; omega] at this

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

/-- **The table holds.** -/
theorem Way.walk (T : Way e rs z st ρ) {A : Walk} (ok : A.ok = true) {I : Nat} (hI : I ≤ rs.length) (hL : ∀ i ≤ I, within A.Lk (st i).pc = true → ρ i A.L = 2048) :
    ∀ {i}, i ≤ I → (st i).pc < len → ∀ {s}, standAt A.T (st i).pc = some s → ∃ J, s.Holds (ρ i) J ∧ cntL A.S st i + 16 = 16 * cnt st A.K i + J := by
  intro i
  induction i with
  | zero =>
    intro _ _ s hs
    have h := A.ok_line ok hs
    unfold Walk.lineOk at h
    rw [T.pc0] at hs
    rw [T.pc0, hs] at h
    simp only [Nat.beq_refl, Bool.cond_true] at h
    split at h
    · exact ⟨16, rfl, rfl⟩
    · cases h
  | succ i ih =>
    intro hi hl s hs
    have hiI : i ≤ I := Nat.le_of_succ_le hi
    have hi : i < rs.length := Nat.lt_of_lt_of_le hi hI
    have h := A.ok_line ok hs
    obtain ⟨h0, hpr⟩ := T.came hi hl
    unfold Walk.lineOk at h
    rw [hs, show Nat.beq (st (i + 1)).pc 0 = false by rw [beq_dec]; exact decide_eq_false (by omega)] at h
    simp only [Bool.cond_false] at h
    have h1 := List.all_eq_true.1 h _ hpr
    -- what a step does, once the values before are known
    have key : ∀ vs x J, (∀ u ∈ vs, ρ i u = x) → A.L ∉ vs → cntL A.S st i + 16 = 16 * cnt st A.K i + J → A.fits (st i).pc (st (i + 1)).pc vs x J = true → ∃ J, s.Holds (ρ (i + 1)) J ∧ cntL A.S st (i + 1) + 16 = 16 * cnt st A.K (i + 1) + J := by
      intro vs x J hx hLv hc hf
      have hus : ∀ u ∈ A.us (st i).pc vs, ρ i u = A.σ x u := fun u hu => by
        unfold Walk.us at hu
        have hv : u ∈ vs → ρ i u = A.σ x u := fun h => by
          have : u ≠ A.L := fun e => hLv (e ▸ h)
          simp only [Walk.σ, beq_dec, this, decide_false, Bool.cond_false]; exact hx u h
        cases hk : within A.Lk (st i).pc with
        | true =>
          rw [hk, Bool.cond_true] at hu
          rcases List.mem_cons.1 hu with rfl | hu
          · simp only [Walk.σ, Nat.beq_refl, Bool.cond_true]; exact hL i hiI hk
          · exact hv hu
        | false => rw [hk, Bool.cond_false] at hu; exact hv hu
      have hm : A.may (st i).pc (st (i + 1)).pc vs x = true := by
        unfold Walk.may
        split
        · rename_i r u hln
          split
          · rename_i t ht
            by_cases ho : usesOnly (A.us (st i).pc vs) t = true
            swap
            · simp [ho]
            by_cases hu : u = (st i).pc + 1
            · simp [hu]
            have N := T.nx hi
            obtain ⟨v, b1, b2, -⟩ := N.branch hln
            have b3 := N.on.2 ht
            rw [b1] at b3
            have b4 : v = t.eval (A.σ x) := by rw [← uses_eval hus ho]; exact Option.some.inj b3
            rw [← b4, b2]
            by_cases hv : v = 0
            · subst hv; simp [beq_dec, Ne.symm hu]
            · simp [beq_dec, hv]
          · rfl
        · rfl
      unfold Walk.fits at hf
      rw [hm, Bool.not_true, Bool.false_or, hs] at hf
      have cS : cntL A.S st (i + 1) = cntL A.S st i + bif A.S.any (Nat.beq (st i).pc) then 1 else 0 := by
        simp only [cntL]
        by_cases hS : (st i).pc ∈ A.S
        · rw [ite_eq_left hS, List.any_eq_true.2 ⟨_, hS, Nat.beq_refl _⟩]; rfl
        · rw [ite_eq_right hS, show A.S.any (Nat.beq (st i).pc) = false from Bool.eq_false_iff.2 fun h => by
            obtain ⟨u, h1, h2⟩ := List.any_eq_true.1 h; rw [Nat.beq_eq] at h2; exact hS (h2 ▸ h1)]; rfl
      have cK : 16 * cnt st A.K (i + 1) = 16 * cnt st A.K i + bif Nat.beq (st i).pc A.K then 16 else 0 := by
        simp only [cnt, beq_dec]
        by_cases hK : (st i).pc = A.K <;> simp [hK]; omega
      cases s with
      | dead => cases hf
      | is J' =>
        simp only [Nat.beq_eq] at hf
        exact ⟨J', rfl, by rw [cS, cK]; omega⟩
      | by_ vs' R d =>
        simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hf
        obtain ⟨y, hy, hf⟩ := List.any_eq_true.1 hf.2
        rw [Bool.and_eq_true, Nat.beq_eq] at hf
        refine ⟨y + d, ⟨y, hy, fun v hv => ?_, rfl⟩, by rw [cS, cK]; omega⟩
        have h2 := List.all_eq_true.1 hf.1 v hv
        rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
        obtain ⟨hv5, h2⟩ := h2
        split at h2
        swap
        · cases h2
        rename_i w hw
        rw [Nat.beq_eq] at h2; subst h2
        unfold Walk.new at hw
        cases ho : ownBy (st (i + 1)).pc v with
        | true =>
          rw [ho, Bool.cond_true] at hw
          split at hw
          · rename_i v' t hf'
            have h3 := List.find?_some hf'
            simp only [Nat.beq_eq] at h3; subst h3
            rw [Bool.cond_eq_ite] at hw
            split at hw
            swap
            · cases hw
            rename_i hc'
            rw [Bool.and_eq_true] at hc'
            rw [T.enters hi (List.mem_of_find?_eq_some hf'), ← Option.some.inj hw, ← uses_eval hus hc'.1]
            exact eval_avoids (lo := ans (st i).pc 0) (hi := ans (st i).pc 8) (fun u hu => by simp only [bump]; rw [ite_eq_right (by omega)]) t hc'.2
          · cases hw
        | false =>
          rw [ho, Bool.cond_false, Bool.cond_eq_ite] at hw
          split at hw
          swap
          · cases hw
          rename_i hc'
          rw [Bool.and_eq_true] at hc'
          obtain ⟨u, h3, h4⟩ := List.any_eq_true.1 hc'.1
          rw [Nat.beq_eq] at h4; subst h4
          rw [T.keep hi (by have := T.pc_lt hi; unfold ans; unfold len at this; omega) (by simp [ho]), hx _ h3]; exact Option.some.inj hw
    split at h1
    · rename_i J hJ
      obtain ⟨J', h2, h3⟩ := ih hiI (T.pc_lt hi) hJ
      obtain rfl : J' = J := h2
      exact key [] 0 J' (by simp) (by simp) h3 h1
    · rename_i vs R d hJ
      obtain ⟨J', ⟨x, h2, h4, rfl⟩, h3⟩ := ih hiI (T.pc_lt hi) hJ
      rw [Bool.and_eq_true] at h1
      refine key vs x _ h4 (fun h => ?_) h3 (List.all_eq_true.1 h1.2 x h2)
      rw [List.any_eq_true.2 ⟨_, h, Nat.beq_refl _⟩] at h1; exact absurd h1.1 (by decide)
    · rename_i hJ
      obtain ⟨J', h2, -⟩ := ih hiI (T.pc_lt hi) hJ; exact h2.elim
    · cases h1

def fours : List Nat := [0, 4, 8, 12]
def zeroZ (l : List (Nat × Nat)) : List (Nat × Nat × Stand) := l.map fun (a, b) => (a, b, .is 16)

/-- The tokens' loader, up to its end. -/
def laT : Walk := ⟨11143, [(1384, 1555)], [1500, 5879, 5889, 5899, 5909, 5919], 1377, zeroZ [(0, 248), (1170, 1174), (1367, 1378)] ++ [(1378, 1472, .is 0), (1472, 1501, .by_ [123809] (List.range 16) 0), (1501, 1534, .by_ [123809] (List.range 16) 1), (1534, 1555, .is 16), (5873, 5880, .is 0), (5880, 5890, .is 1), (5890, 5900, .is 2), (5900, 5910, .is 3), (5910, 5920, .is 4), (5920, 5923, .is 5)]⟩
def lbT : Walk := ⟨13613, [(1555, 1681), (1693, 1917)], [1759, 1798, 1838, 1878], 1686, zeroZ [(0, 248), (1170, 1176), (1177, 1184), (1555, 1558), (1681, 1687)] ++ [(1558, 1681, .dead), (1687, 1753, .is 0), (1753, 1760, .by_ [128418, 128417] fours 0), (1760, 1799, .by_ [128418, 128417] fours 1), (1799, 1839, .by_ [128418, 128417] fours 2), (1839, 1879, .by_ [128418, 128417] fours 3), (1879, 1916, .by_ [128418, 128417] fours 4), (1916, 1917, .by_ [128418, 128417] [0, 4, 8] 4)]⟩
def twos : List Nat := [0, 2, 4, 6, 8, 10, 12, 14]
def mmT : Walk := ⟨16700, [(1941, 2061), (2077, 2331)], [2135, 2234], 2066, zeroZ [(0, 248), (1170, 1172), (1184, 1186), (1921, 1923), (1928, 1946), (2061, 2067)] ++ [(1946, 2061, .dead), (2067, 2130, .is 0), (2130, 2136, .by_ [132001, 132002] twos 0), (2136, 2211, .by_ [132001, 132002] twos 1), (2212, 2222, .dead), (2211, 2235, .by_ [132001, 132002] twos 1), (2235, 2309, .by_ [132001, 132002] twos 2), (2309, 2319, .by_ [132001, 132002] [14] 2), (2319, 2330, .by_ [132001, 132002] twos 2), (2330, 2331, .by_ [132001, 132002] [0, 2, 4, 6, 8, 10, 12] 2), (2331, 2344, .is 0)]⟩
def reT : Walk := ⟨19724, [(2348, 2439), (2455, 2580)], [2473, 2500, 2527, 2554], 2444, zeroZ [(0, 248), (1170, 1172), (1184, 1186), (1921, 1928), (2348, 2351), (2439, 2445)] ++ [(2351, 2439, .dead), (2445, 2468, .is 0), (2468, 2474, .by_ [135840] fours 0), (2474, 2501, .by_ [135840] fours 1), (2501, 2528, .by_ [135840] fours 2), (2528, 2555, .by_ [135840] fours 3), (2555, 2579, .by_ [135840] fours 4), (2579, 2580, .by_ [135840] [0, 4, 8] 4)]⟩
theorem laT_ok : laT.ok = true := by decide +kernel
theorem lbT_ok : lbT.ok = true := by decide +kernel
theorem mmT_ok : mmT.ok = true := by decide +kernel
theorem reT_ok : reT.ok = true := by decide +kernel

/-! ## A task's count is 2,048 -/

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem edges2678c : (138402, some (Term.lit 2048)) ∈ edge 1366 2678 ∧ (138402, some (Term.var 21523)) ∈ edge 2677 2678 := by decide +kernel

/-- A loop's lines for its task: the load of the kind, the load that ends with the count, where the count is there (word `x + j`), the branch away for kind 0 and its number, and the first line past it, from which the loop's region is reached only. -/
def loads7 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Walk) := [(1379, 1380, 4, 3, 1382, 1060, 1383, laT), (1688, 1689, 6, 1, 1691, 1301, 1692, lbT), (2068, 2075, 7, 0, 2070, 1592, 2076, mmT), (2446, 2453, 7, 0, 2448, 1879, 2454, reT)]
theorem loads7_ok : (loads7.all fun (p0, p1, x, j, b, r, H, A) => domOk H A.Lk && !within A.Lk H && Nat.beq A.L (ans p1 j) && Nat.ble (headOf H) p0 && Nat.blt p0 p1 && Nat.blt p1 H && Nat.blt p0 b && Nat.blt b H && Nat.blt H len && Nat.blt j 4 && Nat.beq (x + j) 7 &&
    (infos.any fun y => Nat.beq y.1 p0 && Nat.beq y.2.1 0 && Nat.ble 1 y.2.2.1) && (infos.any fun y => Nat.beq y.1 p1 && Nat.beq y.2.1 x && Nat.ble (j + 1) y.2.2.1) && ((Instr.dsts (line p0).2)[0]?).isSome && ((Instr.dsts (line p1).2)[j]?).isSome &&
    (match line b with | (some (r', true), .bra _) => Nat.beq r r' | _ => false) && ((look (bankAt b) r).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans p0 0)) (.lit 0))) && [laL, lbL, mmL, reL, epL].all fun L => !(Nat.ble p0 L.K && Nat.blt L.K p1)) = true := by decide +kernel

namespace World
/-- A task that is one has the count 2,048. -/
theorem kind_count {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 138404 = 0 ∨ W.ρ t i 138402 = 2048 := by
  intro i
  induction i with
  | zero => intro _ _; exact .inl (zero_at W t (by decide))
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hq : W.pc t (j + 1) = 2678
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      obtain ⟨p, -, -, a3, -, -⟩ := edges2678
      obtain ⟨b1, b2⟩ := edges2678c
      rw [p] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h | h | h
      · exact .inr (edge_far W hj h hq rfl b1 rfl)
      · exact .inl (edge_far W hj h hq rfl a3 rfl)
      · have e : W.ρ t (j + 1) 138402 = W.ρ t (j + 1) 21523 := by
          rw [(W.way t).enters' hj h hq rfl b2, ans_is W hj (by decide) (by rw [h]; decide), h]
          rfl
        have := spin_regs hj hpj (fun h1 h2 h3 => W.clean hpj h1 h2 h3) h (1039, 2048) (by simp)
        refine .inr ?_
        rw [e, ans_is W hj (by decide) (by rw [h]; decide), h]
        change ((W.st t (j + 1)).regs 1039).getD 0 = 2048
        rw [this]; rfl
    · have k1 : W.ρ t (j + 1) 138404 = W.ρ t j 138404 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      have k2 : W.ρ t (j + 1) 138402 = W.ρ t j 138402 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      rw [k1, k2]; exact ih hj.le hpj

/-- **Where a loop uses its task's count, it is 2,048.** -/
theorem count_known {p0 p1 x j b r H : Nat} {A : Walk} (hx : (p0, p1, x, j, b, r, H, A) ∈ loads7) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : within A.Lk (W.pc t i) = true) : W.ρ t i A.L = 2048 := by
  have T := W.way t
  have h' := List.all_eq_true.1 loads7_ok _ hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩, a16⟩, a17⟩, a18⟩ := h'
  have hpl : W.pc t i < len := by
    by_contra hc
    have : W.pc t i = len := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact absurd (T.pc0) (by change W.pc t 0 ≠ 0; intro h1; rw [h1] at hc; exact hc (by decide))
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        rcases T.goes (i := m) (by omega) with h1 | ⟨h1, -⟩
        · exact h1
        · exact absurd ((T.nx (by omega : m < _)).on.1.next h1).2.1 hc
    rw [this] at h
    have : ∀ y ∈ loads7, within y.2.2.2.2.2.2.2.Lk len = false := by decide
    rw [this _ hx] at h; cases h
  obtain ⟨J, hJ, hJH, hin⟩ := T.since_dom a1 hi h hpl
  have hJH : W.pc t J = H := hJH
  have hJl : J < (W.runs t).length := by omega
  have hold := T.hold_ans (K := p1) (k := j) (i := J) (j := i) (by omega) (by omega) hJ.le hi (fun m h1 h2 => by
    rcases Nat.lt_or_ge J m with h3 | h3
    · intro h4
      have := hin m h3 h2.le
      rw [h4] at this
      -- the load is not in the region
      have key : ∀ y ∈ loads7, within y.2.2.2.2.2.2.2.Lk y.2.1 = false := by decide
      rw [key _ hx] at this; cases this
    · obtain rfl : m = J := by omega
      rw [show (W.st t m).pc = H from hJH]; omega)
  rw [a3, hold]
  -- the kind and the count are of one task
  obtain ⟨m1, q1, b1, b2⟩ := infos_get a12
  obtain ⟨⟨p', x', m2, q2⟩, b3, b4⟩ := List.any_eq_true.1 a13
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at b4
  obtain ⟨⟨b5, b6⟩, b4⟩ := b4
  have b5 := b5.symm; have b6 := b6.symm
  subst b5 b6
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hJl hJH a4 (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := ans_seen W hJl hJH (q := p1) (by omega) a6
  have hpJ : W.Past t J := hp.mono hJ.le
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 a14
  obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.1 a15
  obtain ⟨n, y, u, iu, f1, f2, f3⟩ := read_task b1 c1 (hpJ _ c2) (hpJ.mono c2.le) c3 b2 hd0 (by decide)
  obtain ⟨n', y', u', iu', g1, g2, g3⟩ := read_task b3 e1 (hpJ _ e2) (hpJ.mono e2.le) e3 (j := j) (by omega) hd1 (by omega)
  have hrnd : rnd W t (J - (H - p1)) = rnd W t (J - (H - p0)) := by
    refine cnt_same (by omega) fun m g1 g2 => ?_
    obtain ⟨-, k2⟩ := T.stretch hJl.le hJH a9
    have k3 := k2 (J - m) (by omega)
    rw [show J - (J - m) = m by omega] at k3
    have := lp_ok t (fun L => L ∈ [laL, lbL, mmL, reL, epL]) (by simp)
    have := List.all_eq_true.1 a18 _ this
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at this
    rw [k3]; omega
  obtain rfl : n = n' := by omega
  obtain ⟨rfl, rfl⟩ := told_one f3 g3
  have v0 : W.ρ t J (ans p0 0) = y := by rw [c4 0 (by decide), hd0, Option.bind_some, f2]; rfl
  have v1 : W.ρ t J (ans p1 j) = y' := by rw [e4 j (by omega), hd1, Option.bind_some, g2]; rfl
  rw [v1]
  -- the kind is not 0
  have hy : y % 2 ^ 32 ≠ 0 := by
    split at a16
    swap
    · cases a16
    rename_i r' u0 hb
    rw [Nat.beq_eq] at a16; subst a16
    obtain ⟨tq, h1, h2⟩ := (Option.any_eq_true _ _).1 a17
    have h2 := sameT_eq h2; subst h2
    have := T.passed1 (q := b) hJl.le hJH a9 (by omega) a8 hb h1 (by simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    simp only [Term.eval, op_eq] at this
    rw [show W.ρ t J (ans p0 0) = y from v0] at this
    intro h0
    rw [ite_eq_left (h0.trans (Nat.zero_mod _).symm)] at this; cases this
  obtain ⟨h1, h2, -, -, -, -, h3⟩ := f3
  obtain ⟨-, -, -, -, -, -, h4⟩ := g3
  rcases h3 with ⟨h3, tm, h5, h6⟩ | ⟨-, h5⟩
  swap
  · rw [h5] at hy; exact absurd rfl hy
  obtain rfl : tm = .var 138404 := (Option.some.inj h5).symm
  rcases h4 with ⟨-, tm, h7, h8⟩ | ⟨h4, -⟩
  swap
  · rw [h3] at h4; cases h4
  rw [a11] at h7
  obtain rfl : tm = .var 138402 := (Option.some.inj h7).symm
  simp only [Term.eval] at h6 h8
  rcases kind_count iu h1.le h2 with h | h
  · rw [h6, h] at hy; exact absurd rfl hy
  · rw [h8, h]; exact Nat.mod_eq_of_lt (by decide)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.count_known
