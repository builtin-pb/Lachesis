import Kernels.MegaMoeEightGpus.BarT
import Kernels.MegaMoeEightGpus.Count

/-!
# How far a thread is in its round

A task of the first matrix has 56 steps, one of the second 24. A loop over them counts in a number of its own; with that number and with the task's count of columns known, 128 a step, each of the loops' branches is decided, so a table of the lines says how the steps waited for stand to the rounds. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- What a thread at a line knows of its round's steps: that all of all rounds begun are over; that `J` of the round's are; that as many are as the numbers `vs` say, one of `R` for a round of so many steps, and `d` more; or that no thread comes to the line. -/
inductive Stand
  | over
  | at_ (J : Nat)
  | by_ (vs : List Nat) (R : Nat → List Nat) (d : Nat)
  | dead

/-- How many steps the rounds before round `n` have, with `N m` steps in round `m`. -/
def stepsTo (N : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => stepsTo N n + N n

/-- What an entry says where `r` rounds are begun and `g` steps have been waited for. -/
def Stand.Holds (N : Nat → Nat) (ρ : Valuation) (r g : Nat) : Stand → Prop
  | over => g = stepsTo N r
  | at_ J => ∃ n, r = n + 1 ∧ g = stepsTo N n + J
  | by_ vs R d => ∃ n x, r = n + 1 ∧ x ∈ R (N n) ∧ (∀ v ∈ vs, ρ v = x) ∧ g = stepsTo N n + (x + d)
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
/-- The numbers known at line `p`, and the values tried for them in a round of `M` steps. -/
def us (p : Nat) (vs : List Nat) : List Nat := bif within A.Lk p then A.L :: vs else vs
def σ (M x : Nat) : Nat → Nat := fun u => bif Nat.beq u A.L then 128 * M else x
/-- Whether the branch at `p` can go to `q` with these values. -/
def may (p q : Nat) (vs : List Nat) (M x : Nat) : Bool := match line p with
  | (some (r, true), .bra u) => (match look (bankAt p) r with
    | some t => !usesOnly (A.us p vs) t || Nat.beq u (p + 1) || (Nat.beq (t.eval (A.σ M x)) 0 != Nat.beq q u)
    | none => true)
  | _ => true
/-- What a number is on coming to `q`. -/
def new (p q : Nat) (vs : List Nat) (M x v : Nat) : Option Nat := bif ownBy q v then (match (edge p q).find? fun y => Nat.beq y.1 v with
    | some (_, some t) => bif usesOnly (A.us p vs) t && t.avoids (ans p 0) (ans p 8) then some (t.eval (A.σ M x)) else none
    | _ => none) else bif vs.any (Nat.beq v) && !Nat.beq v A.L then some x else none
/-- An entry of a round of `M` steps from `J` steps of it, or from the end of a round. -/
def meets (p q : Nat) (vs : List Nat) (M x : Nat) (o : Option Nat) : Stand → Bool
  | .over => (match o with | none => true | some J => Nat.beq J M)
  | .at_ J' => (match o with | none => false | some J => Nat.beq J' J)
  | .by_ vs' R d => (match o with | none => false | some J => match vs'.head?.bind (A.new p q vs M x) with
    | some y => (R M).any (Nat.beq y) && vs'.all (fun v => Nat.ble 100000 v && (match A.new p q vs M x v with | some z => Nat.beq z y | none => false)) && Nat.beq (y + d) J
    | none => false)
  | .dead => false
def fits (p q : Nat) (vs : List Nat) (M x : Nat) (o : Option Nat) : Bool := !A.may p q vs M x || match standAt A.T q with
  | some s => bif Nat.beq p A.K then (match o, s with | none, .at_ J => Nat.beq J 0 && !A.S.any (Nat.beq p) | _, _ => false)
    else bif A.S.any (Nat.beq p) then (match o with | some J => A.meets p q vs M x (some (J + 1)) s | none => false) else A.meets p q vs M x o s
  | none => false
def lineOk (q : Nat) : Bool := match standAt A.T q with
  | none => true
  | some s => bif Nat.beq q 0 then (match s with | .over => true | _ => false) else (predsOf q).all fun p => match standAt A.T p with
    | some .over => [56, 24].all fun M => A.fits p q [] M 0 none
    | some (.at_ J) => [56, 24].all fun M => A.fits p q [] M 0 (some J)
    | some (.by_ vs R d) => !vs.any (Nat.beq A.L) && [56, 24].all fun M => (R M).all fun x => A.fits p q vs M x (some (x + d))
    | some .dead => true
    | none => false
def ok : Bool := Nat.blt A.K tlen && A.S.all (Nat.blt · tlen) && A.T.all fun (a, b, _) => (List.range (b - a)).all fun j => A.lineOk (a + j)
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
  unfold Walk.ok at h
  rw [Bool.and_eq_true] at h
  have := List.all_eq_true.1 (List.all_eq_true.1 h.2 _ h1) (q - a) (List.mem_range.2 (show q - a < b - a by simp only at h2 h3; omega))
  rwa [show a + (q - a) = q by simp only at h2; omega] at this

theorem any_beq {l : List Nat} {p : Nat} : l.any (Nat.beq p) = decide (p ∈ l) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨u, h1, h2⟩ => by rw [Nat.beq_eq] at h2; exact h2 ▸ h1, fun h => ⟨p, h, Nat.beq_refl p⟩⟩

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

theorem Way.cntL_skip (T : Way e rs z st ρ) {S : List Nat} (hS : ∀ K ∈ S, K < tlen) {i : Nat} (h : i ≤ skip e) (hi : i ≤ rs.length) : cntL S st i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [cntL]
    rw [ih (by omega) (by omega), ite_eq_right fun h1 => by have := (T.before (i := i) (by omega) (by omega)).1; have := hS _ h1; unfold tlen at this; omega]

/-- **The table holds**: `N n` is how many steps round `n` has. -/
theorem Way.walk (T : Way e rs z st ρ) {A : Walk} (ok : A.ok = true) {N : Nat → Nat} (hN : ∀ n, N n = 56 ∨ N n = 24) {I : Nat} (hI : I ≤ rs.length)
    (hL : ∀ i ≤ I, within A.Lk (st i).pc = true → ∃ n, cnt st A.K i = n + 1 ∧ ρ i A.L = 128 * N n) :
    ∀ {i}, i ≤ I → (st i).pc < tlen → ∀ {s}, standAt A.T (st i).pc = some s → s.Holds N (ρ i) (cnt st A.K i) (cntL A.S st i) := by
  have ok' := ok
  unfold Walk.ok at ok'
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq, List.all_eq_true] at ok'
  obtain ⟨⟨hKt, hSt⟩, -⟩ := ok'
  intro i
  induction i with
  | zero =>
    intro hi0 hl s hs
    have hsk := T.skip_le (by omega) hl
    have h := A.ok_line ok hs
    have h0 := T.at_skip (by omega)
    rw [show skip e = 0 by omega] at h0
    unfold Walk.lineOk at h
    rw [hs, h0] at h
    simp only [Nat.beq_refl, Bool.cond_true] at h
    split at h
    · rfl
    · cases h
  | succ i ih =>
    intro hi hl s hs
    have hiI : i ≤ I := Nat.le_of_succ_le hi
    have hi : i < rs.length := Nat.lt_of_lt_of_le hi hI
    have h := A.ok_line ok hs
    unfold Walk.lineOk at h
    rw [hs] at h
    by_cases h0 : (st (i + 1)).pc = 0
    · rw [h0] at h
      simp only [Nat.beq_refl, Bool.cond_true] at h
      have hsk : i + 1 ≤ skip e := by
        by_contra hc
        have hl' := T.lt_text (i := i) (by omega) hi
        rcases T.goes hi with h1 | ⟨h1, -⟩
        · have := T.code.cases; omega
        · have := predT_ok hl' h1 (by rw [h0]; rfl)
          rw [h0, show predT 0 = [] by decide +kernel] at this; cases this
      split at h
      · change cntL A.S st (i + 1) = stepsTo N (cnt st A.K (i + 1))
        rw [T.cntL_skip hSt hsk (by omega), T.cnt_skip hKt hsk (by omega)]; rfl
      · cases h
    obtain ⟨hsk, hpr⟩ := T.came hi hl h0
    have hlp := T.lt_text hsk hi
    simp only [show Nat.beq (st (i + 1)).pc 0 = false by rw [beq_dec]; exact decide_eq_false h0, Bool.cond_false] at h
    have h1 := List.all_eq_true.1 h _ hpr
    have cS : cntL A.S st (i + 1) = cntL A.S st i + bif A.S.any (Nat.beq (st i).pc) then 1 else 0 := by
      rw [any_beq]; simp only [cntL]; by_cases hS : (st i).pc ∈ A.S <;> simp [hS]
    have cK : cnt st A.K (i + 1) = cnt st A.K i + bif Nat.beq (st i).pc A.K then 1 else 0 := by
      simp only [cnt, beq_dec]; by_cases hK : (st i).pc = A.K <;> simp [hK]
    -- what a step does, once the values before are known
    have key : ∀ vs M x (o : Option Nat), (∀ u ∈ vs, ρ i u = x) → A.L ∉ vs →
        (match o with | none => cntL A.S st i = stepsTo N (cnt st A.K i) ∧ ∀ n, cnt st A.K i = n + 1 → N n = M | some J => ∃ n, cnt st A.K i = n + 1 ∧ N n = M ∧ cntL A.S st i = stepsTo N n + J) →
        A.fits (st i).pc (st (i + 1)).pc vs M x o = true → s.Holds N (ρ (i + 1)) (cnt st A.K (i + 1)) (cntL A.S st (i + 1)) := by
      intro vs M x o hx hLv hc hf
      have hus : ∀ u ∈ A.us (st i).pc vs, ρ i u = A.σ M x u := fun u hu => by
        unfold Walk.us at hu
        have hv : u ∈ vs → ρ i u = A.σ M x u := fun h => by
          have : u ≠ A.L := fun e => hLv (e ▸ h)
          simp only [Walk.σ, beq_dec, this, decide_false, Bool.cond_false]; exact hx u h
        cases hk : within A.Lk (st i).pc with
        | true =>
          rw [hk, Bool.cond_true] at hu
          rcases List.mem_cons.1 hu with rfl | hu
          · obtain ⟨n, h2, h3⟩ := hL i hiI hk
            simp only [Walk.σ, Nat.beq_refl, Bool.cond_true]
            rw [h3]; congr 1
            cases o with
            | none => exact hc.2 n h2
            | some J => obtain ⟨m, h4, h5, -⟩ := hc; rw [← h5, show n = m by omega]
          · exact hv hu
        | false => rw [hk, Bool.cond_false] at hu; exact hv hu
      have hm : A.may (st i).pc (st (i + 1)).pc vs M x = true := by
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
            have b4 : v = t.eval (A.σ M x) := by rw [← uses_eval hus ho]; exact Option.some.inj b3
            rw [← b4, b2]
            by_cases hv : v = 0
            · subst hv; simp [beq_dec, Ne.symm hu]
            · simp [beq_dec, hv]
          · rfl
        · rfl
      unfold Walk.fits at hf
      rw [hm, Bool.not_true, Bool.false_or, hs] at hf
      simp only at hf
      -- an entry that is not the start of a round
      have go : ∀ o', (match o' with | none => cntL A.S st (i + 1) = stepsTo N (cnt st A.K (i + 1)) | some J => ∃ n, cnt st A.K (i + 1) = n + 1 ∧ N n = M ∧ cntL A.S st (i + 1) = stepsTo N n + J) →
          A.meets (st i).pc (st (i + 1)).pc vs M x o' s = true → s.Holds N (ρ (i + 1)) (cnt st A.K (i + 1)) (cntL A.S st (i + 1)) := by
        intro o' hc' hf
        cases s with
        | dead => cases hf
        | over =>
          cases o' with
          | none => exact hc'
          | some J =>
            obtain ⟨n, h2, h3, h4⟩ := hc'
            simp only [Walk.meets, Nat.beq_eq] at hf
            change _ = _
            rw [h4, h2, hf, ← h3]; rfl
        | at_ J' =>
          cases o' with
          | none => cases hf
          | some J =>
            obtain ⟨n, h2, h3, h4⟩ := hc'
            simp only [Walk.meets, Nat.beq_eq] at hf
            exact ⟨n, h2, by rw [h4, hf]⟩
        | by_ vs' R d =>
          cases o' with
          | none => cases hf
          | some J =>
          obtain ⟨n, h2, h3, h4⟩ := hc'
          simp only [Walk.meets] at hf
          split at hf
          swap
          · cases hf
          rename_i y _
          rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, any_beq, decide_eq_true_eq] at hf
          obtain ⟨⟨hy, hf⟩, hf2⟩ := hf
          replace hf := And.intro hf hf2
          refine ⟨n, y, h2, h3 ▸ hy, fun v hv => ?_, by rw [h4, hf.2]⟩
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
      by_cases hK : (st i).pc = A.K
      · rw [hK] at hf
        simp only [Nat.beq_refl, Bool.cond_true] at hf
        split at hf
        · rename_i J
          rw [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hf
          refine ⟨cnt st A.K i, by rw [cK, hK]; simp, ?_⟩
          rw [cS, hK, hf.2, hc.1, hf.1]; rfl
        · cases hf
      · simp only [show Nat.beq (st i).pc A.K = false by rw [beq_dec]; exact decide_eq_false hK, Bool.cond_false] at hf cK
        cases hS : A.S.any (Nat.beq (st i).pc) with
        | true =>
          rw [hS, Bool.cond_true] at hf cS
          split at hf
          · rename_i J
            obtain ⟨n, h2, h3, h4⟩ := hc
            exact go (some (J + 1)) ⟨n, by rw [cK, h2], h3, by rw [cS, h4]; omega⟩ hf
          · cases hf
        | false =>
          rw [hS, Bool.cond_false] at hf cS
          refine go o ?_ hf
          cases o with
          | none => simp only; rw [cS, cK]; exact hc.1
          | some J => obtain ⟨n, h2, h3, h4⟩ := hc; exact ⟨n, by rw [cK, h2], h3, by rw [cS, h4]; omega⟩
    have mem : ∀ n, N n ∈ [56, 24] := fun n => by rcases hN n with h | h <;> rw [h] <;> simp
    split at h1
    · rename_i hJ
      have h2 : cntL A.S st i = _ := ih hiI hlp hJ
      cases hc : cnt st A.K i with
      | zero => exact key [] 56 0 none (by simp) (by simp) ⟨h2, fun n h => by omega⟩ (List.all_eq_true.1 h1 56 (by simp))
      | succ n => exact key [] (N n) 0 none (by simp) (by simp) ⟨h2, fun m h => by rw [show m = n by omega]⟩ (List.all_eq_true.1 h1 _ (mem n))
    · rename_i J hJ
      obtain ⟨n, h2, h3⟩ := ih hiI hlp hJ
      exact key [] (N n) 0 (some J) (by simp) (by simp) ⟨n, h2, rfl, h3⟩ (List.all_eq_true.1 h1 _ (mem n))
    · rename_i vs R d hJ
      obtain ⟨n, x, h2, h3, h4, h5⟩ := ih hiI hlp hJ
      rw [Bool.and_eq_true] at h1
      refine key vs (N n) x (some (x + d)) h4 (fun h => ?_) ⟨n, h2, rfl, h5⟩ (List.all_eq_true.1 (List.all_eq_true.1 h1.2 _ (mem n)) x h3)
      rw [any_beq, decide_eq_true h] at h1; exact absurd h1.1 (by decide)
    · rename_i hJ
      exact (ih hiI hlp hJ).elim
    · cases h1

/-- The numbers of steps over when a turn of `q` steps begins, where `r` steps are still to come. -/
def ups (q r M : Nat) : List Nat := (List.range ((M - r) / q + 1)).map (q * ·)
def overZ (l : List (Nat × Nat)) : List (Nat × Nat × Stand) := l.map fun (a, b) => (a, b, .over)

/-- The tokens' loader, up to its end; its last six waits are for the end. -/
def laT : Walk := ⟨9895, [(1289, 1450)], [1233, 1243, 1253, 1263, 1273, 1283, 1395], 1221, overZ [(0, 286), (1088, 1092), (1211, 1222)] ++ [(1222, 1227, .at_ 0), (1288, 1380, .at_ 0), (1380, 1396, .by_ [119969] (ups 1 1) 0), (1396, 1429, .by_ [119969] (ups 1 1) 1), (1429, 1450, .over),
  (1227, 1234, .at_ 0), (1234, 1244, .at_ 1), (1244, 1254, .at_ 2), (1254, 1264, .at_ 3), (1264, 1274, .at_ 4), (1274, 1284, .at_ 5), (1284, 1288, .at_ 6)]⟩
/-- The weights' loader. No thread comes to its lines for one to three steps left over, 1453 to 1630. -/
def lbT : Walk := ⟨13213, [(1450, 1631), (1643, 1952)], [1711, 1770, 1831, 1892], 1636, overZ [(0, 286), (1088, 1094), (1095, 1102), (1450, 1453), (1631, 1637)] ++ [(1453, 1631, .dead), (1637, 1705, .at_ 0), (1705, 1712, .by_ [125088, 125089] (ups 4 4) 0), (1712, 1771, .by_ [125088, 125089] (ups 4 4) 1),
  (1771, 1832, .by_ [125088, 125089] (ups 4 4) 2), (1832, 1893, .by_ [125088, 125089] (ups 4 4) 3), (1893, 1951, .by_ [125088, 125089] (ups 4 4) 4), (1951, 1952, .by_ [125088, 125089] (ups 4 8) 4)]⟩
/-- The matrix unit; the round's last commit, 2358 to 2364, is behind its last step. -/
def mmT : Walk := ⟨16964, [(1974, 2094), (2110, 2377)], [2181, 2280], 2099, overZ [(0, 286), (1088, 1090), (1102, 1104), (1952, 1954), (1959, 1979), (2094, 2100)] ++ [(1979, 2094, .dead), (2100, 2176, .at_ 0), (2176, 2182, .by_ [129440, 129441] (ups 2 2) 0), (2182, 2258, .by_ [129440, 129441] (ups 2 2) 1), (2258, 2268, .dead),
  (2268, 2281, .by_ [129440, 129441] (ups 2 2) 1), (2281, 2355, .by_ [129440, 129441] (ups 2 2) 2), (2355, 2365, .by_ [129440, 129441] (fun M => [M - 2]) 2), (2365, 2376, .by_ [129440, 129441] (ups 2 2) 2), (2376, 2377, .by_ [129440, 129441] (ups 2 4) 2), (2377, 2390, .at_ 0)]⟩
/-- The relay. -/
def reT : Walk := ⟨20092, [(2394, 2485), (2501, 2626)], [2519, 2546, 2573, 2600], 2490, overZ [(0, 286), (1088, 1090), (1102, 1104), (1952, 1959), (2394, 2397), (2485, 2491)] ++ [(2397, 2485, .dead), (2491, 2514, .at_ 0), (2514, 2520, .by_ [133280] (ups 4 4) 0), (2520, 2547, .by_ [133280] (ups 4 4) 1),
  (2547, 2574, .by_ [133280] (ups 4 4) 2), (2574, 2601, .by_ [133280] (ups 4 4) 3), (2601, 2625, .by_ [133280] (ups 4 4) 4), (2625, 2626, .by_ [133280] (ups 4 8) 4)]⟩
theorem laT_ok : laT.ok = true := by decide +kernel
theorem lbT_ok : lbT.ok = true := by decide +kernel
theorem mmT_ok : mmT.ok = true := by decide +kernel
theorem reT_ok : reT.ok = true := by decide +kernel

end Lachesis.MegaMoeEightGpus
