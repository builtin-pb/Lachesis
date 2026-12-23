import Proofs.Kit.Flow.Terms
import Std.Data.TreeMap.Lemmas

/-! # Initialized registers and symbolic evaluation of operands -/

namespace Lachesis.Flow

/-- A tree also supports execution by kernel reduction. Hash buckets
use the host word size, which the kernel leaves unspecified. -/
abbrev Bank := Std.TreeMap Nat Value

def Holds (ρ : Valuation) (b : Bank) (s : TState Nat) : Prop :=
  ∀ ⦃d v⦄, b[d]? = some v → ∃ n, s.regs d = some n ∧ Fits ρ v n

def read (reduce : Term → Term) (window : Nat) (b : Bank) : Src Nat → Option Value
  | .reg d => b[d]?
  | .imm n => some (some (.lit n))
  | .shared n => some (some (.lit (window + n)))
  | .disp d w k => b[d]?.map (fun v => disp reduce v w k)

def branch (b : Bank) : Guard Nat → Option Bool
  | none => some true
  | some (d, pos) => do
    let some (.lit n) ← b[d]? | none
    return (n != 0) == pos

def parts (reduce : Term → Term) (b : Bank) (w : Nat) (v : Value) (ds : List Nat) : Bank :=
  ds.zipIdx.foldl (fun b (d, i) => b.insert d (part reduce v (i*w) w)) b

/-- A multi-output instruction, such as a vector load. -/
def write (b : Bank) (ds : List Nat) (vs : List Value) : Bank :=
  (ds.zip vs).foldl (fun b (d, v) => b.insert d v) b

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Bank} {s s' : TState Nat}
  {reduce : Term → Term} {v : Value} {n : Nat} {xs : List Value}

theorem Holds.change (h : Holds ρ b s) (he : s'.regs = s.regs) : Holds ρ b s' := by
  unfold Holds at *
  rwa [he]

theorem Holds.adv (h : Holds ρ b s) : Holds ρ b s.adv := h

theorem Holds.set (h : Holds ρ b s) (hf : Fits ρ v n) (d : Nat) :
    Holds ρ (b.insert d v) (s.set d n) := by
  intro d' v' hd
  simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hd
  by_cases he : d = d'
  · subst d'
    simp only [ite_true, Option.some.injEq] at hd
    subst v'
    exact ⟨n, by simp [TState.set], hf⟩
  · rw [ite_eq_right he] at hd
    simpa only [TState.set, ite_eq_right (Ne.symm he)] using h hd

theorem Holds.read (h : Holds ρ b s) (hs : Sound ρ reduce) {x : Src Nat}
    (hr : read reduce e.window b x = some v) : ∃ n, s.val e x = some n ∧ Fits ρ v n := by
  cases x with
  | reg d => exact h hr
  | imm n => cases hr; exact ⟨n, rfl, fits_term.mpr rfl⟩
  | shared n => cases hr; exact ⟨e.window + n, rfl, fits_term.mpr rfl⟩
  | disp d w k =>
    obtain ⟨r, hb, rfl⟩ := Option.map_eq_some_iff.mp (show b[d]?.map (fun v => disp reduce v w k) = some v from hr)
    obtain ⟨n, hn, hv⟩ := h hb
    exact ⟨_, by simp [TState.val, hn], disp_fits hs hv _ _⟩

theorem Holds.reads (h : Holds ρ b s) (hs : Sound ρ reduce) {srcs : List (Src Nat)}
    (hr : srcs.mapM (Flow.read reduce e.window b) = some xs) :
    ∃ ns, srcs.mapM (s.val e) = some ns ∧ List.Forall₂ (Fits ρ) xs ns := by
  induction srcs generalizing xs with
  | nil => cases hr; exact ⟨[], rfl, .nil⟩
  | cons x srcs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨v, hv, vs, hvs, rfl⟩ := hr
    obtain ⟨n, hn, hvn⟩ := h.read (e := e) hs hv
    obtain ⟨ns, hns, hf⟩ := ih hvs
    exact ⟨n :: ns, by simp [hn, hns], .cons hvn hf⟩

theorem Holds.branch (h : Holds ρ b s) (e : Env Nat L) {g : Guard Nat} {a : Bool}
    (hg : branch b g = some a) : g.eval e s = some a := by
  rcases g with _ | ⟨d, pos⟩
  · exact hg
  simp only [Flow.branch, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨_ | t, hd, ha⟩ := hg
  · contradiction
  cases t <;> try contradiction
  obtain ⟨n, hn, hf⟩ := h hd
  rw [fits_term, Term.eval] at hf
  subst n
  simpa only [Guard.eval, TState.val, hn, Option.map_some, Option.pure_def] using ha

theorem Holds.parts (h : Holds ρ b s) (hs : Sound ρ reduce) (hf : Fits ρ v n) (ds : List Nat) (w : Nat) :
    Holds ρ (parts reduce b w v ds)
      (ds.zipIdx.foldl (fun t (d, i) => t.set d (n / 2 ^ (i * w) % 2 ^ w)) s) := by
  unfold Flow.parts
  induction ds.zipIdx generalizing b s with
  | nil => exact h
  | cons a _ ih => exact ih (h.set (part_fits hs hf (a.2*w) w) a.1)

theorem Holds.write (h : Holds ρ b s) {cs : List (Val × Nat)} (ds : List Nat)
    (hf : List.Forall₂ (Fits ρ) xs (cs.map Prod.snd)) :
    Holds ρ (write b ds xs) ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s) := by
  induction ds generalizing b s xs cs with
  | nil => exact h
  | cons d ds ih =>
    cases cs with
    | nil => cases hf; exact h
    | cons c cs => cases hf with
      | cons hv ht => exact ih (h.set hv d) ht

end Lachesis.Flow
