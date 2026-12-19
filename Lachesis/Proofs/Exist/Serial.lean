import Proofs.Exist.Fit
import Proofs.Kit.Realizable.Values

/-!
# Serial reads and writes

Store the footprint and value of the last write at each location. The
identity of that write can wait until the execution has been assembled.
A choice works for any sources giving these same observations. An empty
footprint has no sources, so `Exec.Returns`' bound leaves it only zero.
-/

namespace Lachesis.Exist

open Realizable (slice pack_lt)

variable {L : Type}

/-- The footprint and value of the most recent write at each location. -/
abbrev Mem (L : Type) := L → List L × Val

namespace Mem

def put [DecidableEq L] (M : Mem L) (fp : List L) (v : Val) : Mem L :=
  fun l => if l ∈ fp then (fp, v) else M l

/-- Read a value using only the observations. The two layout conditions
can be discharged after a record is built. This lets us choose all the
values a step needs without a prior description of its footprints. -/
def Read (d : L → Space) (M : Mem L) (fp : List L) (v : Val) : Prop :=
  (∃ k, ∀ l ∈ fp, (d l).bits = k) → (∀ l ∈ fp, (M l).1.Nodup) →
  ∀ {T C K E : Type} [DecidableEq T] [DecidableEq C] [DecidableEq K] [DecidableEq L]
    [Inhabited C] [Inhabited K] [Inhabited L] (G : Exec (ids T C K L) E) (src : E → L → Prop),
    G.space = d →
    (∀ w l, src w l → l ∈ fp ∧ (G.fp w, G.wv w) = M l) →
    (∀ l ∈ fp, ∃ w, src w l) →
    G.Returns src fp v

end Mem

/-- Resolve the copy's index in its unit before the unit gets a name. -/
def unitRead (bs : List (Access L Nat .unit)) (n : Nat) : Val :=
  ((bs[n]?).bind (·.op.rv?)).getD (.num 0)

def writeVal {R : Type} {p : Perf} (read : R → Val) : Op R p → Val
  | .write _ n => .num n
  | .fresh c => .mbar (MbState.fresh c.1)
  | .rmw _ u _ v => (u.eval v).getD v
  | .copy s => read s
  | _ => .num 0

/-- Exactly the projections relevant to checking an access in order. -/
structure Effect (L : Type) where
  fp : List L
  rv : Option Val
  wv : Option Val
  wait : Prop

def effect {R : Type} {p : Perf} (read : R → Val) (a : Access L R p) : Effect L :=
  ⟨a.fp, a.op.rv?, if a.op.writes then some (writeVal read a.op) else none,
    a.op.blocks → a.op.answers⟩

def Effect.Ok (d : L → Space) (M : Mem L) (e : Effect L) : Prop :=
  (∀ v, e.rv = some v → Mem.Read d M e.fp v) ∧ e.wait

def Effect.advance [DecidableEq L] (M : Mem L) (e : Effect L) : Mem L :=
  match e.wv with
  | none => M
  | some v => M.put e.fp v

/-- Taking steps without writing the requested locations preserves them. -/
theorem keeps [DecidableEq L] {M : Mem L} {es : List (Effect L)} {Q : L → Prop}
    (h : ∀ e ∈ es, e.wv ≠ none → ∀ l ∈ e.fp, ¬ Q l) :
    ∀ l, Q l → es.foldl Effect.advance M l = M l := by
  induction es generalizing M with
  | nil => exact fun _ _ => rfl
  | cons e es ih =>
    rw [List.foldl_cons]
    intro l hl
    rw [ih (fun y hy => h y (List.mem_cons_of_mem e hy)) l hl,Effect.advance]
    cases he : e.wv with
    | none => rfl
    | some v =>
      have hp := h e List.mem_cons_self (by simp [he])
      simp [Mem.put,show l ∉ e.fp from fun h' => hp _ h' hl]

def Scan [DecidableEq L] (d : L → Space) : Mem L → List (Effect L) → Prop
  | _, [] => True
  | M, e :: es => e.Ok d M ∧ Scan d (e.advance M) es

def ownStep : Ev L → Option (Effect L)
  | .acc a => some (effect Empty.elim a)
  | _ => none

/-- Scan each rank tier in position order, with or without the position labels. -/
def byTier {α : Type} (access : α → Access L Nat .unit) (xs : List α) : List α :=
  (List.range 4).flatMap fun k => xs.filter fun x => Real.tier (access x) == k

theorem mem_byTier {α : Type} {access : α → Access L Nat .unit} {xs : List α} {x : α} :
    x ∈ byTier access xs ↔ x ∈ xs := by
  simp [byTier, Real.tier_lt]

def unitSteps (bs : List (Access L Nat .unit)) : List (Effect L) :=
  (byTier id bs).map (effect (unitRead bs))

def steps (r : StepOut L) := r.unit.flatMap unitSteps ++ r.own.flatten.filterMap ownStep

/-- Records with units have only issues at stage zero. All accesses of
the units precede the first thread access in the order used here. -/
def Serial [DecidableEq L] (d : L → Space) (M : Mem L) (r : StepOut L) := Scan d M (steps r)

/-! ## Scheduling a record one stage at a time

The number of stages includes those with no access. Work accompanies
stage zero throughout. -/

variable {d : L → Space} {M : Mem L} {xs ys : List (Effect L)}

theorem scan_append [DecidableEq L] : Scan d M (xs ++ ys) ↔ Scan d M xs ∧ Scan d (xs.foldl Effect.advance M) ys := by
  induction xs generalizing M with
  | nil => simp [Scan]
  | cons e xs ih => simp only [List.cons_append,Scan,ih,List.foldl_cons,and_assoc]

theorem Scan.append [DecidableEq L] (hx : Scan d M xs) (hy : Scan d (xs.foldl Effect.advance M) ys) :
    Scan d M (xs ++ ys) := scan_append.mpr ⟨hx,hy⟩

def stages (r : StepOut L) : List (List (Effect L)) :=
  match r.own with
  | [] => []
  | row :: rows => (r.unit.flatMap unitSteps ++ row.filterMap ownStep) ::
      rows.map (·.filterMap ownStep)

def beforeStage (r : StepOut L) (k : Nat) := ((stages r).take k).flatten

/-! ## Choices from the latest writes

Pack the observed slices into a number below the footprint's total width, as
`Exec.Returns` bounds a read's number. The proofs consume no event identities,
even when an address occurs twice in a read. -/

namespace Mem

variable {fp : List L} {k : Nat} {v : Val} {l : L}

theorem read_obj (hl : l ∈ fp) (ho : (M l).2.obj) : Read d M fp (M l).2 := by
  intro _ _ T C K E _ _ _ _ _ _ _ G src _ given total
  obtain ⟨w,hw⟩ := total l hl
  have he : G.wv w = (M l).2 := congrArg Prod.snd (given w l hw).2
  rw [← he]
  exact Real.returns_obj hw (by rwa [he])

theorem read_num (nd : fp.Nodup) {n : Nat}
    (hb : n < 2 ^ (fp.map fun l => (d l).bits).sum)
    (whole : ∀ l ∈ fp, M l = (fp,.num n)) : Read d M fp (.num n) := by
  intro _ _ T C K E _ _ _ _ _ _ _ G src hsp given _
  refine Real.returns_all (fun w l hw => ?_) nd (by rw [hsp]; exact hb)
  obtain ⟨hl,he⟩ := given w l hw
  exact Prod.mk.inj (he.trans (whole l hl))

variable [instL : DecidableEq L]

/-- Read a specified slice, using zero for leftovers. -/
def digit (M : Mem L) (k : Nat) (l : L) : Nat :=
  ((M l).2.part k ((M l).1.idxOf l)).getD 0

theorem digit_num {n i : Nat} (k : Nat) (nd : fp.Nodup)
    (he : M l = (fp,.num n)) (hl : fp[i]? = some l) :
    M.digit k l = bits n (k * i) k := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hl
  rw [digit, he]
  simp only [← e, nd.idxOf_getElem i hi, Val.part, Option.getD_some]

/-- Fix the choices at every byte, packed into a number below the footprint's total width
(`Exec.Returns` bounds a read's number, so an unsplit value's high bits are dropped). -/
theorem pick_small (width : ∀ l ∈ fp, (d l).bits = k)
    (obj : ¬∃ l ∈ fp, (M l).2.obj) :
    ∃ n, n < 2 ^ (fp.map fun l => (d l).bits).sum ∧ Read d M fp (.num n) ∧ ∀ i l, fp[i]? = some l → M.digit k l = bits n (k * i) k := by
  classical
  let y := (fp.map (M.digit k)).foldr (fun w n => w + 2 ^ k * n) 0
  have digitlt (z) (hz : z ∈ fp.map (M.digit k)) : z < 2 ^ k := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    unfold digit
    cases (M a).2 <;> first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _
  have hy (i l) (hi : fp[i]? = some l) : M.digit k l = bits y (k * i) k := by
    refine (slice k (fp.map (M.digit k)) digitlt i _ ?_).symm
    rw [List.getElem?_map,hi,Option.map_some]
  have ybound : y < 2 ^ (fp.map fun l => (d l).bits).sum := by
    rw [width_sum width]
    have := pack_lt k (fp.map (M.digit k)) digitlt
    rwa [List.length_map] at this
  refine ⟨y,ybound,?_,hy⟩
  intro _ h T C K E _ _ _ inst _ _ _ G src space given _
  obtain rfl : inst = instL := Subsingleton.elim _ _
  refine .inr ⟨⟨y,rfl,by rw [space]; exact ybound⟩,fun w l hs => ?_⟩
  have ⟨hl,he⟩ := given w l hs
  have hw : (G.space l).bits = k := by rw [space]; exact width _ hl
  have hf : G.fp w = (M l).1 := congrArg Prod.fst he
  have hv : G.wv w = (M l).2 := congrArg Prod.snd he
  refine ⟨by rw [hv]; exact Bool.eq_false_iff.mpr (fun ho => obj ⟨l,hl,ho⟩),
    fun i j x hi hj hx => ?_⟩
  rw [hf] at hj
  rw [hw,hv] at hx
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hj
  have hidx : (M l).1.idxOf l = j := by
    exact (congrArg (List.idxOf · (M l).1) eq.symm).trans ((h l hl).idxOf_getElem j hj)
  rw [hw,Val.part,← hy i l hi,digit,hidx,hx,Option.getD_some]

theorem pick_num (width : ∀ l ∈ fp, (d l).bits = k)
    (obj : ¬∃ l ∈ fp, (M l).2.obj) :
    ∃ n, Read d M fp (.num n) ∧ ∀ i l, fp[i]? = some l → M.digit k l = bits n (k * i) k := by
  obtain ⟨n,_,h⟩ := pick_small width obj
  exact ⟨n,h⟩

theorem read_exists (d : L → Space) (M : Mem L) (fp : List L) :
    ∃ v, Read d M fp v := by
  by_cases obj : ∃ l ∈ fp, (M l).2.obj
  · obtain ⟨l,hl,ho⟩ := obj
    exact ⟨_,read_obj hl ho⟩
  by_cases ok : ∃ k, ∀ l ∈ fp, (d l).bits = k
  · obtain ⟨k,width⟩ := ok
    obtain ⟨n,hr,_⟩ := pick_num width obj
    exact ⟨_,hr⟩
  exact ⟨.num 0,fun hw => (ok hw).elim⟩

omit instL in
/-- Reads depend only on the observed locations. -/
theorem Read.congr {N : Mem L} (h : Read d M fp v) (eq : ∀ l ∈ fp, M l = N l) : Read d N fp v := by
  intro width nd T C K E _ _ _ _ _ _ _ G src hs given total
  refine h width (fun l hl => (eq l hl).symm ▸ nd l hl) G src hs (fun w l hw => ?_) total
  obtain ⟨hl,he⟩ := given w l hw
  exact ⟨hl, he.trans (eq l hl).symm⟩

end Mem

end Lachesis.Exist
