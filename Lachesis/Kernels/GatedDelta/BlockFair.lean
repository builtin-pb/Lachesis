import Kernels.GatedDelta.Block
import Kernels.GatedDelta.ProductFair
import Kernels.GatedDelta.MeetGood

/-! # A list of actions: its marks, and why its assumptions hold -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i pc : Nat} {q : Tree}

/-- What an action gives the mbarriers. -/
def Code.tick : Code → List MbOp
  | .op _ (.wait x phase _) => [.wait x phase]
  | .op _ (.arrive x phase seat _) => [.arrive x phase seat]
  | _ => []

theorem Tree.Projects.acts {e : Env Nat Loc} {ops : List MbOp} : ∀ {as : List Code} {F : Nat → Nat} {K : (Nat → Nat) → Tree},
    (∀ F, Projects (K F) ops) → Projects (Tree.acts e t as F K) (as.flatMap Code.tick ++ ops)
  | [], F, _, sub => sub F
  | .run .. :: _, _, _, sub => .ask (a := { effect := _ }) fun _ _ _ => acts sub
  | .op pc o :: as, F, K, sub => by
    rw [List.flatMap_cons, List.append_assoc]
    cases o <;> exact .ask fun _ _ _ => acts sub

/-- A line whose assumptions the warp's own text and operands settle. Stores to global memory are not among them. -/
noncomputable def Code.sane (l : Nat) : Code → Bool
  | .run .. => true
  | .op pc o => match o with
    | .gst .. | .fixed .. => false
    | .bar _ | .relinquish | .dealloc => plainMeet pc && Site.agreed pc
    | .alloc | .tcLd .. | .tcSt .. => Site.agreed pc
    | .barWarp | .tcWait _ | .regs | .dot .. | .shfl .. => plainMeet pc
    | .ldm _ o ds => Site.matrices pc == ds.length && !Tree.published pc && Nat.ble ds.length 4 &&
        (Nat.ble (8 * ds.length) l || (o % 16 == 0 && Nat.ble (o + 16) smBytes))
    | .stm _ o ss => Site.matrices pc == ss.length && !Tree.published pc && Nat.ble ss.length 4 &&
        (Nat.ble (8 * ss.length) l || (o % 16 == 0 && Nat.ble (o + 16) smBytes))
    | _ => true

namespace Tree.Fair

theorem loaded {ls : List (List Loc)} {next : Told → Pick → Tree} (sub : ∀ u v, Fair t i (next u v)) :
    Fair t i (.ask (Tree.read ls fun _ _ => True) next) :=
  .step rfl (fun _ u v r hr => by
    rw [show r = _ from hr]
    refine ⟨by simp [StepOut.fails], trivial, .shared (c := 0) ?_⟩
    intro a ha hw
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_map] at ha
    obtain ⟨x, -, e⟩ := ha
    cases e
    cases hw) sub

theorem keep {c w o n : Nat} {vs : List Nat} (sub : Fair t i q) : Fair t i (Tree.store w (cells c w o n) vs q) :=
  record (fun _ => ⟨by simp [StepOut.fails], .shared (c := c) (by
    intro a ha _ l hl
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_map] at ha
    obtain ⟨⟨ls, v⟩, hm, e⟩ := ha
    cases e
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.of_mem_zip hm).1
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, rfl⟩)⟩) sub

/-- A meeting whose lanes offer one operand. -/
theorem same {arg : Nat} {tail : Told → Pick → List (List (Ev Loc))} (hp : plainMeet pc = true) (ha : Site.agreed pc = true)
    (safe : ∀ u v, (⟨tail u v, []⟩ : Rec).fails = false) (sub : Fair t i q) :
    Fair t i (.ask (meeting t pc arg false (ArgOk arg) tail (fun _ _ => true) (fun _ _ => True)) fun _ _ => q) := by
  simp only [plainMeet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
  exact .meet (fun h => by omega) (fun ins h => List.all_eq_true.mpr fun q _ => by
    cases ho : ins q with
    | none => rfl
    | some o => exact beq_iff_eq.mpr ((h q o ho).2.1 ha))
    (fun _ _ _ => ⟨rfl, trivial⟩) safe fun _ _ => by rw [hp.2]; exact sub

theorem all {arg : Nat} {present : Told → Pick → Bool} {next : Told → Pick → Tree} (hp : plainMeet pc = true)
    (ready : ∀ u v, (∀ q, ∃ o, u.ins q = some o) → present u v = true) (sub : ∀ u v, Fair t i (next u v)) :
    Fair t i (.ask (meeting t pc arg false (fun _ => true) (fun _ _ => []) present (fun _ _ => True)) next) := by
  simp only [plainMeet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
  exact .meet (fun h => by omega) (fun _ _ => rfl) (fun u v h => ⟨ready u v fun q => ⟨_, (h q).choose_spec.1⟩, trivial⟩)
    (fun _ _ => rfl) fun u v => by rw [hp.2]; exact sub u v

theorem matrix (h : Setup k d) {o n : Nat} {tr : Bool} {access : Told → List (List Loc) → List (Ev Loc)} {next : Told → Pick → Tree}
    (hm : Site.matrices pc = n) (hq : Tree.published pc = false) (hn : n ≤ 4)
    (room : 8 * n ≤ ln t ∨ o % 16 = 0 ∧ o + 16 ≤ smBytes)
    (safe : ∀ u ls, (⟨[access u ls], []⟩ : Rec).fails = false) (sub : ∀ u v, Fair t i (next u v)) :
    Fair t i (.ask (Tree.matrix (env k d t) t pc (adr o) tr n access fun _ _ => True) next) := by
  subst hm
  have rows : RowOffers (Site.matrices pc) (fun q o' => Heard pc (adr o) q o') := fun q o' hh lt => hh.2.2 lt
  exact .meet (fun lt => ⟨o, rfl, room.resolve_left (by omega)⟩) (fun ins hh => rows.ok h hh)
    (fun u v hh => ⟨rows.present h hn hh, trivial⟩)
    (fun u v => by
      cases (env k d t).matrixCells 2 tr (Site.matrices pc) u.ins with
      | none => rfl
      | some ls => exact safe u ls)
    fun u v => by rw [hq]; exact sub u v

theorem acts (h : Setup k d) : ∀ {as : List Code} {F : Nat → Nat} {K : (Nat → Nat) → Tree},
    as.all (Code.sane (ln t)) = true → (∀ F, Fair t i (K F)) → Fair t i (Tree.acts (env k d t) t as F K)
  | [], F, _, _, sub => sub F
  | .run ps drop :: as, F, K, hs, sub => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    exact .step rfl (fun _ u v r hr => ⟨by rw [hr.1]; rfl, trivial, .shared (c := 0) (by rw [hr.1]; simp)⟩) fun _ _ => acts h hs.2 sub
  | .op pc o :: as, F, K, hs, sub => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨h1, h2⟩ := hs
    have sub := fun F => acts h (as := as) (F := F) h2 sub
    cases o <;> simp only [Code.sane, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Nat.ble_eq, reduceCtorEq, Bool.false_eq_true] at h1 <;>
      simp only [Tree.acts, Tree.op]
    case ld => exact loaded fun _ _ => sub _
    case gld => exact loaded fun _ _ => sub _
    case st => exact keep (sub _)
    case wait => exact .wait (sub _)
    case arrive => exact .arrive (sub _)
    case fence => exact .fence (sub _)
    case bar => exact .bar h1.1 h1.2 (sub _)
    case barWarp =>
      have h1' := h1
      simp only [plainMeet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1'
      exact .barWarp h1'.1 (by rw [h1'.2]; exact sub _)
    case tcWait =>
      have h1' := h1
      simp only [plainMeet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1'
      exact .join h1'.1 (fun _ _ => rfl) (by rw [h1'.2]; exact sub _)
    case regs =>
      have h1' := h1
      simp only [plainMeet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1'
      exact .join h1'.1 (fun _ _ => rfl) (by rw [h1'.2]; exact sub _)
    case alloc => exact .grant h1 (sub _)
    case relinquish => exact same h1.1 h1.2 (fun _ _ => by split <;> rfl) (sub _)
    case dealloc => exact same h1.1 h1.2 (fun _ _ => by split <;> rfl) (sub _)
    case tcLd => exact .transfer h1 (fun _ _ => trivial) fun _ _ => sub _
    case tcSt => exact .transfer h1 (fun _ _ => trivial) fun _ _ => sub _
    case ldm => exact matrix h h1.1.1.1 h1.1.1.2 h1.1.2 h1.2 (fun u ls => by simp [StepOut.fails]) fun _ _ => sub _
    case stm => exact matrix h h1.1.1.1 h1.1.1.2 h1.1.2 h1.2 (fun u ls => by simp [StepOut.fails]) fun _ _ => sub _
    case dot => exact all h1 (fun u v hh => syncWords_present fun q => Option.isSome_iff_exists.2 (hh q)) fun _ _ => sub _
    case shfl => exact all h1 (fun u v hh => Option.isSome_iff_exists.2 (hh _)) fun _ _ => sub _

end Tree.Fair
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Tree.Fair.acts
#print axioms Lachesis.GatedDelta.Tree.Projects.acts
