import Kernels.DeepSeekRouter.Buffer
import Kernels.DeepSeekRouter.Cluster.Code

/-! # The three static shared variables

Byte names come from the decoded declarations. Mapping the histogram to a
peer, then converting back to generic, gives the peer's very same bytes. -/

namespace Lachesis.Router.Cluster
open Front Flow

inductive Region | scan | hist | offsets
  deriving DecidableEq

namespace Region

def start : Region → Nat | scan => 1024 | hist => 1152 | offsets => 2176
def size : Region → Nat | scan => 64 | _ => 1024

private noncomputable def shared :=
  (cluster.program.vars 0).vars.filter (·.space == .shared)

noncomputable def decl (r : Region) : Var :=
  shared[match r with | scan => 0 | hist => 1 | offsets => 2]'(by cases r <;> decide)

noncomputable def byte (r : Region) (b o : Nat) : Location :=
  (some 1,.byte r.decl.name (some (b,none)) o)

noncomputable def bytes (r : Region) (b o n : Nat) : List Location :=
  (List.range n).map fun j => byte r b (o+j)

noncomputable def word (r : Region) (b i : Nat) : List Location :=
  r.bytes b (4*i) 4

theorem below (r : Region) : r.start + r.size ≤ 3200 := by cases r <;> decide

private theorem layout (r : Region) : r.decl ∈ shared ∧ r.decl.space = .shared ∧
    r.decl.base = r.start ∧ r.decl.size = r.size ∧ r.decl.align % 16 = 0 ∧
    ∀ v ∈ shared, v ≠ r.decl → Apart v.base v.size r.start r.size := by
  have h : shared = [scan.decl,hist.decl,offsets.decl] := rfl
  rw [h]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases r
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  all_goals first | (cases r <;> decide +kernel)
                  | (intro v hv hne; rcases hv with rfl|rfl|rfl <;> cases r <;>
                       first | contradiction | unfold Apart; decide +kernel)

theorem distinct {r r' : Region} (hne : r ≠ r') : r.decl.name ≠ r'.decl.name := by
  cases r <;> cases r' <;> first | contradiction | decide +kernel

theorem locate (r : Region) (b u : Nat) {o al : Nat}
    (ho : o < r.size) (ha : o % al = 0) (hd : al ∣ 16) :
    (cluster.program.vars 0).locate b u .shared al (r.start + o) =
      some (.byte r.decl.name (some (b,none)) o) := by
  obtain ⟨mem,hsp,base,size,align,sep⟩ := r.layout
  rw [Vars.locate]
  apply findSome?_unique (a := r.decl) _ mem
  · intro v hv ne
    have := sep v hv ne
    unfold Apart at this
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      omega
    · rfl
  · have hal := Nat.mod_eq_zero_of_dvd (dvd_trans hd (Nat.dvd_of_mod_eq_zero align))
    simp [base,size,hsp,hal,ha,ho]

end Region


end Lachesis.Router.Cluster
