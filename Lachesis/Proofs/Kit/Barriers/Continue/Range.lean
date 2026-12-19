import Proofs.Kit.Barriers.Program.WatchProof
import Proofs.Kit.Matrix.Lane

/-! # A common interval of legal addresses over a family of launches

Read the single shared array from the decoded kernel, with its
minimum dynamic extent. The launch may give it more storage.
One interval calculation will suffice both for a load or store
and for the word arguments of the signalling instructions.
-/

namespace Lachesis.Flow.Barriers

open Front Exec.Protocol

namespace Footprints

def array (d : KDecoded) (capacity : Nat) :=
  match (d.vars capacity).vars.filter (·.space == .shared) with
  | [x] => some x
  | _ => none

def Holds (x : Var) (d : KDecoded) (ℓ : KLaunch) :=
  ℓ.cluster = (1,1,1) ∧ ∃ n, x.size ≤ n ∧ ((d.vars ℓ.dyn).vars.filter (·.space == .shared)) =
    [⟨x.name,.shared,x.base,n,x.align,x.init⟩]

def fits (x : Var) (a size : Nat) :=
  0 < size && x.base ≤ a && a+size ≤ x.base+x.size && a+size ≤ PTX.ctaSharedWindow &&
  x.align % size == 0 && (a-x.base) % size == 0

variable {d : KDecoded} {ℓ : KLaunch} {x : Var} {capacity al a n : Nat} {w : Win} {c t : Nat}

theorem array_holds (shape : ℓ.cluster = (1,1,1)) (test : array d capacity = some x) (enough : capacity ≤ ℓ.dyn) : Holds x d ℓ := by
  refine ⟨shape,?_⟩
  unfold array at test
  rw [KDecoded.vars_shared] at test
  cases v : d.V.vars.filter (·.space == .shared) with
  | nil => simp [v] at test
  | cons y ys =>
    have space : y.space = .shared := beq_iff_eq.mp (List.mem_filter.mp
      (show y ∈ d.V.vars.filter (·.space == .shared) by rw [v]; simp)).2
    cases ys with
    | cons => simp [v] at test
    | nil =>
      simp only [v,List.map_cons,List.map_nil,Option.some.injEq] at test
      subst x
      rw [KDecoded.vars_shared,v]
      by_cases equal : d.ext = some y.name
      · exact ⟨ℓ.dyn,by simpa [equal] using enough,by simp [equal,space]⟩
      · exact ⟨y.size,by simp [equal],by simp [equal,←space]⟩

theorem locate (f : Holds x d ℓ) (hw : w = .sp .shared ∨ w = .cluster)
    (lo : x.base ≤ a) (hi : a < x.base + x.size) (top : a < PTX.ctaSharedWindow)
    (mem : x.align % al = 0) (ok : (a-x.base) % al = 0) :
    (ℓ.env d c t).locate w al a = some (.byte x.name (some (c,none)) (a-x.base)) := by
  obtain ⟨shape,n,small,one⟩ := f
  have h : a < x.base + n := by omega
  change ℓ.locate d c t w al a = _
  rcases hw with rfl|rfl <;> simp [KLaunch.locate,Vars.locateIn,Vars.locate,KLaunch.clusters,shape,PTX.vol,
    Nat.div_eq_of_lt top,Nat.mod_eq_of_lt top,one,lo,h,mem,ok,Nat.mod_one]

theorem bytes (f : Holds x d ℓ) (hw : w = .sp .shared ∨ w = .cluster) (ok : fits x a n) :
    ((ℓ.env d c t).bytes w n n a).isSome := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pos,lo⟩,hi⟩,top⟩,mem⟩,mod⟩ := ok
  have start := locate (c := c) (t := t) f hw lo (by omega) (by omega) mem mod
  simp only [Env.bytes,start,Option.isSome_some,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  apply mapM_isSome
  intro j hj
  rw [List.mem_range] at hj
  rw [locate f hw (by omega) (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)]
  rfl

theorem elems {k m : Nat} (f : Holds x d ℓ) (ok : fits x a (k*m)) :
    ((ℓ.env d c t).elems (.sp .shared) k m a).isSome := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pos,lo⟩,hi⟩,top⟩,mem⟩,mod⟩ := ok
  have start := locate (c := c) (t := t) f (.inl rfl) lo (by omega) (by omega) mem mod
  simp only [Env.elems,start,Option.isSome_some,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  apply mapM_isSome
  intro i hi'
  apply mapM_isSome
  intro j hj
  rw [List.mem_range] at hi' hj
  have bd : i*k + k ≤ k*m := by
    rw [Nat.mul_comm k m,←Nat.succ_mul]
    exact Nat.mul_le_mul_right k hi'
  rw [locate f (.inl rfl) (by omega) (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)]
  rfl

end Footprints
end Lachesis.Flow.Barriers
