import Proofs.Router.Arithmetic
import Proofs.Kit.Lines
import Proofs.FA4.Output.Statement

/-!
# Ordinary scalar loads and stores on a router path

A load uses the address in the current registers. At the record actually
taken, its source must be a permitted input. For a parameter or private
load the same record also determines the result. A store consumes the
next numbered write of this lane.
-/

namespace Lachesis.Router

open Front Flow

/-- A scalar output store, located by the caller's array pointer.
PTX truncates the register to the stored width. -/
def OutputStore {ℓ : KLaunch} {d : KDecoded} (y : Challenge ℓ d) (x : Tensor) (k off v : Nat) : Prop :=
  ∃ fp, bytesAt ℓ (ptr ℓ x + off) k = some fp ∧
    Stored y.rs y.rs.length fp (v % 2^(8*k))

namespace Point

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {pc m k δ n x addr v : Nat} {b : Regs} {a a' : Src Reg} {sp : Win} {fp : List Loc}

/-- The postcondition on the loaded number can use both the tape and the
memory record. The model relates that number to the read by `Loaded`. -/
theorem loadWith (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.ld .weak sp n [x] a)) (ha : operand y b a = some addr)
    (hp : pc < 692) (hb : pc + δ ≤ 800) (he : y.env.bytes sp n n addr = some fp)
    {P : Nat → Prop}
    (reply : ∀ {i w v}, y.active i m → Trace y.t y.u y.rs i k →
      (7 ≤ m → Passed y.t y.rs i) → (y.tape.st i).pc = pc →
      (y.tape.st i).val y.env a = some addr →
      y.rs[i]? = some ⟨[[.acc ⟨fp,.read .weak .ret w⟩]],[]⟩ →
      Loaded n w v → Input y.t y.rs i fp ∧ P v) :
    ∃ v, P v ∧ Point y (pc+1) m k δ ((x,v)::b) := by
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  have hv := hr.operand y ha
  have can := progress_ld hl hs.clear hv (by simp [Env.elems_one,he])
  obtain ⟨z,hz,v,hp,hk⟩ := hs.advance (p := pc+1) (k' := k) (ε := δ)
    (P := fun z => ∃ v, P v ∧ Knows z ((x,v)::b)) hb (by omega) can (by
      intro i r z hst hact ht hw hi hvalid
      obtain ⟨fp',w,v',rfl,hf,hrd,rfl⟩ := valid_ld hl hvalid
      rw [TState.num_of_val hv,he] at hf
      cases hf
      obtain ⟨hin,hp⟩ := reply hact ht hw (by rw [hst,hs.place]) (by rw [hst]; exact hv) hi hrd
      have ho : Other y.t y.u y.rs i ⟨[[.acc ⟨fp,.read .weak .ret w⟩]],[]⟩ :=
        .load (fun _ hm => ⟨_,_,List.mem_singleton.mp hm,hin⟩)
      exact ⟨by simp [Ordinary,Op.blocks],ht.next hi ho,congrArg Nat.succ hs.place,hs.clear,
        v',hp,hr.add _ _⟩)
  exact ⟨v,hp,z,hz,hk⟩

theorem load (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.ld .weak sp n [x] a)) (ha : operand y b a = some addr)
    (hp : pc < 692) (hb : pc + δ ≤ 800) (he : y.env.bytes sp n n addr = some fp)
    (hi : ∀ i, (7 ≤ m → Passed y.t y.rs i) → Input y.t y.rs i fp) :
    ∃ v, Point y (pc+1) m k δ ((x,v)::b) := by
  obtain ⟨v,_,hz⟩ := h.loadWith hc ha hp hb he (P := fun _ => True)
    (fun _ _ hw _ _ _ _ => ⟨hi _ hw,trivial⟩)
  exact ⟨v,hz⟩

theorem storeWith (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.st .weak sp n a [a'])) (ha : operand y b a = some addr)
    (hv : operand y b a' = some v) (hp : pc < 692) (hb : pc + δ ≤ 800)
    (he : y.env.bytes sp n n addr = some fp) (hs : Store y.t y.u k fp (v % 2^(8*n))) :
    Stored y.rs y.rs.length fp (v % 2^(8*n)) ∧ Point y (pc+1) m (k+1) δ b := by
  obtain ⟨s,ht,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← ht.place] at hl
  have had := hr.operand y ha
  have hval := hr.operand y hv
  have can := progress_st hl ht.clear had (by simp [Env.elems_one,he])
    (vs := [v]) (by simp [hval])
  suffices ∃ z, At y (pc+1) m (k+1) δ z ∧
      (Stored y.rs y.rs.length fp (v % 2^(8*n)) ∧ Knows z b) by
    obtain ⟨z,hz,ho,hr⟩ := this
    exact ⟨ho,z,hz,hr⟩
  apply ht.advance hb (by omega) can
  intro i r z _ _ htrace _ hi hvalid
  obtain ⟨fp',rfl,hf,rfl⟩ := valid_st hl hvalid
  rw [TState.num_of_val had,he] at hf
  cases hf
  rw [TState.num_of_val hval] at hi
  exact ⟨by simp [Ordinary,Op.blocks],htrace.write hi hs,congrArg Nat.succ ht.place,ht.clear,
    ⟨i,(List.getElem?_eq_some_iff.mp hi).1,hi⟩,hr⟩

#print axioms load
#print axioms storeWith

end Point
end Lachesis.Router
