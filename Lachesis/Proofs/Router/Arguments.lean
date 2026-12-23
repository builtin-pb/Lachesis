import Proofs.Router.Access
import Proofs.Router.Addresses
import Proofs.Router.Fields

/-!
# Parameter fields and private indices

The value of a parameter load is the indicated field of the launch's
single struct, including the two adjacent fields at a vector load. A
private load recovers one of the eight saved indices. Both results
follow from the values of the read events at the actual record.
-/

namespace Lachesis.Router.Point

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {pc m k δ n x x' addr : Nat} {b : Regs} {a : Src Reg}

theorem indexStored (h : Point y pc m 14 δ b)
    (hc : instruction pc = (none,.ld .weak (.sp .local) 4 [398] a)) (ha : operand y b a = some addr)
    (hp : pc < 692) (hb : pc + δ ≤ 800) (p : Nat) (h8 : p < 8) (haddr : addr = 524288+4*p) :
    ∃ v, (v ≤ 287 ∧ Stored y.rs y.rs.length (localWord y.t p) v) ∧
      Point y (pc+1) m 14 δ ((398,v)::b) := by
  subst addr
  apply h.loadWith hc ha hp hb (local_bytes y.decoded y.t h8)
  intro i w v hact ht _ _ _ hi hload
  obtain ⟨u,hu,rfl,hst⟩ := y.privateRead hact ht h8 hi
  refine ⟨.local h8 hst,?_⟩
  change v = u % 2^32 at hload
  obtain rfl : v = u := by omega
  obtain ⟨j,hj,hwrite⟩ := hst
  exact ⟨hu,j,hj.trans (List.getElem?_eq_some_iff.mp hi).1,hwrite⟩

private theorem paramValue {ds : List Reg} {s : State} {r : StepOut Loc} {j v : Nat} {w : Val}
    (h : Warp.ParamOk (Warp.paramVal d ℓ) y.env s r)
    (hc : y.env.code[s.pc]? = some (none,.ld .weak (.sp .param) n ds a)) (hn : 0 < n)
    (ha : s.val y.env a = some addr) (hr : Warp.ReadAt r j w) (hv : Loaded n w v) :
    v = Warp.paramVal d ℓ n addr j := by
  obtain ⟨u,z,ha',rfl,hz⟩ := h _ _ _ _ _ hc hn.ne' _ _ hr
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact Eq.trans hv hz

theorem arg (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.ld .weak (.sp .param) n [x] a)) (ha : operand y b a = some addr)
    (hp : pc < 692) (hb : pc + δ ≤ 800) (off : Nat) (haddr : addr = 262144+off)
    (hn : 0 < n) (hal : 8%n = 0) (hoff : off%n = 0) (hend : off+n ≤ 224) :
    Point y (pc+1) m k δ ((x,(ℓ.arg 0).field off n)::b) := by
  subst addr
  obtain ⟨fps,he,hlen,ht,hv⟩ := field_elems y.decoded y.hc y.t (off := off) hn
    (Nat.zero_lt_one) (by simpa using hal) (by simpa using hoff) (by simpa using hend)
  obtain ⟨fp,rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [Env.elems_one] at he
  obtain ⟨fp',hf,he⟩ := Option.map_eq_some_iff.mp he
  cases he
  obtain ⟨_,rfl,h'⟩ := h.loadWith hc ha hp hb hf (P := fun v => v = (ℓ.arg 0).field off n) (by
    intro i w v hact _ _ hpc hval hi hload
    obtain ⟨hne,hbyte⟩ := ht _ (List.mem_singleton_self _)
    refine ⟨.param hne hbyte,?_⟩
    have hl := y.fetch hp hc
    rw [← hpc] at hl
    rw [paramValue (y := y) (y.param hact hi) hl hn hval (j := 0) ⟨_,_,rfl⟩ hload,hv 0 (by decide)]
    simp)
  exact h'

theorem arg2 (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.ld .weak (.sp .param) 4 [x,x'] a)) (ha : operand y b a = some addr)
    (hp : pc < 692) (hb : pc + δ ≤ 800) (off : Nat) (haddr : addr = 262144+off)
    (hoff : off%8 = 0) (hend : off+8 ≤ 224) :
    Point y (pc+1) m k δ ((x',(ℓ.arg 0).field (off+4) 4)::(x,(ℓ.arg 0).field off 4)::b) := by
  subst addr
  obtain ⟨fps,he,hlen,ht,hv⟩ := field_elems y.decoded y.hc y.t (off := off) (k := 4) (m := 2)
    (by decide) (by decide) (by decide) hoff hend
  rcases fps with _ | ⟨fp,_|⟨fp',_|fs⟩⟩ <;> simp at hlen
  change y.env.elems (.sp .param) 4 [x,x'].length (262144+off) = some [fp,fp'] at he
  obtain ⟨s,hs,hr⟩ := h
  have hl := y.fetch hp hc
  rw [← hs.place] at hl
  have had := hr.operand y ha
  have can := progress_ld hl hs.clear had (by rw [he]; rfl)
  apply hs.advance hb (by omega) can
  intro i r z hst hact htrace _ hi hvalid
  obtain ⟨fs,cs,hfs,hcs,hload,rfl,rfl⟩ := valid_ldv hl hvalid
  rw [TState.num_of_val had,he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨w,v⟩,_|⟨⟨w',v'⟩,_|cs⟩⟩ <;> simp at hcs
  have hrp := y.param hact hi
  rw [hst] at hrp
  have h0 := paramValue (y := y) hrp hl (by decide) had (j := 0) ⟨_,_,rfl⟩
    (hload (w,v) (.head _))
  have h1 := paramValue (y := y) hrp hl (by decide) had (j := 1) ⟨_,_,rfl⟩
    (hload (w',v') (.tail _ (.head _)))
  simp only [hv 0 (by decide),hv 1 (by decide),Nat.zero_mul,Nat.add_zero,Nat.one_mul] at h0 h1
  have ho : Other y.t y.u y.rs i ⟨[[.acc ⟨fp,.read .weak .ret w⟩,
      .acc ⟨fp',.read .weak .ret w'⟩]],[]⟩ := by
    apply Other.load
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · obtain ⟨hne,hbyte⟩ := ht _ (.head _)
      exact ⟨_,_,rfl,.param hne hbyte⟩
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨hne,hbyte⟩ := ht _ (.tail _ (.head _))
    exact ⟨_,_,rfl,.param hne hbyte⟩
  refine ⟨by simp [Ordinary,Op.blocks],htrace.next hi ho,congrArg Nat.succ hs.place,hs.clear,?_⟩
  rw [← h0,← h1]
  exact (hr.add x v).add x' v'

#print axioms indexStored
#print axioms arg
#print axioms arg2

end Lachesis.Router.Point
