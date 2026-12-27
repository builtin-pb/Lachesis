import Kernels.MoeDispatch.Combine.Grid
import Kernels.MoeDispatch.Combine.Table

/-! # The alias fence and the following release

The block-zero lane for peer u stores at index r, the sending rank.
An acquire on the receiver may use a different virtual address. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {r n x u i j z : Nat}

def atSignal (r n x u z : Nat) : Regs :=
  (15,u)::(19,z)::afterGrid r n x u

theorem flag_mem (H : History S C) (t : S.Thread) {q : Nat} (hq : q < 8) (hu : u < 8) :
    let b := C.buffer (t.1.val%8) q
    let o := At.combine C.capacity u
    b+o < 2^64 ∧ (S.prog.env t).bytes .generic 4 4 (b+o) =
      some (heapBytes t.1.val q o 4) ∧
      (S.prog.env t).elems .generic 4 1 (b+o) = some (heapVec t.1.val q o 4 1) := by
  have reg := H.buffers_at t.1 hq
  have bound := reg.bound
  have lim : At.combine C.capacity u + 4 ≤ At.size C.capacity := by
    unfold At.size At.contributions At.align At.combine
    omega
  have hal := H.contract.valid.buffer_aligned (Nat.mod_lt t.1.val (by decide)) q
  have al : (C.buffer (t.1.val%8) q + At.combine C.capacity u) % 4 = 0 := by
    unfold At.combine At.array At.payload At.align
    rw [Nat.mul_assoc 8]
    omega
  exact ⟨by dsimp; omega,H.bytes_heap t (.inr rfl) reg (by decide) al lim,
    H.elems_heap t (.inr rfl) reg (by decide) al lim⟩

theorem flag_offset (c u : Nat) :
    At.combine c 0 + u*4 = At.combine c u := by unfold At.combine; omega

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem publish (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r)
    (hu : u < 8) (p : T.Walk (i+10) (i+10) 27 0 (atSignal r n 0 u z) []) :
    T.Walk (i+10) (i+23) 40 0 (atSignal r n 0 u z) (signal (S:=S) t.1 C r u i z) := by
  subst r
  let r := t.1.val%8
  let b := C.buffer r u
  let o := At.combine C.capacity r
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨bound,_,mem⟩ := flag_mem H t hu hr
  have p := p.alu (ns:=[u,8]) (w:=u*8) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  have p := p.alu (ns:=[u*8,262144]) (w:=262144+8*u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; omega)
  have p := p.alu (ns:=[262144+8*u,2056]) (w:=262144+(2056+8*u)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; omega)
  have p := p.alu (ns:=[r,4]) (w:=r*4) h rfl rfl rfl rfl rfl (mulWide32 _ (by omega) (by decide))
  have p := p.alu (ns:=[u]) (w:=u) h rfl rfl rfl rfl rfl rfl
  have p := read_field H h ok hc p rfl rfl
    (show some (ofInt 64 (↑(262144+(2056+8*u))+0)) = some (262144+(2056+8*u)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (by omega) (by omega) ((table H t.1 hc).flag u hu)
  have p := p.alu (ns:=[b+At.combine C.capacity 0,r*4]) (w:=b+o) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_assoc,flag_offset]; exact Nat.mod_eq_of_lt bound)
  have p := p.one (out:=⟨[[.fence .aliased]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.put (xs:=[z]) h rfl rfl
    (show some (ofInt 64 (↑(b+o)+0)) = some (b+o) from
      congrArg some (ofInt_add (by omega) bound)) rfl mem
  have p := p.alu (ns:=[u,32]) (w:=u+32) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns:=[262144+(2056+8*u),256]) (w:=262144+(2056+8*u)+256)
    h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns:=[u+32,8]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]; exact ind_zero (by omega))
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem say (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r)
    (hx : x < 16384) (hu : u < 32)
    (p : T.Walk (i+6) (i+6) 23 0 (atSignal r n x u z) []) :
    T.Walk (i+6) (pollStart x u i) 40 0 (atSignal r n x u z)
        (if x = 0 ∧ u < 8 then signal (S:=S) t.1 C r u i z else []) := by
  have p := p.alu (ns:=[x,0]) (w:=ind (x ≠ 0)) h rfl rfl rfl rfl rfl
    (by rw [setp_s32 (by omega) (by decide)]; simp [Cmp.test,ind])
  have p := p.alu (ns:=[u,8]) (w:=ind (8 ≤ u)) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; simp)
  have p := p.alu (ns:=[ind (x ≠ 0),ind (8 ≤ u)]) (w:=ind (x ≠ 0 ∨ 8 ≤ u)) h rfl rfl rfl rfl rfl ind_or
  have p := p.branch (w:=ind (x ≠ 0 ∨ 8 ≤ u)) h rfl rfl rfl
  unfold pollStart
  split
  next yes =>
    rw [ite_eq_left (ind_zero (by omega : ¬(x ≠ 0 ∨ 8 ≤ u)))] at p
    obtain ⟨rfl,hlt⟩ := yes
    exact p.join (publish (i:=i) H h ok hc hr hlt
      (p.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)))
  next no =>
    rw [ite_eq_right (ind_ne.mpr (by omega : x ≠ 0 ∨ 8 ≤ u))] at p
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine
