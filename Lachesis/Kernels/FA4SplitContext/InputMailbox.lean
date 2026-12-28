import Kernels.FA4SplitContext.InputUnit
import Kernels.FA4SplitContext.InputSpan
import Kernels.FA4SplitContext.W15Conflict
import Kernels.FA4SplitContext.W15Readers
import Kernels.FA4SplitContext.FVisitLane

/-! # Every mailbox access has a thread instruction
An asynchronous write misses the mailbox by the destination checks.
An asynchronous read would have to be a matrix operand, above the mailbox. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j o k pc : Nat}
  {r : Record} {q e z : H.E} {l : Location} {b : Access Location H.E .unit}
  {y : Access Location Empty .thread}
  (F : Frame H) (D : Domains H) (G : Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
local notation "byte" => Corr.Fix.Output.atByte

theorem from_shared (ev : H.X.ev e=.unit z b) (hit : H.X.In e (byte x j)) :
    ∃ t : S.Thread, t.1.val=1 ∧ H.X.thOf e=some t := by
  obtain ⟨t,i,r,_,hr,_,mark⟩ := H.issuer ev
  refine ⟨t,?_,by simp [thOf,ev,mark]⟩
  obtain ⟨_,us,hu,a,ha,fp,_⟩ := Async.raw ev mark hr
  rw [In,fp_unit ev,fp] at hit
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  obtain ⟨d,rfl⟩ := H.raw_record hr
  obtain ⟨_,_,rfl⟩ := Launches.mem_unit
    (List.mem_flatten.mpr ⟨us,hu,ha⟩ : a ∈ (d.map (fun l => (some t.1.val,l))).unit.flatten)
  obtain ⟨_,_,eq⟩ := List.mem_map.mp (lone.mem.mp hit)
  exact Option.some.inj (Prod.mk.inj eq).1

include F D G R U

theorem high (ev : H.X.ev e=.unit z b) (hit : H.X.In e (byte x j)) (nw : ¬H.X.Writes e) :
    3072≤j := by
  obtain ⟨t,ht,who⟩ := from_shared ev hit
  obtain ⟨hw,_,i,d,dims,ws,issue⟩ := mma F D G R U ht ev who hit nw
  obtain ⟨B,⟨L⟩⟩ := Matrix.Reader.available F D G R ht hw issue ev
  exact (L.lower_bound U issue ev hit).2

theorem mailbox (lo : 2368≤j) (hi : j<2400) (ni : ¬H.X.IsInit e)
    (hit : H.X.In e (byte x j)) (mem : H.X.IsMemOp e) :
    ∃ t : S.Thread, ∃ i k pc b, t.1.val = 1 ∧ H.X.ev e = .own t (t,i) k (.acc b) ∧
      Traffic t pc k b ∧ byte x j ∈ b.fp := by
  by_cases wr : H.X.Writes e
  · exact mail_access F (.inl wr) lo hi ni hit
  cases ev : H.X.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit =>
    have := high F D G R U ev hit wr
    omega
  | own t q k v =>
    have ht := (Option.some.inj (H.owner ev hit)).symm
    obtain ⟨i,_,rfl,own⟩ := H.own ev
    obtain ⟨r,hr,st⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp st
    obtain ⟨b,rfl⟩ : ∃ b, v=.acc b := by
      have rd := mem.resolve_right wr
      cases v <;> simp [Exec.Reads,acc?,ev] at rd ⊢
    obtain ⟨pc,ok⟩ := verified F ht ev hr
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
    rw [In,fp_own ev] at hit
    exact ⟨t,i,k,pc,b,ht,rfl,ok.own hs _ (List.mem_of_getElem? hj),lone.mem.mp hit⟩

theorem states : StateReaders H := by
  intro x hx empty l hl e ni hit nw mem
  obtain ⟨n,hn,rfl⟩ := shared_byte hl
  have lo : 2368≤offset empty+n := by cases empty <;> simp [offset] <;> omega
  have hi : offset empty+n<2384 := by cases empty <;> simp [offset] <;> omega
  obtain ⟨t,i,k,pc,b,ht,ev,kind,raw⟩ := mailbox F D G R U lo (by omega) ni hit mem
  cases kind with
  | safe away => exact (away _ raw _ _ lo (by omega) rfl).elim
  | init | publish => exact (nw (by rw [Writes,acc?,ev]; rfl)).elim
  | sample b =>
    obtain ⟨d,hd,eq⟩ := shared_byte raw
    simp [Corr.Fix.Output.atByte] at eq
    have same : b=empty := by cases b <;> cases empty <;> simp [offset] at eq ⊢ <;> omega
    intro a
    rw [In,shared_fp ev,same,eq.1]
  | payload low =>
    obtain ⟨d,hd,eq⟩ := shared_byte raw
    simp [Corr.Fix.Output.atByte] at eq
    omega

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.states
