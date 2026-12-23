import Proofs.Snapshot.Fp8Gemm.Traffic.Origins
import Proofs.Snapshot.Fp8Gemm.Reader.Interactions
import Proofs.Snapshot.Shared.Project.Inspect

/-! # Region of every shared read by a thread -/
namespace Lachesis.Gemm.Traffic
open Front Project Flow

variable {ℓ : KLaunch} {a b c u k home j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
  {out : StepOut Loc} {z : State} (hit : Inspects out (octet home j))
local notation "E" => ℓ.env program u t
local notation "S" => x.st k
local notation "R" => ℓ.clusters.rank u

def loaded (p j : Nat) : Prop :=
    (Job.payloadPC p ∧ 352 ≤ j ∧ j < 384) ∨
    ((p = 818 ∨ p = 1087) ∧ 384 ≤ j ∧ j < 388) ∨ 33280 ≤ j ∧ j < 33792

theorem addresses {p r size v n i d : Nat}
    (ok : (if [553,767,862,1139].contains p then size == 16 && n == 1 && slots r 352 2 16 v
      else if p == 818 || p == 1087 then size == 4 && n == 1 && v == base r 384
      else size == 4 && n == 4 && slots r 33280 32 16 v) = true)
    (hi : i < n) (hd : d < size) :
    ∃ off, v + i*size + d = base r off ∧ off < 230400 ∧ loaded p off := by
  split_ifs at ok
  · rename_i site
    simp only [Bool.and_eq_true,beq_iff_eq,in_slots] at ok
    obtain ⟨⟨rfl,rfl⟩,m,hm,rfl⟩ := ok
    rw [base_add,base_add]
    exact ⟨_,rfl,by omega,.inl ⟨site,by omega,by omega⟩⟩
  · rename_i _ site
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok site
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
    rw [base_add,base_add]
    exact ⟨_,rfl,by omega,.inr (.inl ⟨site,by omega,by omega⟩)⟩
  simp only [Bool.and_eq_true,beq_iff_eq,in_slots] at ok
  obtain ⟨⟨rfl,rfl⟩,m,hm,rfl⟩ := ok
  rw [base_add,base_add]
  exact ⟨_,rfl,by omega,.inr (.inr ⟨by omega,by omega⟩)⟩

theorem query {p r v : Nat} (atP : queryAt p r v) :
    ∃ off, v = base r off ∧ off ≤ 336 ∧ off%8 = 0 := by
  unfold queryAt at atP
  split_ifs at atP
  all_goals first
    | exact ⟨336,beq_iff_eq.mp atP,le_rfl,by decide⟩
    | obtain ⟨m,hm,rfl⟩ := in_slots.mp atP; exact ⟨_,rfl,by omega,by omega⟩

inductive Examines (p j : Nat) (out : StepOut Loc) : Prop
  | load : Interaction.load.Hit out → loaded p j → Examines p j out
  | poll {off : Nat} : off ≤ 336 → off%8 = 0 → off ≤ j → j < off+8 → Examines p j out
  | pointer : p = 813 → 384 ≤ j → j < 388 → Examines p j out

include h start le hit

theorem element {g sem size ds addr sp}
    (site : program.body[(S).pc]? = some (g,.ld sem (.sp sp) size ds addr))
    (run : Took E S (.ld sem (.sp sp) size ds addr) out z) :
    home = u ∧ Examines (S).pc j out := by
  obtain ⟨read,v,pointer,i,hi,d,hd,loc⟩ := hit.load run
  obtain rfl : sp = .shared := by
    by_contra ne
    exact Warp.not_shared ne loc
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨w,hw,rfl⟩ := Warp.mapM_one vals
  cases hw.symm.trans pointer
  obtain ⟨off,addr',lt,valid⟩ := addresses (p := (S).pc) (r := R) (v := v) ok hi hd
  rw [addr',h.located layout .here lt (by decide) (Nat.mod_one _)] at loc
  cases loc
  exact ⟨rfl,.load read valid⟩

theorem poll {g o sc d addr ph q body p pos hint}
    (site : program.body[(S).pc]? = some (g,.waitLoop o sc d addr ph q body p pos hint))
    (run : Took E S (.waitLoop o sc d addr ph q body p pos hint) out z) :
    home = u ∧ Examines (S).pc j out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,hv,rfl⟩ := Warp.mapM_one vals
  obtain ⟨off,rfl,small,aligned⟩ := query (p := (S).pc) (r := R) (v := v) ok
  obtain ⟨atHome,lo,hi⟩ := within (hit.wait run hv
    (h.barrier layout .here (by omega) aligned))
  exact ⟨atHome,.poll small aligned lo hi⟩

def ownAccess : Instr Nat → Bool
  | .ld _ (.sp _) .. | .waitLoop .. | .alloc .. => true
  | _ => false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1800000 in
omit h start le hit in
theorem checks : program.body.all (fun l =>
    (avoidsShared l.2 || Inspects.other l.2) || ownAccess l.2) = true := by by_reduction

omit le in
theorem examines (row : rs[k]? = some out) : home = u ∧ Examines (S).pc j out := by
  obtain ⟨g,i,site,_,run⟩ := hit.touch.issued (x.step row)
  have le := (List.getElem?_eq_some_iff.mp row).choose.le
  have ok := List.all_eq_true.mp checks _ (List.mem_of_getElem? site)
  change (avoidsShared i || Inspects.other i || ownAccess i) = true at ok
  rw [hit.touch.shared run,hit.own run,Bool.false_or,Bool.false_or] at ok
  unfold ownAccess at ok
  split at ok <;> try contradiction
  · exact element h x start le hit site run
  · exact poll h x start le hit site run
  obtain ⟨pc,eq,lo,hi⟩ := pointer_bounds h x start le hit.touch site run
  exact ⟨eq,.pointer pc lo hi⟩

end Lachesis.Gemm.Traffic
