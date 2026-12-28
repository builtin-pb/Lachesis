import Kernels.FA4SplitContext.InitUse
import Kernels.FA4SplitContext.FStep

/-! # The instruction after the second setup barrier cannot return to setup -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k : Nat} {z s v : State}
  {d : H.E} {y : Ev Location} {r : Record}

private theorem site {l : Location} {o : Offer} {ins : Offers}
    (h : Next (S.prog.env t) s r v) (hm : (r.own[0]?).bind (·[0]?) = some (.meet l o ins)) :
    o.site = s.pc := by
  rcases h with hv|h
  · obtain ⟨_,_,_,facts⟩ := stepFacts hv
    exact (facts.meet _ _ _ ⟨0,0,hm⟩).2.2.2.1
  cases h with
  | error => simp [StepOut.fail] at hm
  | @unset g op r' b full regs _ _ _ hv _ =>
    obtain ⟨_,_,_,facts⟩ := stepFacts hv
    apply (facts.meet l o ins ?_).2.2.2.1
    cases eq : r'.own with
    | nil => simp [StepOut.fail,eq] at hm
    | cons st rs =>
      simp only [StepOut.fail,eq,List.cons_append,List.getElem?_cons_zero,Option.bind_some] at hm
      exact ⟨0,0,by rw [eq]; exact hm⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem cert : (List.range 5309).all (fun pc => !Nat.ble 178 pc ||
    (Combine.Control.targets pc 5311 (lineAt pc).2).all (Nat.ble 178)) = true := by
  decide +kernel

theorem stay (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r v) (lower : 178 ≤ s.pc) (within : body s.pc) :
    178 ≤ v.pc ∧ body v.pc := by
  refine ⟨?_,inside H ht step within⟩
  obtain ⟨lt,_,target,_⟩ := decoded_step H ht step
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at within
    omega
  have ok := List.all_eq_true.mp cert s.pc (List.mem_range.mpr small)
  rw [Nat.ble_eq.mpr lower,Bool.not_true,Bool.false_or] at ok
  exact Nat.ble_eq.mp (List.all_eq_true.mp ok _ target)

theorem later (F : Frame H) (P : SetupPath H t z) (ht : t.1.val = 1)
    (ev : H.X.ev d = .own t (t,i) k y) (lt : P.pre.length < i) (hr : (H.runs t)[i]? = some r) :
    ∃ s v, 178 ≤ s.pc ∧ body s.pc ∧ Next (S.prog.env t) s r v := by
  have done := setupDone F P ht ev lt
  obtain ⟨j,ji,_,u,m,hu,hj,okj⟩ := setupVisit P done (setupBars ..).2
  obtain ⟨b,q,pc,_,rfl⟩ := barrier_done hj okj
  obtain ⟨_,all⟩ := H.issued.1 t
  obtain ⟨a,b',_,step,tail⟩ := Dispatch.issues_at all hu
  have pa : a.pc = 177 := (site step (l:=(S.prog.env t).meet full b.meets)
    (o:=⟨b.pc,0⟩) (ins:=q.ins) rfl).symm.trans pc
  have choices := (decoded_step H ht step).2.2.1
  rw [pa] at choices
  change b'.pc ∈ [178,5311] at choices
  have entry : 178 ≤ b'.pc ∧ body b'.pc := by
    simp at choices
    rcases choices with h|h <;> rw [h] <;> decide
  have mem : ((H.runs t).drop (j+1))[i-(j+1)]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le (ji.trans lt),hr]
  obtain ⟨s,v,run,last,_⟩ := Dispatch.issues_at tail mem
  suffices h : 178 ≤ s.pc ∧ body s.pc from ⟨s,v,h.1,h.2,last⟩
  clear step choices tail
  generalize ((H.runs t).drop (j+1)).take (i-(j+1)) = rs at run
  induction rs generalizing b' with
  | nil =>
    obtain rfl : s = b' := run
    exact entry
  | cons r rs ih =>
    obtain ⟨a',step,rest⟩ := run
    exact ih a' (stay H ht step entry.1 entry.2) rest

end Lachesis.FA4SplitContext.Tile
