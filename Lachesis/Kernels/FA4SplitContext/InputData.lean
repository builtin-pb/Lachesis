import Kernels.FA4SplitContext.InputDataReads

/-! # Protection of the forward data arrays
The workspaces reuse some query bytes in the epilogue, so ordering
there includes the transition between the two different uses. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
open Corr.Fix.Output (atByte used)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w : H.E}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H) (all : ∀ t, H.Present t)
  (hj : used j)
include F D G R U C K all hj

private theorem access (ni : ¬H.X.IsInit w) (mem : H.X.IsMemOp w)
    (hit : H.X.In w (atByte x j)) :
    H.X.Data w ∧ H.X.originCta w=H.X.home (atByte x j) ∧
    (H.X.Writes w → ∃ n, H.X.wv w=.num n) ∧
    (H.X.Reads w → ∃ e, H.X.Writes e ∧ ¬H.X.IsInit e ∧ H.X.In e (atByte x j) ∧
      e≠w ∧ H.X.Cause e w) := by
  by_cases wr : H.X.Writes w
  · obtain ⟨cta,ok,no,num⟩ := Payload.sender F D G R U hj wr ni hit
    exact ⟨ok,cta,fun _ => num,fun h => (no h).elim⟩
  have rd := mem.resolve_right wr
  obtain ⟨ok,cta⟩ := Payload.reader F D G R U K hj rd wr hit
  refine ⟨ok,cta,fun h => (wr h).elim,fun _ => ?_⟩
  rcases hj with ⟨lo,hi|top⟩
  · exact stats_feed F D G R U C K all lo hi rd ni hit
  exact (high_read F D G R U K all top rd wr hit).prior

theorem data : H.X.Protected (atByte x j) (S.prog.Complete H.runs) := by
  let T := fun e => ¬H.X.IsInit e ∧ H.X.IsMemOp e ∧ H.X.In e (atByte x j)
  have local_ {e} (h : T e) := access F D G R U C K all hj h.1 h.2.1 h.2.2
  refine Protected.of_data (T:=T) H.ok (fun ni mem hit => ⟨ni,mem,hit⟩)
    (fun _ _ => Bottom.initial) (fun h => (local_ h).1)
    (fun h _ => (local_ h).2.1) (fun h => (local_ h).2.2.1) ?_ ?_
  · intro e d he hd hit atD wr ne _
    rcases hj with ⟨lo,hi|top⟩
    · exact (stats_order F D G R U C K all lo hi wr he.1 hit hd.2.1 hd.1 atD).resolve_left ne
    exact (high_order F D G R U K all top wr he.1 hit hd.2.1 hd.1 atD).resolve_left ne
  intro e he _ rd
  obtain ⟨w,wr,ni,hit,ne,ordered⟩ := (local_ he).2.2.2 rd
  exact ⟨w,⟨ni,.inr wr,hit⟩,wr,hit,ne,ordered⟩

theorem data_phase (hit : H.X.In w (atByte x j)) (upd : H.X.mbUpdate w) : False := by
  unfold mbUpdate upd? at upd
  cases eq : H.X.acc? w with
  | none => simp [eq] at upd
  | some op =>
    obtain ⟨ni,mem⟩ := acc_mem (Option.mem_def.mpr eq)
    have no := (access F D G R U C K all hj ni mem hit).1.1
    obtain ⟨p,op⟩ := op
    cases op <;> simp [eq] at upd
    rcases upd with ⟨_,_,rfl⟩|rfl <;> simp [obj,eq,Op.obj,Upd.obj] at no

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.data
#print axioms Lachesis.FA4SplitContext.Tile.Input.data_phase
