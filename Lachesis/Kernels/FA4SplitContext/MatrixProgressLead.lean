import Kernels.FA4SplitContext.MatrixProgressOpen

/-! # Correction scan and branch on the CTA ticket -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix

private theorem lead_count (t : S.Thread) :
    meetings ((lead c p t).drop 3) = 7 := by
  simp only [lead,Corr.Fix.scan,Tile.loads,Prepare.fetch,Tile.requestCount]
  split_ifs <;> rfl

private theorem rest : ∀ y ∈ (lead c p t).drop 3, Local (S.prog.env t) y := by
  simp only [lead,Corr.Fix.scan,Tile.loads,Prepare.fetch,Tile.requestCount,Tile.rounds]
  split_ifs <;> simp only [show 3=Nat.succ 2 from rfl,show 2=Nat.succ 1 from rfl,
    show 1=Nat.succ 0 from rfl,List.drop_succ_cons,List.drop_zero,List.forall_mem_cons,
    List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,Local.load,Local.arrive,
    Local.meeting,and_true,true_and]

theorem scanned (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (T : Team σ (Lane x 2) xs') {ys : S.Thread → List (Entry Location)}
    (sp : ∀ ⦃t⦄, Lane x 2 t → startup c f t (t.2.2.val/32) ++ (lead c p t ++ ys t) <+: xs' t)
    (aligned : ∀ ⦃t u⦄, Lane x 2 t → Lane x 2 u → meetings (ys t) = meetings (ys u))
    (steps : ∀ ⦃t⦄, Lane x 2 t → ∀ y ∈ ys t, Local (S.prog.env t) y) :
    Reached σ (Lane x 2) xs' fun t =>
      (startup c f t (t.2.2.val/32)).length+(lead c p t).length+(ys t).length := by
  have front {t : S.Thread} (lane : Lane x 2 t) :
      startup c f t (t.2.2.val/32) ++ lead c p t <+: xs' t := by
    obtain ⟨tail,eq⟩ := sp lane
    exact ⟨ys t ++ tail,by simp only [←eq,List.append_assoc]⟩
  refine (opened C K T (fun _ l => front l)).chunk T
    (ys:=fun v => (lead c p v).drop 3 ++ ys v)
    (fun _ l => allocated T.rnd C K l.launch) ?_ ?_ ?_ ?_
  · intro t lane
    obtain ⟨tail,eq⟩ := sp lane
    rw [←eq,List.append_assoc,←List.drop_drop,List.drop_left]
    exact ⟨tail,rfl⟩
  · intro t _
    rw [List.length_append,List.length_drop]
    have l : 3 ≤ (lead c p t).length := by simp [lead,Corr.Fix.scan]
    omega
  · intro t u ht hu _ _
    rw [W15.meetings_append,W15.meetings_append,lead_count,lead_count,aligned ht hu]
  intro t ht
  exact List.forall_mem_append.mpr ⟨rest,steps ht⟩

theorem idle (rnd : σ.Round 1) (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hx : c.tickets c.batch ≤ t.2.1.val) :
    σ.Finished t := by
  have T : Team σ (Lane t.2.1.val 2) (standby c p f) :=
    ⟨rnd,fun _ l => l.launch,
     by rintro _ _ ⟨_,ha,hb⟩ hv vx vw;exact ⟨hv,vx.trans ha,by omega⟩,
     fun _ l => ⟨_,K.idle l.launch l.group (hx.trans_eq l.cta.symm)⟩⟩
  refine T.finished ⟨ht,rfl,hw⟩ ((scanned C K T (ys:=fun v => closing (S.prog.env v))
    (by intro v _;exact List.prefix_rfl) (by intros;rfl) ?_).same ?_)
  · intro v _
    simp only [closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Local.bar,Local.endStep,and_true]
  intro v _
  simp only [standby,List.length_append,Nat.add_assoc]

theorem Bank.first (A : Bank σ t B) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.slotAt σ.H v 0 0) := by
  let ys (v : S.Thread) := Corr.Fix.choices (S.prog.env v) c (params v) B.b ++
    read 3510 (params v 12) 0x3e47c895 :: sizes (words c p.ℓ) c B.b
  refine (scanned A.soft A.corr A.active (ys:=ys) ?_ ?_ ?_).same ?_
  · intro v _
    rw [Block.itinerary,Block.trace,Block.script,List.append_assoc,←List.append_assoc _ (cue c p v B.b),Block.open_cue,
      List.append_assoc]
    unfold ys
    rw [←List.append_assoc (lead c p v)] <;> exact ⟨_,rfl⟩
  · intro v u _ _
    unfold ys Corr.Fix.choices Corr.Fix.prior
    split <;> rfl
  · intro v _
    unfold ys Corr.Fix.choices Corr.Fix.prior
    split <;> simp only [sizes,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
      false_implies,implies_true,Local.meeting,Local.load,and_true,true_and]
  intro v _
  simp [Block.slotAt,Block.first_cursor,Block.front,ys,Nat.add_assoc]
  omega

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
