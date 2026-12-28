import Kernels.FA4SplitContext.StreamFed

/-! # Object lifetimes and transitions across all three images -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V

private theorem payload (who : H.X.thOf w=some t) (wr : H.X.Writes w)
    (hit : H.X.In w l) (sp : H.X.space l=.global) : (H.X.wv w).obj=false := by
  have ni : ¬H.X.IsInit w := by rintro ⟨_,_,h⟩;simp [thOf,h] at who
  obtain ⟨_,_,_,⟨b,_,rfl⟩,_⟩ := V.handoff.confined _ _ wr ni hit sp
  obtain ⟨_,num⟩ := V.global_num wr ni hit
  rw [num];rfl

theorem no_blind (co : H.X.co d w) (next : ∀ x, H.X.co d x → ¬H.X.co x w)
    (obj : (H.X.wv d).obj) (blind : ¬H.X.Reads w) : False := by
  obtain ⟨wd,wr,⟨κ,b⟩,hd,hw⟩ := H.ok.wf.co_wf _ _ co
  have ne : d≠w := by rintro rfl;exact H.ok.wf.co_irrefl _ co
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.co_cycle co (H.ok.wf.co_init _ _ init wd ⟨_,hw,hd⟩ ne.symm)
  obtain ⟨t,who,_⟩ := H.by_thread ni
  rcases H.three t with ht|ht|ht
  · exact blind (Prepare.no_blind V.F ht who co obj
      (fun _ _ other wh _ => V.payload other wh))
  · rcases H.address_tag who hw with rfl|tag
    · by_cases ini : H.X.IsInit d
      · rw [initial_value ini hd] at obj
        cases b with
        | heap m j =>
          change (match S.init m j with | some n => Val.num n.val | none => .leftover).obj=true at obj
          split at obj <;> cases obj
        | _ => cases obj
      obtain ⟨_,num⟩ := V.global_num wd ini hd
      rw [num] at obj
      cases obj
    change κ=some t.1.val at tag
    rw [tag,ht] at hw hd
    exact (V.written ni wr hw).overwrite co next obj ⟨wr,blind⟩ ni hd hw
  exact blind (Combine.no_blind V.F V.supply V.U V.all ht who co obj
    (fun _ _ other wh _ => V.payload other wh))

theorem no_local (hs : H.X.strong e) (hl : H.X.In e l) : H.X.space l≠.local := by
  have acc : ∃ op,op ∈ H.X.acc? e := by
    cases he : H.X.ev e with
    | init => simp [strong,scope?,acc?,he] at hs
    | unit => simp [acc?,he]
    | own t r k x =>
      cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢
  obtain ⟨op,h⟩ := acc
  obtain ⟨ni,mem⟩ := acc_mem h
  obtain ⟨t,who,_⟩ := H.by_thread ni
  rcases H.three t with ht|ht|ht
  · exact (Prepare.sound V.F ht who).nonlocal hl
  · obtain ⟨κ,b⟩ := l
    rcases H.address_tag who hl with rfl|tag
    · rw [H.graph.space];intro h;cases h
    change κ=some t.1.val at tag
    rw [tag,ht] at hl ⊢
    rcases V.place ni mem hl with safe|⟨sp,_⟩
    · exact safe.nonlocal V.fed ni mem hl hs
    rw [sp];simp
  exact (Combine.sound V.F V.supply V.U ht (V.all t) who).nonlocal hl

theorem no_outside (done : S.prog.Complete H.runs) : ¬H.X.OutsideLifetime := by
  rintro ⟨e,⟨κ,b⟩,remote|⟨_,i,r,_,hc⟩,bad⟩
  · have ni := remote.not_init
    obtain ⟨t,who,_⟩ := H.by_thread ni
    rcases H.three t with ht|ht|ht
    · exact (Prepare.sound V.F ht who).lifetime ht who _ remote
    · have hl := remote.2.1
      have place := remote.2.2.1
      rcases H.address_tag who hl with rfl|tag
      · rw [H.graph.space] at place
        rcases place with sp|sp <;> cases sp
      change κ=some t.1.val at tag
      rw [tag,ht] at hl remote place bad
      rcases V.place ni remote.1 hl with safe|⟨sp,_⟩
      · exact bad (safe.lifetime done remote)
      simp [sp] at place
    exact (Combine.sound V.F V.supply V.U ht (V.all t) who).lifetime _ remote
  unfold asyncOp at hc
  cases h : H.X.ev i with
  | own t q k x =>
    rw [h] at hc
    cases x <;> simp at hc
    subst_vars
    exact H.no_request h
  | _ => rw [h] at hc; contradiction

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.no_outside
#print axioms Lachesis.FA4SplitContext.Verification.no_blind
