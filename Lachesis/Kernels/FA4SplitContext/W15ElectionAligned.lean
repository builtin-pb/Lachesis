import Kernels.FA4SplitContext.W15ElectionPass
import Kernels.FA4SplitContext.W15ElectionData
import Kernels.FA4SplitContext.W15ElectionBegin

/-! # Two lanes targeting the same ordinal walk to the same site

The inner induction decreases the distance to the two target records.
The outer induction establishes agreement of the offers used at each
strictly earlier ordinal. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i i' j j' : Nat} {o o' : Offer}
  {s z s' z' : State} {r r' : Record}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
private theorem bank_join {pc : Nat} (lo : 370 ≤ pc) (hi : pc < 742) :
    bank (joinAt pc) = bank pc := by
  have all : (List.range' 370 372).all (fun p => bank (joinAt p) == bank p) := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_range'_1.mpr ⟨lo,hi⟩))

theorem Steps.next_pair (all : ∀ t,H.Present t) (prior : Earlier H t.2.1.val m)
    (P : Steps H t u m i i' o o' j j' s s' r r' z z')
    (direct : joinAt s.pc=s.pc) :
    Paired H t u m i i' o o' (j+1) (j'+1) z z' := by
  have go := (P.left.moving direct).2.2
  obtain ⟨_,_,mem,keep⟩ := Tile.decoded_step H P.left.ht P.step
  obtain ⟨_,_,_,keep'⟩ := Tile.decoded_step H P.right.ht P.step'
  rw [←P.pc] at keep'
  have ready := go _ mem
  obtain ⟨a,b⟩ := P.left.sealed P.step P.rest
  simp only [progress,Bool.or_eq_true,Nat.beq_eq,a,b,false_or,or_self,Bool.and_eq_true,
    Nat.ble_eq,Nat.blt_eq] at ready
  obtain ⟨⟨lo,hi⟩,regs⟩ := ready
  have eq := P.direction direct
  obtain ⟨num,issue⟩ := P.clock direct
  refine ⟨⟨P.rest,lo,hi,P.left.stays P.step⟩,
    ⟨P.rest',eq ▸ lo,eq ▸ hi,P.right.stays P.step'⟩,P.cta,eq,num,?_⟩
  intro d hd
  have ok := List.all_eq_true.mp regs _ hd
  split at ok
  · exact P.produce all prior issue ok
  rename_i neg
  have ne := mt List.contains_iff_mem.mpr neg
  obtain ⟨v,a,b⟩ := P.bankEq _ (List.contains_iff_mem.mp ok)
  exact ⟨v,(keep d ne).trans a,(keep' d ne).trans b⟩

theorem Paired.sites (all : ∀ t,H.Present t) (prior : Earlier H t.2.1.val m)
    {j j' : Nat} {s s' : State} (P : Paired H t u m i i' o o' j j' s s') :
    o.site=o'.site := by
  by_cases d : joinAt s.pc=s.pc
  · rcases P.decompose d with same|⟨r,r',z,z',step⟩
    · exact same
    exact Paired.sites all prior (step.next_pair all prior d)
  obtain ⟨k,y,L,_,lt,pc,meets,regs⟩ := P.left.joined
  obtain ⟨k',y',R,_,lt',pc',meets',regs'⟩ := P.right.joined
  have left := lt d
  have right := lt' (by rw [←P.pc]; exact d)
  have Q : Paired H t u m i i' o o' k k' y y' := by
    refine ⟨L,R,P.cta,by rw [pc,pc',P.pc],by rw [meets,meets',P.num],?_⟩
    intro d hd
    have h : bank y.pc = bank s.pc := by
      rw [pc]
      exact bank_join P.left.low P.left.high
    rw [h] at hd
    obtain ⟨v,a,b⟩ := P.bankEq d hd
    exact ⟨v,(regs d hd).trans a,(regs' d (P.pc ▸ hd)).trans b⟩
  exact Paired.sites all prior Q
termination_by i-j
decreasing_by
  · have := step.rest.le; omega
  · have := L.le; omega

theorem aligned (all : ∀ t,H.Present t) {x m : Nat} : Earlier H x m := by
  induction m with
  | zero => intro t ht hx hw n h; omega
  | succ m ih =>
    intro t ht hx hw n hn i k j o ins hit l w hw'
    have prev := ih
    rcases Nat.lt_succ_iff.mp hn |>.eq_or_lt with rfl|lt
    · obtain ⟨u,i',k',j',ans,hit',lane⟩ := (H.issued.2.1 _ _ _ _ _ _ _ hit l w).mp hw'
      obtain ⟨same,cta,warp⟩ := Combine.peer (t:=t) (H:=H) hit'
      have eq : (S.prog.env t).meet full n = (S.prog.env u).meet full n := by
        rw [History.meet,History.meet,same,cta,warp]
      rw [eq] at hit'
      rcases lt_or_ge n 6 with small|high
      · exact (early all (same.trans ht) (warp.trans hw) small hit').trans (early all ht hw small hit).symm
      obtain ⟨q,s,P,a⟩ := starting all (same.trans ht) (warp.trans hw) high hit'
      obtain ⟨q',s',R,b⟩ := starting all ht hw high hit
      have S : Paired H u t n i' i w o q q' s s' := by
        refine ⟨⟨P,by rw [a.pc],by rw [a.pc]; decide,a.kn rfl⟩,
          ⟨R,by rw [b.pc],by rw [b.pc]; decide,b.kn rfl⟩,cta,
          a.pc.trans b.pc.symm,a.mt.trans b.mt.symm,?_⟩
        intro d hd
        rw [a.pc] at hd
        change d ∈ [1] at hd
        simp at hd
        subst d
        exact ⟨_,a.kn rfl,(b.kn rfl).trans (congrArg some cta.symm)⟩
      rw [←hx,←cta] at prev
      exact S.sites all prev
    exact prev ht hx hw lt hit l w hw'

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.aligned
