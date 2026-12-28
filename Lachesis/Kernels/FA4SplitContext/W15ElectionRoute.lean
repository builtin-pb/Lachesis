import Kernels.FA4SplitContext.W15Rounds
import Proofs.Kit.Warp.Later

/-! # Walking to a given offer, including after a failed step

A checkpoint follows actual issued records from the first branch. The
ordinal advances at a meeting, including at a refused meeting. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i k j : Nat} {o : Offer} {ins : Offers}
  {s z : State} {r : Record}

inductive Reached (H : History c S p f a) (t : S.Thread) : Nat → State → Prop where
  | start {s : State} : At (fun _ => True) s 31 3
      (Tile.baseRegs c t.2.2.val t.2.1.val 15) → Reached H t 33 s
  | more {j : Nat} {s z : State} {r : Record} : Reached H t j s → (H.runs t)[j]? = some r →
      Next (S.prog.env t) s r z → Reached H t (j+1) z

theorem Reached.defined (x : Reached H t j s) (ht : t.1.val=1) :
    Check.Defined s ∧ Tile.body s.pc := by
  induction x with
  | @start s hs =>
    refine ⟨?_,by rw [hs.pc]; rfl⟩
    intro d hd
    rw [hs.pc] at hd
    change d ∈ [1,2,3,33,34,35] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,hs.kn rfl⟩
  | more _ _ h ih =>
    exact ⟨Check.advance H ht ih.1 h ih.2,Tile.inside H ht h ih.2⟩

structure Journey (H : History c S p f a) (t : S.Thread) (m i : Nat) (o : Offer)
    (j : Nat) (s : State) : Prop where
  ht : t.1.val = 1
  hw : t.2.2.val/32 = 15
  rtc : Reached H t j s
  le : j ≤ i
  tail : ∃ y, Issues (S.prog.env t) s ((H.runs t).drop j) y
  target : ∃ k d ins, ownAt H.runs t i k d = some (.meet ((S.prog.env t).meet full m) o ins)

theorem met (H : History c S p f a) (ht : t.1.val=1) (step : Next (S.prog.env t) s r z)
    {l} (h : MeetR r l o ins) :
    (Tile.lineAt s.pc).2.mask.isSome ∧ o.site = s.pc := by
  have valid {y w : State} {q : Record} (he : y.pc = s.pc) (v : Valid (S.prog.env t) y q w)
      (h : MeetR q l o ins) : (Tile.lineAt s.pc).2.mask.isSome ∧ o.site = s.pc := by
    obtain ⟨g,b,code,facts⟩ := stepFacts v
    rw [←he,(Tile.line_of H ht code).2]
    exact ⟨(facts.meet _ _ _ h).1,(facts.meet _ _ _ h).2.2.2.1⟩
  rcases step with v|bad
  · exact valid rfl v h
  cases bad with
  | error => simp [MeetR,fail_at] at h
  | @unset _ _ _ _ full _ _ _ _ v _ => exact valid (y:={s with regs:=full}) rfl v (by simpa [MeetR,fail_at] using h)

variable (P : Journey H t m i o j s)
include P

theorem Journey.limit : s.meets ≤ m := by
  obtain ⟨_,run⟩ := P.tail
  obtain ⟨k,d,ins,hit⟩ := P.target
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp (id hit)
  have at_ : ((H.runs t).drop j)[i-j]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le P.le]; exact hr
  obtain ⟨_,_,le,_,eq⟩ := (later_meets run).2 _ _ _ (meetIn_of_mem (List.mem_of_getElem? at_)
    (show MeetR r ((S.prog.env t).meet full m) o ins from ⟨k,d,hx⟩))
  rw [History.meet,History.meet] at eq
  exact le.trans_eq (Loc.meet.inj (Prod.mk.inj eq).2).2.2.2.symm

theorem Journey.one :
    ∃ r z, (H.runs t)[j]? = some r ∧ Next (S.prog.env t) s r z ∧
      ((s.meets = m ∧ (Tile.lineAt s.pc).2.mask.isSome ∧ o.site = s.pc) ∨
        Journey H t m i o (j+1) z) := by
  obtain ⟨y,run⟩ := P.tail
  obtain ⟨k,d,ins,hit⟩ := P.target
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp (id hit)
  have lt := P.le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  rw [List.drop_eq_getElem_cons lt] at run
  obtain ⟨z,step,rest⟩ := run
  have at_ := List.getElem?_eq_getElem lt
  refine ⟨_,_,at_,step,?_⟩
  rcases P.le.eq_or_lt with rfl|hi
  · cases Option.some.inj (hr.symm.trans at_)
    have meeting : MeetR _ ((S.prog.env t).meet full m) o ins := ⟨k,d,hx⟩
    obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance step meeting
    rw [History.meet,History.meet] at eq
    exact .inl ⟨(Loc.meet.inj (Prod.mk.inj eq).2).2.2.2.symm,met H P.ht step meeting⟩
  exact .inr ⟨P.ht,P.hw,.more P.rtc at_ step,hi,⟨y,rest⟩,P.target⟩

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Journey.one
