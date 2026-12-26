import Kernels.GemmFp4.CellStage
import Kernels.GemmFp4.PoolDone

/-! # Events at a Tensor Memory cell -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
include a h hr hx ad


def CellGrant (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Nat) (e : E) : Prop :=
  ∃ (t : Thread ℓ) (m : Nat) (c : Slot) (y : Val), t.2.val = 0 ∧ pair t = u/2 ∧ rank t = 0 ∧
    (tape t (wins ℓ t))[m]? = some c ∧ c.spot = grantAt ∧ name e = .own t m 3 0 ∧
    X.ev e = .own t (t,m) 3 (.acc ⟨bothSides (pair t),.rmw .weak (.alloc 0 16) none y⟩)

def CellFree (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (u : Nat) (e : E) : Prop :=
  ∃ (t : Thread ℓ) (m : Nat) (c : Slot) (y : Val), t.2.val = 0 ∧ t.1.val = u ∧
    (tape t (wins ℓ t))[m]? = some c ∧ c.spot = farewell t 881 ∧ name e = .own t m 2 1 ∧
    X.ev e = .own t (t,m) 2 (.acc ⟨rectangle t.1 0 128 512,.rmw .weak (.dealloc (rank t) 0 16) none y⟩)

def CellUse (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) : Prop :=
  ∃ g b, X.ev e = .unit g b ∧ moves b.op

theorem cell_record (lead : t.2.val = 0) (even : rank t = 0) (slot : (tape t (wins ℓ t))[m]? = some c)
    (op : c.op.isSome) (site : c.spot = grantAt) (lt : m < (runs t).length) :
    ∃ y, ownAt runs t m 3 0 = some (.acc ⟨bothSides (pair t),.rmw .weak (.alloc 0 16) none y⟩) := by
  obtain ⟨r,s,z,row,ok,took⟩ := (Window.full hx).passed h a hr ad lt le_rfl slot op
  rw [site] at took
  obtain ⟨told,key,b,cs,late,map,_,_,eq⟩ := (take_record h (by simp [kind,lead]) took).2 (.inl ok)
  have give : ownAt runs t m 2 0 = some (.acc ⟨[.alloc (2 * pair t) 2],
      .rmw .weak (.alloc b 16) (some (.wait (.room 16))) (told.own 2)⟩) := by
    rw [ownAt,row,Option.bind_some,eq]
    simp only [ite_eq_left lead,even]
    rfl
  obtain ⟨w,ev⟩ := hx.own_event give
  have grant : Takes X (2*pair t) w :=
    ⟨⟨by simp [IsInit,ev],by rw [Writes,acc?,ev]; rfl,by simp [Exec.In,fp,ev,Ev.fp]⟩,b,by rw [upd?,acc?,ev]; rfl⟩
  have base := (grant_value a h hr hx ad grant).2
  have zero : b = 0 := by simpa [upd?,acc?,ev] using base
  subst b
  obtain ⟨ss,ls,hs,hl,rfl⟩ := map lead even
  rw [mapped_pair h hs hl] at eq
  refine ⟨told.own 4,?_⟩
  rw [ownAt,row,Option.bind_some,eq]
  simp only [ite_eq_left lead,even]
  rfl

include named in
theorem cell_event (hi : ¬X.IsInit e) (hm : X.IsMemOp e) (mem : X.In e (.cell u i n)) :
    CellUse X e ∨ CellGrant X name u e ∨ CellFree X name u e := by
  cases ev : X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | unit g b =>
    rcases unit_kind a h hr hx ad ev with mv|⟨_,_,eq,_⟩
    · exact .inl ⟨_,_,ev,mv.1⟩
    rw [Exec.In,fp,ev] at mem
    change Loc.cell u i n ∈ b.fp at mem
    rw [eq] at mem
    obtain ⟨_,_,bad⟩ := mem_bytes.mp mem
    cases bad
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨m,j,rfl,nm,at_⟩ := Prog.own_name named ev
      obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp at_
      have lt := (List.getElem?_eq_some_iff.mp row).1
      simp only [Exec.In,fp,ev,Ev.fp] at mem
      obtain ⟨d,slot,op,_,_,_,_,_⟩ := (Window.full hx).touched h a hr ad lt.le row (Touch.own hit mem)
      obtain ⟨r',s,z,row',ok,run⟩ := (Window.full hx).passed h a hr ad lt le_rfl slot op
      obtain rfl := Option.some.inj (row.symm.trans row')
      have made : Made t (wins ℓ t) d.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
      have line : d.spot.pc ∈ tensorLines := by
        by_contra miss
        obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨ls,o⟩ := b
        cases outside_tensor h made run miss st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hb) with
        | data soft => exact (soft _ mem).soft.elim
        | word => simp at mem
        | sync count => cases List.mem_singleton.mp mem; exact count.elim
        | cells _ _ _ site => exact miss site
        | _ => cases List.mem_singleton.mp mem
      obtain ⟨zero,site|tail⟩ := (steps_iff line).mp made
      · rw [site] at run
        obtain ⟨lead,even,rfl,rfl⟩ := grant_stage h zero run hit mem
        obtain ⟨y,record⟩ := cell_record a h hr hx ad lead even slot op site lt
        rw [ownAt,row,Option.bind_some,hit] at record
        cases record
        exact .inr (.inl ⟨t,m,d,_,lead,(bothSides_mem.mp mem).1.symm,even,slot,site,nm,ev⟩)
      obtain ⟨pc,line,site⟩ : ∃ pc, (pc = 872 ∨ pc = 881) ∧ d.spot = farewell t pc := by
        rcases tail with l|l
        · exact ⟨_,.inl rfl,l⟩
        exact ⟨_,.inr rfl,l⟩
      rw [site] at run
      obtain ⟨lead,rfl,rfl,rfl,w,rfl⟩ := free_stage h zero line run hit mem
      exact .inr (.inr ⟨_,_,_,_,lead,(cell_rectangle.mp mem).1.symm,slot,site,nm,ev⟩)
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at hm

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.cell_event
