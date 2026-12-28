import Kernels.FA4SplitContext.MatrixPhase

/-! # The phase of a visible operation

Follow the actual instruction prefix. At phase one the lane has
already passed a synchronization and every earlier arrival is in
phase zero. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}


structure Standing (H : History c S p f a) (t : S.Thread) (i : Nat) (s : State) : Prop where
  body : Tile.body s.pc
  guards : Live.Known Visit.gates (t.2.2.val/32) s
  regs : Live.Known syncRegs (t.2.2.val/32) s
  ok : allowed (t.2.2.val/32) (region s.pc)
  past : Prior H t i (rank (t.2.2.val/32) (region s.pc))

theorem limit (b : body s.pc) (H : History c S p f a) (ht : t.1.val = 1)
    (next : Next (S.prog.env t) s r z) : s.pc < 5309 := by
  have := (decoded_step H ht next).1
  simp only [body,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at b
  omega

theorem Standing.advance (h : Standing H t i s) (ht : t.1.val = 1)
    (next : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (small : z.pc < 5309) : Standing H t (i+1) z := by
  have lim := (limits H ht).2
  obtain ⟨ok,num⟩ := move H ht h.guards next (limit h.body H ht next) small h.ok
  refine ⟨inside H ht next h.body,
    Live.propagate H ht Visit.closed (Visit.births (by omega)) h.body h.guards next,
    Live.propagate H ht syncClosed (syncBirth (by omega)) h.body h.regs next,ok,?_,?_⟩
  · intro j lt m seen
    rw [num]
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|early
    · rcases step H ht h.body h.regs next with free|⟨w,u,site,rfl⟩
      · exact (seen.used hr ht free).elim
      rw [seen.pc hr,(selected h.ok site).2.1]
      exact Nat.lt_succ_self _
    exact (h.past.below _ early _ seen).trans_le (Nat.le_add_right _ _)
  intro one
  rw [num] at one
  by_cases active : visiting s.pc
  · rw [if_pos active] at one
    exact ⟨i,Nat.lt_succ_self _,prior_sync ht next hr small active (by omega)⟩
  rw [if_neg active] at one
  obtain ⟨j,lt,hit⟩ := h.past.early one
  exact ⟨j,by omega,hit⟩

variable {e : H.E}

private theorem current {s u : State} {j : Nat} (ht : t.1.val = 1)
    (run : Issues (S.prog.env t) s ((H.runs t).drop j) u)
    (pos : Standing H t j s)
    (hr : (H.runs t)[i]? = some r) (le : j ≤ i) :
    ∃ s z, Standing H t i s ∧ Next (S.prog.env t) s r z := by
  have len := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  rw [List.drop_eq_getElem_cons len] at run
  obtain ⟨z,next,rest⟩ := run
  rcases le.eq_or_lt with rfl|lt
  · cases Option.some.inj ((List.getElem?_eq_getElem len).symm.trans hr)
    exact ⟨s,z,pos,next⟩
  have small : z.pc < 5309 := by
    have h : j+1 < (H.runs t).length := Nat.lt_of_le_of_lt lt (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons h] at rest
    obtain ⟨_,step',_⟩ := rest
    exact limit (inside H ht next pos.body) H ht step'
  exact current ht rest (pos.advance ht next (List.getElem?_eq_getElem len) small) hr lt
termination_by i-j

theorem clean (q : Seed.Quiet r) : FreeAt 2 r := by
  refine ⟨?_,by simp [q.1]⟩
  intro st hst x hx κ b mem
  rcases q.2 st hst x hx _ mem with ⟨_,_,he⟩|⟨_,_,_,_,he⟩ <;> cases he

theorem standing (F : Frame H) (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some r) (use : ¬Seed.Quiet r) :
    ∃ s z, Standing H t i s ∧ Next (S.prog.env t) s r z := by
  obtain ⟨s,z,hs,le,go⟩ := Seed.boot F ht ev (by
    intro w hw
    cases Option.some.inj (hr.symm.trans hw)
    exact use)
  refine current ht go ⟨by rw [hs.pc]; rfl,Visit.seed hs.pc hs.kn,syncSeed hs.pc hs.kn,
    by rw [hs.pc]; rfl,?_⟩ hr le
  rw [hs.pc]
  refine ⟨?_,fun bad => by contradiction⟩
  intro j lt n hit
  obtain ⟨s,u,w,h,_,_⟩ := id hit
  have vis := H.visible_before ev (lt.trans_le le) h
  obtain ⟨_,he⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨_,_,_,ge,_⟩ := Seed.boot F ht he (by
    intro r hr'
    cases Option.some.inj (hr'.symm.trans h)
    exact fun q => hit.used h ht (clean q))
  omega

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.standing
