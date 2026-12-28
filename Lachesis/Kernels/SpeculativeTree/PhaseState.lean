import Kernels.SpeculativeTree.PhaseAlu
import Kernels.SpeculativeTree.PhaseMove
import Kernels.SpeculativeTree.FinalTail

/-! # State at an observed record after a CTA wait -/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3=2)
  {s z : State} {r : Record} {pc i j m : Nat} {v : Told}

set_option maxRecDepth 8192 in
private theorem nz : ∀ p < 680, (live p).contains 0 = false := by decide +kernel

include H ht

theorem exit (h : Next (S.prog.env t) s r z) (hp : s.pc = 679) :
    r = ⟨[[.exit]],[]⟩ ∧ z.pc = (S.prog.env t).code.length := by
  have line : (S.prog.env t).code[s.pc]? = some (none,.exit) := by
    rw [hp,(H.final_text ht).code rfl]; rfl
  rcases h with val|f
  · obtain ⟨rfl,rfl⟩ := valid_exit line val
    exact ⟨rfl,rfl⟩
  · exact (f.noStep.2 _ _ (valid_of (told:=.all) (pick:=.all) line rfl)).elim

def StateAt (t : S.Thread) (s : State) :=
  26 ≤ s.pc ∧ s.pc ≤ 679 ∧ Registers t.2.2.val s

theorem move (here : StateAt t s) (h : Next (S.prog.env t) s r z)
    (go : ¬Exited (S.prog.env t) z) :
    StateAt t z ∧
    (∀ p m v, r = Dispatch.Bar.arrival (S.prog.env t) p m v → p ∈ zone z.pc) ∧
    ((¬ ∃ p m v, r = Dispatch.Bar.arrival (S.prog.env t) p m v) →
      ∀ k ∈ zone s.pc, k ∈ zone z.pc) := by
  have g : z.pc ≠ (S.prog.env t).code.length :=
    fun he => go (by rw [Exited,he,List.getElem?_eq_none (by omega)])
  obtain ⟨lo,hi,reg⟩ := here
  rcases hi.lt_or_eq with hi|eq
  case inr => exact (g (exit H ht h eq).2).elim
  have txt := H.final_text (t:=t) ht
  have code := txt.code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
  obtain ⟨g',i,line⟩ : ∃ g' i, finalText.line s.pc = (g',i) := ⟨_,_,rfl⟩
  rw [line] at code
  obtain ⟨form,_,cert⟩ := certificate lo hi line
  obtain ⟨next,keep⟩ := forward code form h g
  obtain ⟨⟨⟨lz,hz⟩,zones⟩,regs⟩ := cert _ next
  refine ⟨⟨lz,hz,?_⟩,?_,?_⟩
  · intro d hd
    rcases regs d hd with eq|⟨yes,no⟩
    · exact computed_value txt h reg ((H.thread_lt t).2.2 ht).2 eq
        (by rintro rfl; exact Bool.false_ne_true ((nz _ (Nat.lt_succ_of_le hz)).symm.trans (List.contains_iff_mem.mpr hd)))
    · exact (keep _ no).trans (reg _ yes)
  · rintro p m v rfl
    obtain ⟨hb,rfl⟩ := arrived H code h
    rwa [ite_eq_left hb] at zones
  · intro no
    rwa [ite_eq_right (fun hb => no (after_bar H code hb h g))] at zones

open Chunk.Raw Warp
open private head from Kernels.SpeculativeTree.FinalInitial in
private theorem begin_at {e : H.E} {k y}
    (he : H.X.ev e = .own t (t,i) k y)
    (hb : (H.runs t)[j]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v))
    (lt : j < i) (hr : (H.runs t)[i]? = some r) :
    28 ≤ j ∧ ∃ s z, StateAt t s ∧ Issues (S.prog.env t) s ((H.runs t).drop 28) z := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  obtain ⟨cl,hp,w,kn⟩ := head ht P
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have cut : i < P.cut ∨ 28 ≤ P.cut := by
    by_contra! bad
    have hx := List.getElem?_eq_getElem (bad.1.trans_lt hi)
    apply P.short _ hx
    refine ⟨supplied_before he bad.1 hx,?_,trivial⟩
    intro l o a eq
    obtain ⟨l',o',a',hit⟩ := at_cut P (hx.trans (congrArg some eq))
      (l:=l) (o:=o) (a:=a) ⟨0,0,rfl⟩
    exact (cl _ bad.2).2 _ _ _ hit
  have lo : 28 ≤ j := by
    by_contra! h
    have miss := (cl _ h).2
    rw [Option.some.inj ((P.agree _ (by omega)).symm.trans hb)] at miss
    exact miss _ _ _ ⟨0,0,rfl⟩
  obtain ⟨z,run⟩ := issues_at_cut P (i:=28) (by omega)
  refine ⟨lo,_,z,⟨hp.ge,by omega,?_⟩,run⟩
  intro d hd
  rw [hp] at hd
  have : d = 15 := List.mem_singleton.mp (show d ∈ [15] from hd)
  subst d
  exact kn (v:=t.2.2.val) rfl

theorem state_at {e : H.E} {k y}
    (he : H.X.ev e = .own t (t,i) k y)
    (hb : (H.runs t)[j]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v))
    (lt : j < i) (hi : H.barIndex t i = H.barIndex t j + 1)
    (hr : (H.runs t)[i]? = some r) :
    ∃ s z, StateAt t s ∧ pc ∈ zone s.pc ∧ Next (S.prog.env t) s r z := by
  obtain ⟨lo,s,z,first,run⟩ := begin_at H ht he hb lt hr
  obtain ⟨T,start,_,_,get⟩ := AllReduce.Track.extend (good:=fun _ => True) run
    (fun _ _ => trivial) none (by simp)
  have run (d : Nat) (hd : 28+d ≤ i) :
      ∃ a, (H.runs t)[28+d]? = some a ∧ Next (S.prog.env t) (T.state d) a (T.state (d+1)) := by
    have h := List.getElem?_eq_getElem (hd.trans_lt (List.getElem?_eq_some_iff.mp hr).1)
    exact ⟨_,h,(get (i:=d) (by rw [List.getElem?_drop]; exact h)).2⟩
  have claim (d : Nat) (hd : 28+d ≤ i) :
      StateAt t (T.state d) ∧ (j < 28+d → pc ∈ zone (T.state d).pc) := by
    induction d with
    | zero => exact ⟨start.symm ▸ first,by omega⟩
    | succ d ih =>
      obtain ⟨here,gate⟩ := ih (by omega)
      obtain ⟨a,ha,step⟩ := run d (by omega)
      obtain ⟨_,_,succ⟩ := run (d+1) hd
      obtain ⟨state,yes,no⟩ := move H ht here step (Last.Raw.live succ)
      refine ⟨state,fun h => ?_⟩
      rcases (show j ≤ 28+d by omega).lt_or_eq with le|rfl
      · apply no _ _ (gate le)
        rintro ⟨p,m,v,rfl⟩
        have x := H.barIndex_lt t ⟨pc,_,_,hb⟩ le
        have y := H.barIndex_lt t ⟨p,m,v,ha⟩ (show 28+d < i by omega)
        omega
      · exact yes _ _ _ (Option.some.inj (ha.symm.trans hb))
  have eq : 28+(i-28) = i := by omega
  obtain ⟨h,g⟩ := claim (i-28) eq.le
  exact ⟨_,_,h,g (by omega),(get (i:=i-28) (by rw [List.getElem?_drop,eq]; exact hr)).2⟩

end Lachesis.SpeculativeTree.Phase
