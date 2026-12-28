import Kernels.FA4Backward.Main.HandleFrontRegs
import Kernels.FA4Backward.Main.MoreAvoid

/-! # No barrier, retry or other memory access after the paired free

Warp 12's number selects the two forward branches. Even a deallocation
that fails passes this number unchanged. There can be no later offer.
-/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {s z : State} {r : Record}
    {rs : List Record} {n : Nat}

private def leave (e : Env Reg Place) : Plan Place Unit Unit where
  does _ _ r _ _ _ := r = ⟨[],[]⟩ ∨ r = exitRecord
  ends _ s := Exited e s
  stops _ _ _ _ := False
  idle := ()
  idles _ _ := .inl rfl

private theorem lastLine (h : Active D t) {b : Regs} {m : Nat} :
    Go (S.prog.env t) (fun _ _ => True) (leave (S.prog.env t)) (fun _ => True) 2 3162 m b () := by
  refine Go.step h.text rfl (i:=.exit) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨u,v,act⟩ _
  change some (exitRecord,{s with pc := (S.prog.env t).code.length}) = some (r,z) at act
  cases act
  refine .inl ⟨(),(),(S.prog.env t).code.length,[],fun _ => True,.inr rfl,
    ⟨rfl,rfl,by simp [Knows],trivial⟩,?_⟩
  intro y a
  have done : Exited (S.prog.env t) y := List.getElem?_eq_none (le_of_eq a.pc.symm)
  exact .inl ⟨done,Flow.Exited.stuck done⟩

private theorem quit (h : Active D t) (site : s.pc = 1610) (warp : s.regs 38 = some 12) :
    Sim (S.prog.env t) (fun _ _ => True) (leave (S.prog.env t)) 7 s () := by
  have body : Go (S.prog.env t) (fun _ _ => True) (leave (S.prog.env t)) (fun _ => True)
      7 1610 s.meets [(38,12)] () := by
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=8) rfl ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
    refine Go.taken h.text rfl rfl (w:=1) rfl (by decide) ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
    refine Go.taken h.text rfl rfl (w:=1) rfl (by decide) ?_
    exact lastLine h
  apply body
  refine ⟨site,rfl,?_,trivial⟩
  intro k v hit
  cases List.mem_singleton.mp (Lachesis.Realizable.Layout.lookup_mem hit)
  exact warp

private theorem records {e : Env Reg Place}
    (sim : Sim e (fun _ _ => True) (leave e) n s ())
    (run : Issues e s rs z) (mem : r ∈ rs) : r = ⟨[],[]⟩ ∨ r = exitRecord := by
  induction n generalizing rs s with
  | zero => exact sim.elim
  | succ n ih =>
    rcases sim with ⟨done,no⟩|⟨_,skip,_⟩|⟨⟨a,y,can⟩,step⟩
    · cases rs with
      | nil => cases mem
      | cons b rs =>
        obtain ⟨u,actual,_⟩ := run
        exact (actual.resolve_left (no _ _)).noStep.1 done |>.elim
    · exact skip.elim
    cases rs with
    | nil => cases mem
    | cons b rs =>
      obtain ⟨u,actual,tail⟩ := run
      have good := actual.resolve_right (fun fail => fail.noStep.2 a y can)
      rcases step b u good trivial with ⟨_,⟨⟩,shape,next⟩|⟨_,stop⟩
      · rcases List.mem_cons.mp mem with rfl|later
        · exact shape
        exact ih next tail later
      exact stop.elim

theorem afterFree (h : Active D t) (site : s.pc = 1610) (warp : s.regs 38 = some 12)
    (run : Issues (S.prog.env t) s rs z) (mem : r ∈ rs) :
    Avoid r ∧ ∀ l o ins, ¬MeetR r l o ins := by
  rcases records (quit h site warp) run mem with rfl|rfl
  · refine ⟨by simp [Avoid],?_⟩
    intro l o ins hm
    obtain ⟨st,hs,_⟩ := hm.mem
    cases hs
  refine ⟨by simp [Avoid,exitRecord,Ev.fp],?_⟩
  intro l o ins hm
  obtain ⟨st,hs,he⟩ := hm.mem
  obtain rfl := List.mem_singleton.mp hs
  simp at he

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.afterFree
