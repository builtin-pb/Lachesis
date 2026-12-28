import Kernels.SpeculativeTree.LooseAccept
import Kernels.SpeculativeTree.LooseLoad
import Kernels.SpeculativeTree.LooseRoot
import Kernels.SpeculativeTree.Publish

/-! # Confinement for every finite prefix, even with cyclic links -/

namespace Lachesis.SpeculativeTree.Loose
open Front Lachesis.Flow History

variable {S : Launches} {t : S.Thread} {T : Unchecked (S:=S) t}
  {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
  {b j r s k : Nat}

include H

private theorem endWalk (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    (hd : j < (calls (t.1.val/3)).depth) (hr : r < 2^32) (hs : s < 2^32)
    (P : T.Walk k k 110 0 (last (calls (t.1.val/3)) b j r s) []) :
    Advances T (calls (t.1.val/3)) b k := by
  let x := calls (t.1.val/3)
  obtain ⟨rs,W,F⟩ := H.publish_fields ht hb hr hs (fun _ _ => trivial) hd P
  obtain ⟨first,W⟩ := W.trigger (H.walk_text (t:=t) ht) rfl rfl
  refine ⟨k+22,132,[],_,by omega,W,
    ((Confinement.args _ _ _).append ?_).append (Confinement.one (.trigger first) _),.tail⟩
  intro j' w hw
  rcases F.1 _ _ hw with ⟨_,_,_,_,_,_,_,rfl⟩|⟨a,i,v,m,rfl⟩
  · exact .read _ _
  have bound := hb.trans_le (H.inputs t.1).sizes.2.1
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .write (by simp) hb _
  all_goals exact .write (by simp) (by change _ < 3072; omega) _

private theorem through (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    {pc : Nat} {regs : Regs} (A : Ready (calls (t.1.val/3)) b pc regs)
    (P : T.Walk k k pc 0 regs []) (tail : pc ≠ 132) :
    Advances T (calls (t.1.val/3)) b k := by
  have h := H.walk_text (t:=t) ht
  cases A with
  | parent hd hr hs => exact nextChild h hd hr hs P
  | child hd hr hs => exact score h hd hr hs P
  | accept hd hr => exact accept H ht hb hd hr P
  | reject hd hr hs hq => exact reject H ht hd hr hs hq P
  | stopped hd hr hs => exact stop h hd (H.inputs t.1).depth.2.1 hr hs P
  | last hd hr hs => exact endWalk H ht hb hd hr hs P
  | tail => contradiction

private theorem at_step (ht : t.1.val%3 = 0) (hb : b < (calls (t.1.val/3)).size)
    {pc : Nat} {regs : Regs} (A : Ready (calls (t.1.val/3)) b pc regs)
    (P : T.Walk k k pc 0 regs []) {i : Nat} (hi : k ≤ i)
    (live : ∀ j ≤ i, ¬Exited (S.prog.env t) (T.state j)) :
    T.recd i = ⟨[],[]⟩ ∨ Confined (S:=S) (calls (t.1.val/3)) t (T.recd i) := by
  generalize hlen : i-k = len
  induction len using Nat.strong_induction_on generalizing k pc regs with
  | ind len ih =>
    by_cases tail : pc = 132
    · subst pc
      have W := P.exit (H.walk_text (t:=t) ht) rfl rfl
      have lt : i < k+1 := by
        by_contra! hz
        apply live (k+1) hz
        rw [Exited,W.here.pc,List.getElem?_eq_none le_rfl]
      obtain rfl : i = k := by omega
      rw [(W.path.record (by exact List.mem_singleton_self _)).2.2]
      exact .inr .exit
    obtain ⟨j,z,u,rs,jk,W,F,B⟩ := through H ht hb A P tail
    rcases Nat.lt_or_ge i j with lt|ge
    · exact ((W.path.at_step hi lt).2).imp_right (F _ _)
    exact ih (i-j) (by omega) B W.resume ge rfl

theorem bounded (ht : t.1.val%3 = 0) (start : T.state 0 = (S.prog.env t).start)
    (i : Nat) (live : ∀ j ≤ i, ¬Exited (S.prog.env t) (T.state j)) :
    T.recd i = ⟨[],[]⟩ ∨ Confined (S:=S) (calls (t.1.val/3)) t (T.recd i) := by
  have W := H.walk_branch (T:=T) start (fun _ _ => trivial) ht
  rcases Nat.lt_or_ge i (entryStep t+22) with lt|ge
  · exact ((W.path.at_step (Nat.zero_le _) lt).2).imp_right (Confinement.entry _ _)
  by_cases hb : request t < (calls (t.1.val/3)).size
  · rw [if_pos hb] at W
    obtain ⟨j,z,u,rs,_,P,F,B⟩ := Loose.start H ht hb W.resume
    rcases Nat.lt_or_ge i j with lt|ge'
    · exact ((P.path.at_step ge lt).2).imp_right (F _ _)
    exact at_step H ht hb B P.resume ge' live
  rw [if_neg hb] at W
  have W := W.exit (H.walk_text (t:=t) ht) rfl rfl
  have lt : i < entryStep t+22+1 := by
    by_contra! hz
    apply live _ hz
    rw [Exited,W.here.pc,List.getElem?_eq_none le_rfl]
  obtain rfl : i = entryStep t+22 := by omega
  rw [(W.path.record (List.mem_append_right _ (List.mem_singleton_self _))).2.2]
  exact .inr .exit

end Lachesis.SpeculativeTree.Loose
#print axioms Lachesis.SpeculativeTree.Loose.bounded
