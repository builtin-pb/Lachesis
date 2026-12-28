import Kernels.FA4SplitContext.InitFront
import Kernels.FA4SplitContext.PreparePath

/-! # The launch prefix common to all forward roles

Deliberately stop at the first register-only instruction after the
second CTA synchronization. A proof about a later event can therefore
require every earlier read and every earlier meeting to be visible.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

def cutoff : Entry L where
  pc := 178
  shape _ out := out = ⟨[],[]⟩
  reply _ := False

private theorem at_roles {L : Type} {e : Env Reg L} {n m tid x w : Nat}
    {c : FA4SplitContext.Call} (text : OfText e forward.line 5309 0) :
    Walk e (n+1) 178 m (initialized c tid x w) [cutoff] := by
  refine act text rfl rfl (fun s hs => ?_) ?_
  · exact alu_can text hs rfl rfl ((gives_apply rfl).mpr rfl)
  rintro s out z hs h
  have h' := alu_did text hs rfl rfl h
  exact ⟨h'.1,nofun⟩

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

def firstSteps (c : FA4SplitContext.Call) (t : S.Thread) (w : Nat) :=
  start :: (arguments c t ++ broadcasts (S.prog.env t) w)

noncomputable def startup (c : FA4SplitContext.Call) (f : Launched) (t : S.Thread) (w : Nat) :=
  firstSteps c t w ++ if w = 0 then initWork (S.prog.env t) (shared t.2.1.val)
    (Fin.ofNat 32 (f.ℓ.leader t.2.1.val 0 full)) else joinInit (S.prog.env t)

theorem startup_path (H : History c S p f a) (ht : t.1.val = 1) {w : Nat} (hw : t.2.2.val/32 = w) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 181
      (S.prog.env t).start (startup c f t w ++ [cutoff]) := by
  have lim : w < 16 := by have := (limits H ht).2; omega
  have code := text H ht
  have peers := (units H ht).1
  simp only [startup,firstSteps,List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine identify code hw lim ?_
  by_cases zero : w = 0
  · rw [zero] at hw ⊢
    rw [if_pos rfl]
    have pick := chosen H ht
    rw [hw] at pick
    exact zero_init code (setupArea H ht) pick peers (at_roles (n:=0) code)
  · rw [if_neg zero]
    exact other_init code peers (by omega) lim (at_roles (n:=111) code)

#print axioms startup_path
end Lachesis.FA4SplitContext.Tile
