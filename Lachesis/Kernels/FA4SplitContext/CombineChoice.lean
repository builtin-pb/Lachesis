import Kernels.FA4SplitContext.CombineBallot
import Proofs.Kit.Step

/-! # Recording arithmetic choices in a fixed plan

A shuffle has two quite different values. The offer is the actual
operand, perhaps one of many NaNs. The word received from its partner
is checked against a proposed warp reply. Keep *all* allowed offers and
do not constrain a shuffle by its reply until after the offer.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m W pc : Nat} {tail : List (Entry L)}
  {b : Regs} {x y : Entry L}

private theorem larger {s : State} (shape : ∀ m r, x.shape m r → y.shape m r)
    (reply : x.reply = y.reply) (meets : x.meets = y.meets)
    (h : Sim e (fun _ _ => True) (script e) n s (x :: tail)) :
    Sim e (fun _ _ => True) (script e) n s (y :: tail) := by
  induction n generalizing s with
  | zero => exact False.elim h
  | succ n ih =>
    rcases h with ⟨⟨eq,_⟩,_⟩|⟨_,skip,_⟩|⟨step,after⟩
    · cases eq
    · exact False.elim skip
    refine .inr (.inr ⟨step,fun r z hv _ => ?_⟩)
    rcases after r z hv trivial with ⟨tg,es,act,go⟩|⟨tg,stop⟩
    · cases tg with
      | none =>
        obtain ⟨rfl,eq,count⟩ := act
        exact .inl ⟨none,_,⟨rfl,eq,count⟩,ih go⟩
      | some t =>
        obtain ⟨eq,request,response,count⟩ := act
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact .inl ⟨some y,_,⟨rfl,shape _ _ request,reply ▸ response,meets ▸ count⟩,go⟩
    · obtain ⟨t,rest,eq,_,request,bad⟩ := stop
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact .inr ⟨some y,y,_,rfl,rfl,shape _ _ request,reply ▸ bad⟩

theorem enlarge (shape : ∀ m r, x.shape m r → y.shape m r)
    (reply : x.reply = y.reply) (meets : x.meets = y.meets)
    (h : Walk e n pc m b (x :: tail)) : Walk e n pc m b (y :: tail) :=
  fun s hs => larger shape reply meets (h s hs)

def options (e : Env Reg L) (pc : Nat) (accept : Nat → Prop) (values : Nat → Nat) :
    Entry L where
  pc := pc
  shape m r := ∃ v, accept v ∧ (offered e pc v values).shape m r
  reply := heard pc values
  meets := 1

def store (pc : Nat) (fp : List L) (accept : Nat → Prop) : Entry L where
  pc := pc
  shape m r := ∃ v, accept v ∧ (write pc fp v).shape m r

variable (code : OfText e combine.line 567 W)
include code

theorem vary {k x p val : Nat} {a : Src Reg} {accept : Nat → Prop}
    (values : Nat → Nat) (hk : k ∈ [16,8,4,2,1])
    (hp : Nat.blt pc 567 = true)
    (hc : combine.line pc = (none,.shfl .bfly x p a (.imm k) (.imm 31) (.imm full)))
    (operand : opd W b a = some val) (offer : accept val) (bound : val < 2^32)
    (next : Walk e n (pc+1) (m+1) ((p,1)::(x,values (other k e.lane))::b) tail) :
    Walk e (n+1) pc m b (options e pc accept values :: tail) := by
  refine enlarge (x:=offered e pc val values) (fun _ _ step => ⟨val,offer,step⟩) rfl rfl ?_
  have sh := shuffleOffered (val:=val) code values hp hc operand (k:=k) rfl (cut:=31) rfl
    (opposite k hk _ e.lane.isLt) (Nat.mod_lt _ (by decide)) next
  rwa [Nat.mod_eq_of_lt bound] at sh

theorem put_value {sp : Win} {dst src : Src Reg} {addr v : Nat} {bytes : List L} {accept : Nat → Prop}
    (hp : Nat.blt pc 567 = true) (hc : combine.line pc = (none,.st .weak sp 4 dst [src]))
    (address : opd W b dst = some addr) (val : vals W b [src] = some [v])
    (mem : e.bytes sp 4 4 addr = some bytes) (allowed : accept v)
    (next : Walk e n (pc+1) m b tail) : Walk e (n+1) pc m b (store pc bytes accept :: tail) :=
  enlarge (x:=write pc bytes v) (fun _ _ step => ⟨v,allowed,step⟩) rfl rfl
    (put code hp hc address val mem next)

end Lachesis.FA4SplitContext.Combine
