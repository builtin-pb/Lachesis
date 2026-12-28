import Kernels.FA4SplitContext.CombineReply
import Kernels.FA4SplitContext.CombineMemory

/-! # Floating shuffle operands from the issued records

All five exchanges in the max or sum reduction have fixed ordinals.
An operand can be read off the participant's actual meet event. This
does not postulate deterministic floating arithmetic.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {S : Launches} {c : Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x w m j i : Nat}
  {o : Offer} {ins : Offers}

def Speaks (H : History c S p f a) (x w m j n : Nat) : Prop :=
  ∃ t : S.Thread, t.1.val = 2 ∧ t.2.1.val = x ∧ t.2.2.val/32 = w ∧ t.2.2.val%32 = j ∧
    ∃ i site ins, ownAt H.runs t i 0 0 =
      some (.meet ((S.prog.env t).meet full m) ⟨site,n⟩ ins)

theorem same_thread (hk : t.1.val = u.1.val)
    (hx : t.2.1.val = u.2.1.val) (hl : t.2.2.val = u.2.2.val) : t = u := by
  obtain ⟨a,b,d⟩ := t
  obtain ⟨a',b',d'⟩ := u
  have h : a = a' := Fin.ext hk
  subst a'
  have h : b = b' := Fin.ext hx
  have h' : d = d' := Fin.ext hl
  subst b' d'
  rfl

theorem Speaks.unique {n n' : Nat} (a : Speaks H x w m j n) (b : Speaks H x w m j n') :
    n = n' := by
  obtain ⟨t,hk,hx,hw,hl,i,site,ins,ha⟩ := a
  obtain ⟨u,hk',hx',hw',hl',k,site',ins',hb⟩ := b
  obtain rfl := same_thread (t:=t) (u:=u) (hk.trans hk'.symm) (hx.trans hx'.symm) (by omega)
  rcases Nat.lt_trichotomy i k with lt|rfl|lt
  · exact (Nat.lt_irrefl _ (ordered H ha hb lt)).elim
  · cases ha.symm.trans hb; rfl
  exact (Nat.lt_irrefl _ (ordered H hb ha lt)).elim

open Classical in
noncomputable def spoken (H : History c S p f a) (x w m j : Nat) :=
  if h : ∃ n, Speaks H x w m j n then h.choose else 0

theorem spoken_eq (ht : t.1.val = 2) (hx : t.2.1.val = x) (hw : t.2.2.val/32 = w)
    (hit : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m) o ins)) :
    spoken H x w m (S.prog.env t).lane = o.arg := by
  have has : Speaks H x w m (S.prog.env t).lane o.arg :=
    ⟨t,ht,hx,hw,(History.combine_lane t).symm,i,o.site,ins,hit⟩
  rw [spoken,dif_pos ⟨_,has⟩]
  exact Speaks.unique (Classical.choose_spec _) has

def scanCount (b : Nat) := 10 + (if b = 0 then 0 else 1)

def peakAt (k : Nat) := if k = 8 then 2 else if k = 4 then 3 else if k = 2 then 4 else 5

def sumAt (k : Nat) := if k = 16 then 11 else 10 + peakAt k

end Lachesis.FA4SplitContext.Combine
