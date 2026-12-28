import Kernels.FA4SplitContext.PrepareLanes
import Kernels.FA4SplitContext.PrepareReport
import Kernels.FA4SplitContext.Frame

/-! # A visible scheduler meeting hears each lane's actual operand

For a full issued prefix a conflicting site would already appear among
the peer offers. At a stall the refused meeting has not been performed.
Otherwise stage one is a returned wait, hence all 32 lanes arrived. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m pc i : Nat} {values : Nat → Nat}

def place (m : Nat) : Option Nat × Loc := (some 0,.meet 0 0 full m)

theorem meeting (H : History c S p f a) (ht : t.1.val = 0) (m : Nat) :
    (S.prog.env t).meet full m = place m := by
  obtain ⟨x,y⟩ := limits H ht
  rw [History.meet,ht,Nat.div_eq_of_lt y,show t.2.1.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x)]
  rfl

def Selected (H : History c S p f a) (m pc : Nat) (values : Nat → Nat) : Prop :=
  ∀ ⦃u : S.Thread⦄, u.1.val = 0 → ∀ ⦃i k j o ins⦄,
    ownAt H.runs u i k j = some (.meet (place m) o ins) →
    (∃ e : H.E, ∃ s y, H.X.ev e = .own u (u,i) s y) →
    o = ⟨pc,values (tid u)⟩

theorem reply (F : Frame H) (ht : t.1.val = 0)
    (sel : Selected H m pc values) {r}
    (at_ : (H.runs t)[i]? = some r) (shape : Report (S.prog.env t) m pc values r)
    (vis : H.Visible t i r) : heard pc values r := by
  obtain ⟨ins,first,rest⟩ := shape
  intro l o got hg
  obtain ⟨_,_,eq⟩ := Ev.meet.inj (Option.some.inj (hg.symm.trans first))
  subst got
  have here : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m)
      ⟨pc,values (S.prog.env t).lane⟩ ins) := by rw [ownAt,at_]; exact first
  rcases rest with ⟨v,wait⟩ | ⟨fail,bad⟩
  · obtain ⟨e,ev⟩ := vis (k:=1) (j:=0) wait
    rw [(full_size H ht).2] at ev
    intro j
    obtain ⟨u,a,b,sm,y,o,reply,hu,_,_,hj,ha,hx⟩ := H.lane_joined (instances H) ht ev j
    have hut := hu.trans ht
    have laneEq : (S.prog.env u).lane = j := Fin.ext (by simpa [Env.lane,History.env_tid] using hj)
    have ans := (H.issued.2.1 _ _ _ _ _ _ _ here j o).mpr ⟨u,b,0,0,reply,hx,laneEq⟩
    rw [meeting H ht] at hx
    have right := sel hut hx ⟨a,_,_,ha⟩
    rw [right,← lane H hut,laneEq] at ans
    exact ans
  exfalso
  rcases F.mode with all | refused
  · apply bad
    intro j x hx
    obtain ⟨u,b,k,d,reply,hit,laneEq⟩ := (H.issued.2.1 _ _ _ _ _ _ _ here j x).mp hx
    rw [meeting H ht] at hit
    have hut : u.1.val = 0 := (Option.some.inj
      (H.raw_owner hit (κ:=some 0) (l:=.meet 0 0 full m) (.head _))).symm
    obtain ⟨a,h⟩ := all u hit
    rw [sel hut hit ⟨a,_,_,h⟩,← lane H hut,laneEq]
  · exact refused _ _ _ (at_.trans (congrArg some fail)) (vis (k:=0) (j:=0) first)

end Lachesis.FA4SplitContext.Prepare
