import Kernels.FA4SplitContext.CorrMarked
import Kernels.MegaMoeEightGpus.Ring2.Induction
import Proofs.Kit.Protocol.Prefix

/-! # Two uses of named barrier one
The release and acquire in each lane are stages two and three of the
marker. Each warp group contributes exactly 128 seats per phase. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Exec Exec.Ring2
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j d m n : Nat}
  {w r : H.E} {v : Val}

def loc (x : Nat) : Location := (some 1,.bar x 1)

def inc (x : Nat) (v : Val) : Ev Location :=
  .acc ⟨[loc x],.rmw (.strong (.relaxed,.release) .cta) (.bar (128,none) 0 128 1) none v⟩

def checkPhase (x : Nat) (v z : Val) : Ev Location :=
  .acc ⟨[loc x],.read (.strong .acquire .cta) (.wait (.past v.phase)) z⟩

structure At (H : History c S p f a) (x : Nat) (t : S.Thread) (m i : Nat) : Prop where
  launch : t.1.val=1
  group : t.2.2.val/128=2
  cta : t.2.1.val=x
  half : m<2
  record : ∃ (s : State) (v : Told), s.pc = done m+3 ∧
    (H.runs t)[i]? = some ⟨syncEvs (S.prog.env t) s full 1 false v ++
      barEvs ((S.prog.env t).bar 1) (128,none) 0 128 1 true (v.own 2) (v.own 3),[]⟩

def phases (H : History c S p f a) : Plan Nat H.E where
  mode _ _ := .bar 128 128
  arr x m d w := ∃ t i v, At H x t m i ∧ d=t.2.2.val%128 ∧ H.X.ev w = .own t (t,i) 2 (inc x v)
  wait x n r := ∃ t m i w v z, At H x t m i ∧ n=m+1 ∧ H.X.ev w = .own t (t,i) 2 (inc x v) ∧
    H.X.ev r = .own t (t,i) 3 (checkPhase x v z)

structure Recordings (H : History c S p f a) : Prop where
  touches : ∀ {e x}, ¬H.X.IsInit e → H.X.In e (loc x) → (phases H).Arr x e ∨ (phases H).Wait x e
  once : ∀ {t : S.Thread} {i j m x a b v z}, At H x t m i → At H x t m j →
    H.X.ev a = .own t (t,i) 2 (inc x v) → H.X.ev b = .own t (t,j) 2 (inc x z) → i=j
  prior : ∀ {t : S.Thread} {i m x a v}, At H x t (m+1) i →
    H.X.ev a = .own t (t,i) 2 (inc x v) → ∃ j < i, At H x t m j

theorem At.word (h : At H x t m i) : (S.prog.env t).bar 1 = loc x := by
  rw [History.bar,h.launch,h.cta]; rfl

theorem At.raw (h : At H x t m i) :
    ∃ v z, ownAt H.runs t i 2 0 = some (inc x v) ∧
      ownAt H.runs t i 3 0 = some (checkPhase x v z) := by
  obtain ⟨s,v,_,hr⟩ := h.record
  rw [h.word] at hr
  exact ⟨v.own 2,v.own 3,by rw [ownAt,hr]; rfl,by rw [ownAt,hr]; rfl⟩

theorem At.same {w' v'} (h : At H x t m i)
    (ev : H.X.ev w = .own t (t,i) 2 (inc x v))
    (ev' : H.X.ev w' = .own t (t,i) 2 (inc x v')) : w=w' := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {w x} (e : H.X.ev w = .own t (t,i) 2 x) : name w = .own t i 2 0 := by
    obtain ⟨_,j,eq,named,raw⟩ := Prog.own_name hn e
    cases eq
    obtain ⟨_,_,_,hr⟩ := h.record
    cases j with
    | zero => exact named
    | succ => simp [ownAt,hr,syncEvs,barEvs] at raw
  exact inj ((one ev).trans (one ev').symm)

theorem At.slot (h : At H x t m i) (k : At H x t n i) : m=n := by
  obtain ⟨s,v,hs,hr⟩ := h.record
  obtain ⟨s',v',hs',hr'⟩ := k.record
  have eq : s.pc=s'.pc := by
    have same := Option.some.inj (hr.symm.trans hr')
    let pc (r : Dispatch.Record) := match r.own with
      | (.meet _ v _ :: _) :: _ => v.site
      | _ => 0
    exact congrArg pc same
  unfold done at hs hs'
  omega

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.At.slot
