import Kernels.GatedDelta.ProductReads
import Kernels.GatedDelta.Rules

/-! # The asynchronous issue and its exact reply

Mask registers are checked even though they come from zero flags.
The chosen word in each cell stays attached to the model's Pick.
-/

namespace Lachesis.GatedDelta
open Front Flow

def Tree.product (c : Nat) (x : Slice) (q : Tree) : Tree :=
  .ask { effect := fun _ u v r => r = x.record c u v } fun _ _ => q

def Slice.Values (x : Slice) (b : Regs) (rd la : Src Nat) (ta : Option Nat)
    (rb ri : Src Nat) (ms : List (Src Nat)) (en : Src Nat) : Prop :=
  ta = (if x.fromTensor then some 0 else none) ∧
  opd 0 b rd = some x.dst ∧ opd 0 b la = some x.a ∧ opd 0 b rb = some x.b ∧
  opd 0 b ri = some x.shape.code ∧ vals 0 b ms = some [0,0,0,0] ∧
  opd 0 b en = some (if x.acc then 1 else 0)

instance (x : Slice) (b : Regs) (rd la : Src Nat) (ta : Option Nat)
    (rb ri : Src Nat) (ms : List (Src Nat)) (en : Src Nat) :
    Decidable (x.Values b rd la ta rb ri ms en) := by unfold Slice.Values; infer_instance

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pc m n : Nat} {b : Regs}
  {q : Tree} {x : Slice} {rd la rb ri en : Src Nat} {ta : Option Nat} {ms : List (Src Nat)}

private theorem mmaOf (h : Setup k d) (hf : x.Fits)
    (ha : x.Values b rd la ta rb ri ms en) {s : State} (hs : Knows s b) :
    (env k d t).mmaOf s .f16 rd 0 la ta rb ri ms none en = some x.op := by
  have hd : tmemAt x.dst 0 0 = x.dst := by
    simp only [tmemAt,Nat.mul_zero,Nat.add_zero]
    have := hf.1
    apply Nat.mod_eq_of_lt
    omega
  have ht : x.fromTensor = true → tmemAt x.a 0 0 = x.a := by
    intro ht
    have hb := hf.2.1
    simp only [Slice.a,ht,↓reduceIte,tmemAt,Nat.mul_zero,Nat.add_zero] at hb ⊢
    apply Nat.mod_eq_of_lt
    omega
  obtain ⟨rfl,h1,h2,h3,h4,h5,h6⟩ := ha
  have H := h.ofText t
  simp only [Env.mmaOf,hs.opd H h1,hs.opd H h2,hs.opd H h3,hs.opd H h4,hs.opds H h5,
    hs.opd H h6,Shape.decode,Option.bind_eq_bind,Option.bind_some,Option.pure_def,hd,Slice.op]
  cases e : x.fromTensor <;> cases x.acc <;> simp [ht,e]

theorem Walk.mma (h : Setup k d)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .mma .f16 rd 0 la ta rb ri ms none en))
    (hf : x.Fits) (ha : x.Values b rd la ta rb ri ms en)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.product t.1 x q) := by
  have hsides : (env k d t).sides = some [.own] := by rw [h.program]; rfl
  have harch : (env k d t).arch = Env.b300 := h.host.arch
  have step : ∀ s, Knows s b → ∀ u v,
      Instr.step (env k d t) s u v (.mma .f16 rd 0 la ta rb ri ms none en) =
        some (x.record t.1 u v,s.adv) := by
    intro s hs u v
    simp only [Instr.step,mmaOf h hf ha hs,hsides,harch,Slice.arithmetic,
      hf.read (t := t) h,hf.write (k := k) (d := d) (t := t), Option.bind_eq_bind,
      Option.bind_some,List.length_singleton,
      show (guard (x.op.ok 1 = true) : Option Unit) = some () from ite_eq_left hf.ok,
      show List.range 1 = [0] from rfl,List.mapM_cons,List.mapM_nil,
      show ([Side.own] : List (Side Loc))[0]? = some Side.own from rfl,
      Slice.nonempty,Bool.false_eq_true,↓reduceIte]
    rfl
  apply issue (h.ofText t) hp hc
  · intro s hs
    exact ⟨⟨fun _ => .arrived 0, fun _ _ => .arrived 0, fun _ => none⟩,
      ⟨fun _ => 0, fun _ _ _ => none⟩,_,_,step s hs.kn _ _⟩
  intro s r z u v hs took
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (took.symm.trans (step s hs.kn u v)))
  exact ⟨rfl, fun _ _ => ⟨hs.mt,cont s.adv hs.next⟩⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.mma
