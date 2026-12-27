import Kernels.MoeDispatch.Combine.Long
import Kernels.MoeDispatch.Combine.Short

/-! # All iterations of either loop

A thread owns one 16-byte vector per trip. Each back edge adds 256
vector positions. At the boundary the final branch leaves the same
registers in place and falls through to the jump to the trigger. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow
open AllReduce (Track Record Location)

def firstPC (n : Nat) := if n ≤ 2 then 117 else 222

def lastPC (n : Nat) := if n ≤ 2 then 179 else 564

def registers (n y a : Nat) := if n ≤ 2 then Short.head n y a else Long.head n y a

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {j r a i m u : Nat} {d : Rows}
    (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hs : Sources good t.1.val t.2.1.val C j r d)
    (hx : t.2.1.val < C.rows j r)

include H h hc hr hj hd hs hx

private theorem iteration (ha : a < 896)
    (p : T.Walk i i (firstPC d.count) m (registers d.count (output C j r t.2.1.val) a) []) :
    ∃ v : Vector, v.correct d.count ∧ T.Walk i (i+cost d.count)
      (if a+256 < 896 then firstPC d.count else lastPC d.count) m
      (registers d.count (output C j r t.2.1.val) (a+256))
      (body t.1.val t.2.1.val C j r d a i v) := by
  by_cases hn : d.count ≤ 2
  · simp only [firstPC,lastPC,registers,hn,↓reduceIte] at p ⊢
    exact Short.iteration H h hc hr hj hd hs hn ha rfl hx p
  · simp only [firstPC,lastPC,registers,hn,↓reduceIte] at p ⊢
    exact Long.iteration H h hc hr hj hd hs (Nat.lt_of_not_ge hn) ha rfl hx p

theorem loop (hu : u < 256)
    (p : T.Walk i i (firstPC d.count) m (registers d.count (output C j r t.2.1.val) u) [])
    (z : Nat) (hz : z ≤ trips u) :
    ∃ v : Nat → Vector, (∀ k < z, (v k).correct d.count) ∧
      T.Walk i (i+cost d.count*z)
        (if u+256*z < 896 then firstPC d.count else lastPC d.count) m
        (registers d.count (output C j r t.2.1.val) (u+256*z))
        (vectors t.1.val t.2.1.val C j r d u i z v) := by
  induction z with
  | zero =>
    refine ⟨fun _ => ⟨fun _ => .zero,fun _ => 0⟩,by simp,?_⟩
    simpa only [Nat.mul_zero,Nat.add_zero,vectors,List.range_zero,List.flatMap_nil,
      show u < 896 by omega,↓reduceIte] using p
  | succ z ih =>
    obtain ⟨v,hv,path⟩ := ih (Nat.le_of_succ_le hz)
    have ha := (cover u hu z).mp hz
    rw [ite_eq_left ha] at path
    obtain ⟨w,hw,q⟩ := iteration H h hc hr hj hd hs hx ha path.resume
    let v' := Function.update v z w
    have prior (a : Nat) (lt : a < z) : v' a = v a := Function.update_of_ne lt.ne _ _
    have here : v' z = w := Function.update_self _ _ _
    refine ⟨v',?_,?_⟩
    · intro a lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · rw [prior _ h]; exact hv _ h
      · rw [here]; exact hw
    · have he : vectors t.1.val t.2.1.val C j r d u i z v' =
          vectors t.1.val t.2.1.val C j r d u i z v := by
        apply List.flatMap_congr
        intro a ha
        rw [prior _ (List.mem_range.mp ha)]
      rw [vectors,List.range_succ,List.flatMap_append,← vectors,he]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,here,Nat.mul_succ,← Nat.add_assoc]
      exact path.join q

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.loop
