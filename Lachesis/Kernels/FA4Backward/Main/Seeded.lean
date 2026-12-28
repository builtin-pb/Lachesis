import Kernels.FA4Backward.Main.ReductionSource
import Kernels.FA4Backward.Main.SeedOwner

/-! # The unique seed and its value in an execution

Use the action embedding for the issuing lane in the home block.
Every other observer can refer to the very same initialization. -/

namespace Lachesis.Backward.Main.Init
open Front Setup Script Exec Cluster

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {x y z : H.E} {p i j c n : Nat} {b d : MbCount} {pos : S.Thread → Nat → Nat}

theorem owned (h : (p,n) ∈ labels D t) : Owner D t := by
  rw [labels,marks] at h
  split at h
  · assumption
  cases h

theorem marked (h : (init D t)[i]? = some (fixed (seed t p b))) :
    (p,b.val) ∈ labels D t :=
  List.mem_map.mpr ⟨(p,b),List.mem_filterMap.mpr
    ⟨_,List.mem_of_getElem? h,identified.mpr rfl⟩,rfl⟩

private theorem single_index {f : List Act}
    (no : ((f.filterMap (stamp t)).map Prod.fst).Nodup)
    (ha : f[i]? = some (fixed (seed t p b))) (hb : f[j]? = some (fixed (seed t p d))) :
    i = j := by
  induction f generalizing i j with
  | nil => cases ha
  | cons a f ih =>
    have miss (z : MbCount) (eq : a = fixed (seed t p z)) :
        ∀ v : MbCount, fixed (seed t p v) ∉ f := by
      rw [List.filterMap_cons,show stamp t a = some (p,z) from identified.mpr eq,
        List.map_cons,List.nodup_cons] at no
      exact fun v hv => no.1 (List.mem_map.mpr ⟨(p,v),List.mem_filterMap.mpr
        ⟨_,hv,identified.mpr rfl⟩,rfl⟩)
    cases i <;> cases j <;> simp only [List.getElem?_cons_succ,List.getElem?_cons_zero] at ha hb
    · rfl
    · exact (miss b (Option.some.inj ha) d (List.mem_of_getElem? hb)).elim
    · exact (miss d (Option.some.inj hb) b (List.mem_of_getElem? ha)).elim
    apply congrArg Nat.succ
    apply ih _ ha hb
    rw [List.filterMap_cons] at no
    cases eq : stamp t a <;> rw [eq] at no
    · exact no
    rw [List.map_cons] at no
    exact (List.nodup_cons.mp no).2

theorem unique (h : Active D t) (g : Active D u) (eq : block t = block u)
    (hi : (init D t)[i]? = some (fixed (seed t p b)))
    (hj : (init D u)[j]? = some (fixed (seed u p d))) :
    t = u ∧ i = j ∧ b = d := by
  have haveB := marked hi
  have haveD := marked hj
  have same := owner (c:=block t) h rfl
  obtain rfl := same.unique ⟨h,rfl,owned haveB⟩ ⟨g,eq.symm,owned haveD⟩
  have nd : (((init D t).filterMap (stamp t)).map Prod.fst).Nodup := by
    simpa only [labels,List.map_map,Function.comp_def] using distinct D t
  obtain rfl := single_index nd hi hj
  have count := congrArg (stamp t) (Option.some.inj (hi.symm.trans hj))
  rw [show stamp t (fixed (seed t p b)) = some (p,b) from identified.mpr rfl,
    show stamp t (fixed (seed t p d)) = some (p,d) from identified.mpr rfl] at count
  exact ⟨rfl,rfl,(Prod.mk.inj (Option.some.inj count)).2⟩

theorem possible (h : Active D t) (hc : c-c%2 = block t-block t%2) (hp : p ∈ offsets) :
    ∃ u : S.Thread, Active D u ∧ Same t u ∧ block u = c ∧
      ∃ (i : Nat) (b : MbCount), (init D u)[i]? = some (fixed (seed u p b)) := by
  obtain ⟨u,⟨hu,bu,owns⟩,_⟩ := owner h hc
  obtain ⟨_,hit⟩ := exists_count owns hp
  obtain ⟨⟨_,b⟩,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨a,ha,atA⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  rw [identified.mp atA] at hi
  exact ⟨u,hu,⟨hu.launch.trans h.launch.symm,by rw [bu,hc]⟩,bu,i,b,hi⟩

def atSeed (pos : S.Thread → Nat → Nat) (t : S.Thread) (i : Nat) :=
  pos t ((headerActs t ++ loader t).length + i)

def Seeded (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c p : Nat) (z : H.E) :=
  ∃ t : S.Thread, Active D t ∧ block t = c ∧ ∃ (i : Nat) (b : MbCount),
    (init D t)[i]? = some (fixed (seed t p b)) ∧
    (H.runs t)[atSeed pos t i]? = some (seed t p b) ∧
    H.X.ev z = .own t (t,atSeed pos t i) 0 (.acc ⟨sharedBytes c p 8,.fresh b⟩)

theorem Seeded.value (s : Seeded D H pos c p z) :
    H.X.wv z = (Word.mode (.mb c p) 0).state 0 ∅ := by
  obtain ⟨_,_,rfl,_,b,hi,_,ev⟩ := s
  rw [(valid_count (marked hi)).2.2.2,wv,acc?,ev]
  rfl

theorem Seeded.fp (s : Seeded D H pos c p z) :
    H.X.fp z = sharedBytes c p 8 := by
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := s
  rw [fp_own ev]
  exact Reduction.shared_map S _ _ _

end Lachesis.Backward.Main.Init
#print axioms Lachesis.Backward.Main.Init.unique
#print axioms Lachesis.Backward.Main.Init.possible
#print axioms Lachesis.Backward.Main.Init.Seeded.value
