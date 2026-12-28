import Kernels.FA4SplitContext.InputSoft
import Kernels.FA4SplitContext.CorrFeedClear

/-! # Correction, rescaling and the shared-to-global transpose -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Corr.Fix Corr.Fix.Block
variable {B : Block c} {k : KLaunch} {tid : Nat} {Z : Packed} {F : Final}

theorem queries {w} (ok : b ≤ c.batch) :
    Loads c p t (read pc (words c p.ℓ .cuQ b) w) :=
  header (by simp) (by change _ ≤ 4*(c.batch+1); omega)

theorem bounds (hb : b < c.batch) : Range c p t (sizes (words c p.ℓ) c b) := by
  simp only [sizes,cons,nil,queries hb.le,queries hb,keys hb.le,keys hb,true_and]

theorem fixScan (H : History c S p f a) (ht : t.1.val=1) : Range c p t (lead c p t) := by
  simp only [lead,Corr.Fix.scan,cons,append,p17 H ht,p16 H ht,fetches,rounds,adjust,
    named,post,true_and]

theorem fixStart (H : History c S p f a) (ht : t.1.val=1) (hb : b<c.batch) :
    Range c p t (cue c p t b) := by
  unfold cue Corr.Fix.choices Corr.Fix.prior
  split <;> simp only [append,cons,nil,fixScan H ht,meeting,p18 H ht,p12 H ht,
    bounds hb,beginBars,post,named,true_and]

theorem quad {s w y z h} : Loads c p t (read4 pc (shared t.2.1.val i n)
    (shared t.2.1.val j n) (shared t.2.1.val o n) (shared t.2.1.val s n) w y z h) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩ x h _
  simp at h
  rcases h with rfl|rfl|rfl|rfl <;> exact .sharedWord

theorem scaled {vec} : Loads c p t (rescaled (S.prog.env t) pc i fp vec j) := by
  rintro _ _ ⟨_,_,shape⟩
  exact tc shape

theorem pairOutStore {fs} : Loads c p t (pairOut pc fp fs i j) := by
  rintro _ _ rfl x h rd
  simp at h
  rcases h with rfl|rfl <;> contradiction

theorem logStore {allow} : Loads c p t (Combine.store pc fp allow) := by
  rintro _ _ ⟨_,_,rfl⟩ x h rd
  simp at h
  subst x
  contradiction

theorem four {fs allow} : Loads c p t (write4 pc fs allow) := by
  rintro _ _ ⟨vs,_,rfl⟩ x h rd
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp h
  cases eq
  contradiction

theorem fixOne {A} : Range c p t (Corr.Fix.one t A u) := by
  unfold Corr.Fix.one Corr.Fix.stage
  split <;> simp only [sweep,slab,tcRead,append,cons,nil,named,smem,meeting,signal,
    tc,scaled,fence,tcDone,post,true_and]

theorem fixSeries {A} : Range c p t (series t A j) := by
  induction j with
  | zero => exact nil
  | succ j ih => exact append.mpr ⟨fixOne,append.mpr ⟨fixOne,ih⟩⟩

theorem fixPublish : Range c p t (Corr.Fix.publish t u F) := by
  refine append.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hx
    simp only [Corr.Fix.transfer,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> first | exact tc | exact four
  simp only [cons,nil,tcDone,fence,named,true_and]

end Lachesis.FA4SplitContext.Tile.Input
