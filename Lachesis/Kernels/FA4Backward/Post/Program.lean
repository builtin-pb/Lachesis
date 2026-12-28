import Kernels.FA4Backward.Post.After
import Kernels.FA4Backward.Post.Spill
import Kernels.FA4Backward.Post.Scale
import Kernels.FA4Backward.Post.Last
import Kernels.FA4Backward.Pre.Run

/-! # One converter script for three launches

Attach each output load to the corresponding vector store and each
converted pair to its actual input load. Communication between those
two halves is by the shared array and the CTA barrier. -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow
variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}

structure Calculation where
  scale : Scaled
  inner : Told
  outer : Told
  answers : Nat → Told
  choices : Nat → Pick

def Calculation.records (D : Setup S) (x : Grad) (t : S.Thread) (c : Calculation) :=
  exitRecord :: (outputLog D x t c.answers c.choices ++ (crossed x t c.inner c.outer ++
    (spillLog x t c.scale.pairs 16 ++ c.scale.log D x t)))

def plan (D : Setup S) (x : Grad) (t : S.Thread) :=
  script D x t fun l => ∃ c : Calculation, c.scale.Good x ∧ l = c.records D x t

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem simulateQ (h : Active D .q t) :
    Sim (S.prog.env t) (fun _ _ => True) ((plan D .q t).plan t) 604
      (S.prog.env t).start (program D .q t,[]) := by
  have tx := h.query_text
  unfold program plan
  refine scaleQ (n:=342) h ?_
  intro z good
  refine spillQ (n:=263) h ?_
  refine Script.simple tx rfl rfl (r:=fence) (fun _ _ _ _ => rfl) rfl rfl rfl ?_
  refine Script.bar tx 8 128 rfl rfl rfl
    (fun u => ⟨.inl rfl,u,rfl⟩) (fun _ ok => ok) ?_
  intro u _
  refine Script.bar tx 0 0 rfl rfl rfl
    (fun v => ⟨.inr ⟨rfl,rfl⟩,v,rfl⟩) (fun _ ok => ok) ?_
  intro v _
  refine middleQ (n:=161) h ?_
  intro us vs b current
  refine output_walk h tx headQ packetsQ current ?_
  intro us' vs'
  exact ⟨⟨z,u,v,us',vs'⟩,good,rfl⟩

theorem simulateKV (h : Active D x t) (hx : x ≠ .q) :
    Sim (S.prog.env t) (fun _ _ => True) ((plan D x t).plan t) 560
      (S.prog.env t).start (program D x t,[]) := by
  have tx := h.kv_text hx
  unfold program plan
  refine scaleKV (n:=307) h hx ?_
  intro z good
  refine spillKV (n:=258) h hx ?_
  rw [barriers,ite_eq_right hx,List.singleton_append]
  refine Script.bar tx 0 0 rfl rfl rfl
    (fun u => ⟨.inl rfl,u,by simp only [barSpec,ite_eq_right hx]⟩) (fun _ ok => ok) ?_
  intro u _
  refine middleKV (n:=161) h hx ?_
  intro us vs b current
  rw [← show beginPC x = 397 by simp [beginPC,outputReg,hx]]
  refine output_walk h tx (headKV hx) (packetsKV hx) current ?_
  intro us' vs'
  refine ⟨⟨z,u,u,us',vs'⟩,good,?_⟩
  simp only [Calculation.records,crossed,ite_eq_right hx,List.singleton_append]

def bound (x : Grad) := if x = .q then 604 else 560

theorem simulate (h : Active D x t) :
    Sim (S.prog.env t) (fun _ _ => True) ((plan D x t).plan t) (bound x)
      (S.prog.env t).start (program D x t,[]) := by
  cases x with
  | q => exact simulateQ h
  | k | v => exact simulateKV h (by decide)

theorem control (D : Setup S) (x : Grad) {H : History S} (ok : H.Sound) :
    Slots.Uniform (plan D x) (meeting x) H (launchId x) := by
  refine uniform_of_actions D x (plan D x) ok (fun _ h => ⟨_,_,simulate h⟩) ?_
  intro t ht a k r shape
  change Shape D x t a k r at shape
  cases a <;> simp only [Shape] at shape
  · subst r
    refine .inl ⟨trivial,?_⟩
    intro _ _ _ hm
    obtain ⟨s,hs,he⟩ := hm.mem
    cases List.mem_singleton.mp hs
    simp at he
  · exact .inr ⟨shape,fun h => h⟩
  · obtain ⟨_,_,rfl⟩ := shape
    exact .inl ⟨trivial,fun _ _ _ => read_no_meet⟩
  · obtain ⟨_,_,rfl⟩ := shape
    exact .inl ⟨trivial,fun _ _ _ => write_no_meet⟩
  · subst r
    refine .inl ⟨trivial,?_⟩
    intro _ _ _ hm
    obtain ⟨s,hs,he⟩ := hm.mem
    cases List.mem_singleton.mp hs
    simp at he
  · obtain ⟨_,_,rfl⟩ := shape
    exact .inl ⟨trivial,fun _ _ _ => read_no_meet⟩
  · obtain ⟨_,_,_,rfl⟩ := shape
    exact .inl ⟨trivial,fun _ _ _ => write_no_meet⟩
  subst r
  refine .inl ⟨trivial,?_⟩
  intro _ _ _ hm
  obtain ⟨s,hs,he⟩ := hm.mem
  cases List.mem_singleton.mp hs
  simp at he

variable {H : History S}

theorem prefix_run (all : S.prog.Executes H.runs H.X) (h : Active D x t) :
    ∃ z, (plan D x t).Traced t (H.runs t) (program D x t) (bound x) z :=
  (control D x (.inl all)).prefix D h.launch (simulate h) all

def Computed (D : Setup S) (H : History S) (x : Grad) (t : S.Thread) (c : Calculation) :=
  c.scale.Good x ∧ ∃ pos, (plan D x t).Positions t 0 (H.runs t) (program D x t)
    (c.records D x t).reverse pos

theorem complete (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (h : Active D x t) : ∃ c, Computed D H x t c := by
  obtain ⟨rs,pos,⟨c,good,rfl⟩,acts⟩ := (control D x (.inl all)).complete D h.launch (simulate h) all hc
  exact ⟨c,good,pos,acts⟩

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.simulate
#print axioms Lachesis.Backward.Post.complete
