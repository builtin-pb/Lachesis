import Kernels.GatedDelta.NumChunk
import Kernels.GatedDelta.NumTraceState

/-! # The threads of each chunk, from the paths of a complete run -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat}

/-- Every thread's items are a path from its root to the end of its text. -/
def Scene.Over (σ : Scene H) : Prop := ∀ t, ∃ n, Tree.Trace 0 ((walks H.setup).toPaths.root t) ((σ.tags t).filterMap id) n .done

theorem Scene.Over.body (h : σ.Over) (t : Thread k) : ∃ n xs₁ xs₂, (σ.tags t).filterMap id = xs₁ ++ xs₂ ∧ Tree.Trace (Thru.first (wp t)) (bodyOf d t) xs₂ n .done := by
  obtain ⟨n,p⟩ := h t
  obtain ⟨xs₁,xs₂,e,p⟩ := Thru.root _ p
  exact ⟨n,xs₁,xs₂,e,p⟩

/-- The thread `p` of a block. -/
def Scene.at_ (σ : Scene H) (c : Fin k.nctas) (p : Nat) (h : p < 384) : Thread k := (c,⟨p,by rw [H.setup.nthreads]; exact h⟩)

namespace State

/-- The meetings that the warp `4+w` has had when the task `i` begins. -/
def lead_ (k : KLaunch) (c i w : Nat) : Nat := 4 + (if w = 0 then 3 else 2) + ((List.range i).map fun i => 53*chunks k c i + 11).sum

theorem factor_head (t : Thread k) (i n a Z : Nat) : fileOf (head (seat t) i n ++ counted t i a Z) 2354 = factor k := rfl

/-- **The 128 threads of each chunk.** -/
theorem crew (hσ : σ.lines = scriptOf) (over : σ.Over) {a : Nat} (hi : i < tasks k c) (ha : a < chunks k c i) :
    ∃ M F, Crew σ c i (prior k c i + a) M F := by
  have each : ∀ p : Fin 128, ∃ F : Nat → Nat, ∃ (t : Thread k) (lead : Bool) (F₀ at_ : Nat → Nat), t.1 = c ∧ t.2.val = 128+p.val ∧ σ.Body t (lead_ k c i (p.val/32) + 6 + 53*a) (chunk p i (prior k c i + a)) F₀ F at_ ∧
      (∀ x ∈ block lead, (i,prior k c i + a,x) ∈ σ.lines t) ∧ F₀ 2354 = factor k := by
    intro ⟨p,hp⟩
    obtain ⟨t,rfl,ht⟩ : ∃ t : Thread k, t.1 = c ∧ t.2.val = 128+p := ⟨σ.at_ c (128+p) (by omega),rfl,rfl⟩
    have hw : wp t = 4 + p/32 := by unfold wp; omega
    have hr : GatedDelta.role (wp t) = .state := role_of ht hp
    have st : seat t = p := by unfold seat; omega
    obtain ⟨n,xs₁,xs₂,e,q⟩ := over.body t
    unfold bodyOf at q
    rw [hr] at q
    dsimp only at q
    obtain ⟨ys₁,ys₂,r,rfl,q'⟩ := (passes q hi).2.1 a ha
    rw [← List.append_assoc] at e
    obtain ⟨G,at_,B⟩ := Scene.body e q' (holds _ _ _)
    refine ⟨G,t,ln t == 0,_,at_,rfl,ht,?_,fun x hx => ?_,factor_head t i (prior k t.1 i + a) a (chunks k t.1 i)⟩
    · rw [st] at B
      have : Thru.first (wp t) + (if wp t = 4 then 3 else 2) = 4 + if p/32 = 0 then 3 else 2 := by
        rw [hw]; unfold Thru.first; split_ifs <;> omega
      rw [this] at B
      dsimp only [lead_]
      rw [st]
      exact B
    · rw [hσ]; exact Piece.lines (.state hr hi ha) hx
  choose F h using each
  exact ⟨fun w => lead_ k c i w + 6 + 53*a,fun p => if h : p < 128 then F ⟨p,h⟩ else fun _ => 0,fun p hp => by have := h ⟨p,hp⟩; dsimp only; rw [dite_eq_left hp]; exact this⟩

end State
end Lachesis.GatedDelta
