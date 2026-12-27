import Kernels.GatedDelta.CrossUses

/-! # The state back to its warps -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {B B' : List Cue}

/-- A line of the products' second warp is not before its task. -/
theorem second_task (r : role (wp t) = .second) (h : (i,n,c) ∈ scriptOf t) : prior k t.1 i ≤ n := by
  unfold scriptOf at h
  rw [r] at h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact Nat.le_refl 0
  rcases List.mem_append.mp h with h | h
  · obtain ⟨-,a,-,rfl,-⟩ := mem_loop.mp h; omega
  · obtain ⟨rfl,rfl,-⟩ := mem_line.mp h; exact le_rfl

/-- A line of the state's warps is not behind its task. -/
theorem state_task (r : role (wp t) = .state) (h : (i,n,c) ∈ scriptOf t) : n ≤ prior k t.1 (i+1) := by
  unfold scriptOf at h
  rw [r] at h
  have up : prior k t.1 i ≤ prior k t.1 (i+1) := orderedPrior k t.1 (Nat.le_succ i)
  rcases mem_state.mp h with h | ⟨-,⟨rfl,-⟩ | ⟨a,ha,rfl,-⟩ | ⟨rfl,-⟩⟩ | ⟨rfl,rfl,-⟩
  · have : n = 0 := by
      unfold State.front at h
      split at h
      · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h <;> cases h <;> rfl
      · have := List.mem_singleton.mp h; cases this; rfl
    omega
  · exact up
  · rw [prior]; omega
  · rw [prior]
  · exact up

namespace Scene.Uses

/-- What a state's thread has done before a use, the closing of the task before it too. -/
theorem before_has (hσ : σ.lines = scriptOf) (p : Piece t i n B) (hc : c ∈ B) (r : role (wp t) = .state) (pos : 0 < n) :
    σ.Has t n (before B c) ∧ ∀ p ∈ before B c, Before (0,n+p.1,p.2) (i,n,c) := by
  have own := p.has_fore (m := n) (a := 0) (c := c) hσ
  have past := fore_past (B := B) (m := n) (a := 0) (n' := n) (i' := i) (c := c) (c' := c) (.inr ⟨rfl,rfl⟩)
  unfold before
  split
  · next h =>
    have low : (State.closing.all fun c => Nat.blt c.pos 2230) = true := by decide +kernel
    have opening : ∀ b : Bool, ((State.opening b).all fun c => Nat.ble 2230 c.pos) = true := by decide +kernel
    have no : ∀ B ∈ [State.block true,State.block false,State.closing], (B.any fun x => Nat.beq x.pos 2230) = false := by decide +kernel
    cases p with
    | opening r hi =>
      obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact Nat.lt_irrefl 0 pos)
      have q : Piece t j (prior k t.1 (j+1)) State.closing := .closing r (Nat.lt_of_succ_lt hi)
      refine ⟨Lachesis.GatedDelta.Has.append (q.has (a := 0) hσ) own,fun x hx => (List.mem_append.mp hx).elim (fun hx => ?_) (past x)⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have h1 := List.all_eq_true.mp low y (List.mem_of_mem_filter hy)
      have h2 := List.all_eq_true.mp (opening _) c hc
      rw [Nat.blt_eq] at h1; rw [Nat.ble_eq] at h2
      exact .inr ⟨rfl,by show y.pos < c.pos; omega⟩
    | state r hi _ => rw [no _ (by cases ln t == 0 <;> simp)] at h; cases h
    | closing r hi => rw [no _ (by simp)] at h; cases h
    | inverse r' _ _ | first r' _ _ | second r' _ _ | loader r' _ _ | early r' _ _ | fetch r' _ _ | send r' _ _ => exact absurd (r.symm.trans r') (by decide)
  · exact ⟨own,past⟩

/-- **The products' use and then the state's own**, at a later chunk. -/
theorem state_back (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t' i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = .state) (hz' : u'.zone = .state) (r : role (wp t) = .second) (r' : role (wp t') = .state) (ht : t.1 = t'.1) (w : u.write = true ∨ u'.write = true) (hn : n < n') : H.X.Cause e e' := by
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  rw [hz,r] at m
  rw [hz',r'] at m'
  have ok := pairsOf.get back_ok m m' w
  obtain ⟨p₁,h₁,ok⟩ := List.any_eq_true.mp ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tells,ok⟩ := ok
  obtain ⟨p₀,h₀,ok⟩ := List.any_eq_true.mp ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨waits,ok⟩ := ok
  obtain ⟨has,past⟩ := before_has hσ p' hc' r' (by omega)
  have a₁ := window_at h₁
  have a₀ : p₀.1 = 0 := by
    unfold before at h₀
    split at h₀
    · exact (List.mem_append.mp h₀).elim window_at fun h => (fore_sub h).2.1
    · exact (fore_sub h₀).2.1
  refine U.by_ (m := n) (a := 0) (m' := n') U' ht (p.has (m := n) (a := 0) hσ) has past (p.plain hc U.use).1 (p'.plain hc' U'.use).1 (by rw [hz,hz']) (fun h => role_ne (by rw [r,r']; decide) h U U') h₁ h₀ ok ?_
  intro i₁ i₀ x b j₁ v₁ s via j₀ v₀ l₁ l₀ e₁ e₀
  rw [tells] at e₁; cases e₁
  rw [waits] at e₀; cases e₀
  rw [hσ] at l₁ l₀
  have t₁ := second_task r l₁
  have t₀ := state_task r' l₀
  rw [a₁] at t₁ ⊢; rw [a₀] at t₀ ⊢
  have : i₁ ≤ i₀ := by
    by_contra gt
    have := orderedPrior k t'.1 (show i₀+1 ≤ i₁ by omega)
    rw [ht] at t₁
    omega
  refine ⟨by show _ % 1 = _ % 1; omega,?_⟩
  show n+0+0+i₁+1 < n'+0+0+i₀+0+1
  omega

end Scene.Uses
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Uses.state_back
