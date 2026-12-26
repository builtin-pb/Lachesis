import Kernels.MegaMoeEightGpus.More
import Kernels.MegaMoeEightGpus.Exist
import Kernels.MegaMoeEightGpus.Halt

/-! # Every map that a line names is one of the launch's

Which map a tile's copy names comes from a task, so it is known of threads after an admitted execution only: `World.longer` puts a thread's next record behind what all have done, and there `told_all` tells the tile's map (`named_maps`, the premise `named` of `runs_of_safe`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {S : Launches} {C : Calls}

/-- **An admitted execution, and one record more of one thread**, of which nothing has happened: a world in which the thread has done all its records but that. -/
theorem World.longer {k : Job} (h : Setup k C) {runs : k.Th → List Rec} (hr : k.prog.Runs runs) {E : Type} {G : Exec (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host) E} (he : k.prog.Executes runs G) (ha : G.Admitted)
    (hf : ∀ {e t r j}, G.ev e ≠ .own t r j .fail) {t0 : Thread k} {s z : State} {r : Rec} (hs : Lachesis.Run (env k t0) (env k t0).start (runs t0) s) (hv : Valid (env k t0) s r z) (hm : ∀ st ∈ r.own, ∀ l x o, Ev.meet l x o ∉ st) :
    ∃ W : World k C, (runs t0).length < (W.runs t0).length ∧ W.st t0 (runs t0).length = s ∧ W.Past t0 (runs t0).length := by
  let W0 := (Run.of h.all ⟨hr.later, hr.2⟩ he ha).at h
  obtain ⟨st1, ρ1, T1⟩ := h.taped t0 (run_issues hs)
  let W1 : World k C := ⟨W0.X, h, fun u => if e : u = t0 then s else W0.last u, fun u => if e : u = t0 then st1 else W0.st u, fun u => if e : u = t0 then ρ1 else W0.ρ u, fun u => by
    by_cases e : u = t0
    · subst e; simp only [dite_true]; exact T1
    · simp only [e, dite_false]; exact W0.tape u⟩
  have e1 : W1.last t0 = s := dite_eq_left rfl
  have := W1.more hf (t0 := t0) (z := z) (r := r) (e1.symm ▸ .inl hv) hm fun m hm k' j z hx => he.own_event hx
  rwa [e1] at this

/-- The maps of a launch, as its threads look them up. -/
theorem Setup.tmap_maps {k : Job} {t : Thread k} {n : Nat} (hn : ((env k t).tmap n).isSome) : (k.S.launches[k.κ].ℓ.maps.lookup n).isSome := by
  rw [env_tmap] at hn; exact hn

/-- A copy meets nobody. -/
theorem copy_meets {k : Job} (h : Setup k C) {t : Thread k} {s z : State} {r : Rec} (hp : s.pc < 6503) {g : Guard Nat} {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb cm : Option (Src Nat)} {two : Bool} (hl : line s.pc = (g, .cpBulk dw sw dst src sz mb cm two)) (hv : Valid (env k t) s r z) :
    ∀ st ∈ r.own, ∀ l x o, Ev.meet l x o ∉ st := by
  have hc : (env k t).code[s.pc]? = some (line s.pc) := by
    rcases h.text t with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1, List.getElem?_map, List.getElem?_range (by omega)] <;> rfl
  unfold Valid at hv
  rw [hc, hl] at hv
  rcases post_of_step hv with ⟨-, told, pick, hst⟩ | ⟨-, rfl, -⟩
  · obtain ⟨⟨rest, h4, h5⟩, -⟩ := cpBulk_own hst
    intro st hst l x o hmem
    rw [h4] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · obtain ⟨_, -, h6⟩ := List.mem_map.1 hmem; cases h6
    · rw [h5 st hst] at hmem; simp at hmem
  · intro st hst; cases hst

/-- **Every map that a kernel's line names is one that its launch places**, after any admitted execution. -/
theorem named_maps (T : ∀ (κ : Fin S.launches.length) (W : World ⟨S, κ⟩ C), Sums W) (N : ∀ X : Run S C, Counted X) (fine : ∀ X : Run S C, S.prog.Executes X.all X.H → ∀ {e t r k'}, X.H.ev e ≠ .own t r k' .fail) :
    ∀ runs, S.prog.Runs runs → ∀ (E : Type) (G : Exec (ids (Launches.Thread S) (Nat × Nat) (Nat × Nat) Loc S.host) E), S.prog.Executes runs G → G.Admitted →
      ∀ (κ : Fin S.launches.length), Setup ⟨S, κ⟩ C → ∀ (t : Thread ⟨S, κ⟩) (s z : TState Nat) (r : StepOut Loc), Lachesis.Run (env ⟨S, κ⟩ t) (env ⟨S, κ⟩ t).start (runs ⟨κ, t⟩) s → Valid (env ⟨S, κ⟩ t) s r z →
        ∀ g dw sw dst src sz mb cm two n, s.pc < 6503 → line s.pc = (g, .cpBulk dw sw dst src sz mb cm two) → (∀ k, sz ≠ .bytes k) → g.eval (env ⟨S, κ⟩ t) s = some true →
          s.val (env ⟨S, κ⟩ t) (if sw = .sp .global then src else dst) = some n → (S.launches[κ].ℓ.maps.lookup n).isSome := by
  intro runs hr E G he ha κ h t s z r hs hv g dw sw dst src sz mb cm two n hp hl hsz hg hn
  have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 (show s.pc < len by unfold len; omega))
  rw [hl] at hf
  cases sz with
  | bytes x => exact absurd rfl (hsz x)
  | im2col _ => simp at hf
  | tile bs =>
    have hm := copy_meets h hp hl hv
    obtain ⟨W, w1, w2, w3⟩ := World.longer h hr he ha (fine (Run.of h.all ⟨hr.later, hr.2⟩ he ha) he) hs hv hm
    have := tile_map w1 w3 (told_all (T κ W) (N W.X) t _ w1 w3) (show line (W.st t _).pc = _ by rw [w2]; exact hl)
    rw [w2, TState.num_of_val hn] at this
    exact Setup.tmap_maps this
end Lachesis.MegaMoeEightGpus
