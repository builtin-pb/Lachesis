import Kernels.FA4Backward.Main.Sites

/-! # The four possible dV and dK issues -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Reduction

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc p s : Nat} {x : Grad}
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem burst_basic : ∀ a ∈ burst t pc x s, Basic D t a := by
  unfold burst
  refine cons_basic .tcLoad (cons_basic .tcWait ?_)
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  have low : 1024 ≤ src t x := by unfold src region; split <;> omega
  exact .store4 (by unfold offset; omega)

theorem ready_basic (sep : p ∈ Init.offsets) :
    ∀ a ∈ ready t p, Basic D t a :=
  append_basic (cons_basic (.poll sep) (one_basic .fence))
    (gate_basic (cons_basic (.poll (by decide)) (one_basic .fence)))

theorem opening_basic : ∀ a ∈ opening D t, Basic D t a :=
  append_basic (picked_basic (one_basic (.signal (by decide)))) (ready_basic (by decide))

private theorem distinct (t : S.Thread) : bid t ≠ 5 := by
    intro e
    have h : group t+1 = 5 := congrArg Fin.val e
    unfold group at h
    omega

theorem sync_basic : ∀ a ∈ syncActs t pc, Basic D t a :=
  cons_basic .fence (one_basic (.bar (distinct t)))

theorem finish_basic : ∀ a ∈ finishStrip t pc, Basic D t a :=
  cons_basic (.bar (distinct t)) (one_basic .warpBarrier)

theorem index_issue (hw : 4 ≤ warp t ∧ warp t < 12) (hx : x ≠ .q) (hs : s < 2) :
    Index D t (issue D t pc x s) (· = .key x s) := by
  dsimp only [issue]
  refine Index.gated fun sel => ?_
  have e : Index D t (picked D t pc [reduce D t x s]) (· = .key x s) :=
    Index.pick fun el => Index.one (.key hw sel el hx hs)
  split
  · exact e.right (cons_basic .commit (one_basic .wait))
  exact e

theorem index (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Index D t (program D t) (fun _ => True) := by
  have hv₀ : Index D t (v0 D t) (· = .key .v 0) :=
    ((index_issue hw (by decide) (by decide)).left sync_basic).right sync_basic
  have hv₁ : Index D t (v1 D t) (· = .key .v 1) :=
    ((index_issue hw (by decide) (by decide)).left sync_basic).right
      (append_basic finish_basic (ready_basic (by decide)))
  have hk₀ : Index D t (k0 D t) (· = .key .k 0) :=
    ((index_issue hw (by decide) (by decide)).left sync_basic).right sync_basic
  have hk₁ : Index D t (k1 D t) (· = .key .k 1) :=
    ((index_issue hw (by decide) (by decide)).left sync_basic).append (by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact .basic (append_basic finish_basic (one_basic .fence) a ha)
      obtain rfl := List.mem_singleton.mp ha
      exact .gate)
  have hv := Index.merge (R:=fun z => z = .key .v 0 ∨ z = .key .v 1)
    ((hv₀.left (append_basic opening_basic (burst_basic (pc:=2769) (x:=.v) (s:=0)))).right (burst_basic (pc:=2800) (x:=.v) (s:=1))) hv₁
    (fun _ => .inl) (fun _ => .inr) (by rintro _ rfl h; cases h)
  have hk := Index.merge (R:=fun z => z = .key .v 0 ∨ z = .key .v 1 ∨ z = .key .k 0)
    (hv.right (burst_basic (pc:=2828) (x:=.k) (s:=0))) hk₀ (fun _ b => b.imp_right .inl) (fun _ h => .inr (.inr h))
    (by rintro _ (rfl|rfl) h <;> cases h)
  exact Index.right (Index.merge (hk.right (burst_basic (pc:=2852) (x:=.k) (s:=1))) hk₁
    (fun _ _ => trivial) (fun _ _ => trivial) (by rintro _ (rfl|rfl|rfl) h <;> cases h))
    (one_basic .exit)

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.index
