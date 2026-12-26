import Kernels.GemmFp4.UnitLife
/-! # The lifetimes required for the data bytes and cells -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)


  {l : Loc}

theorem direct_at {owner pc : Nat} {ls : List Loc} {o : Op Empty .thread}
    (form : Own pc owner ls o) (soft : Soft l) (mem : l ∈ ls) : Direct pc owner o.writes l := by
  cases form with
  | data at_ => exact at_ _ mem
  | word hi =>
    obtain ⟨_,_,rfl⟩ := mem_bytes.mp mem
    exact (soft_out (by omega) soft).elim
  | sync count =>
    cases List.mem_singleton.mp mem
    cases l <;> contradiction
  | cells cs => obtain ⟨_,_,_,rfl⟩ := cs _ mem; exact soft.elim
  | _ => cases List.mem_singleton.mp mem; exact soft.elim

include a h hr hx ad done
theorem soft_life (soft : Soft l) (remote : X.Remote e l) :
    X.InLifetime (X.home l) e := by
  have mem := remote.2.1
  cases ev : X.ev e with
  | init => exact (remote_not_init remote ⟨_,_,ev⟩).elim
  | unit g b =>
    exact unit_life a h hr hx ad done remote ev
      (unit_soft a h hr hx ad ev soft (by simpa [Exec.In,fp,ev] using mem))
  | own t q k x =>
    cases x with
    | acc b =>
      simp only [Exec.In,fp,ev,Ev.fp] at mem
      rcases direct_at (owned_event a h hr hx ad ev).choose_spec soft mem with ⟨outer,_⟩|⟨o,rfl,_⟩
      · exact (local_data hx remote outer).elim
      exact (remote.2.2.2 (by rw [origin_own hx ev,location_home hx];rfl)).elim
    | _ =>
      have hm := remote.1
      simp [IsMemOp,Reads,Writes,acc?,ev] at hm

theorem cell_life (remote : X.Remote e (.cell u i n)) :
    X.InLifetime (X.home (.cell u i n)) e := by
  obtain ⟨nm,_,_,named,_⟩ := id hx
  rcases cell_event a h hr hx ad named (remote_not_init remote) remote.1 remote.2.1 with
    ⟨_,_,ev,mv⟩|grant|⟨_,_,_,_,_,home,_,_,_,ev⟩
  · exact unit_life a h hr hx ad done remote ev mv
  · exact grant_life a h hr hx ad done remote grant
  exact (remote.2.2.2 (by rw [origin_own hx ev,location_home hx];exact home)).elim

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.soft_life
#print axioms Lachesis.GemmFp4.cell_life
