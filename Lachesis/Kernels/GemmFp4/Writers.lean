import Kernels.GemmFp4.PutStage
import Kernels.GemmFp4.WriterSites

/-! # Only the allocating lane writes the address word or handoff byte -/
namespace Lachesis.GemmFp4
open Front Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
variable {ℓ : KLaunch} {issued : Thread ℓ → List (StepOut Loc)} {E : Type}
  {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

theorem writers (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (hi : (ℓ.prog text.program).Issued issued)
    {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted) : Writers issued X := by
  have both {pass : Bool} {l : Loc} {u : Nat} {w : E}
      (target : pass = true ∧ l = .hand u ∨ pass = false ∧ ∃ j < 4, l = octet u (hand+j))
      (wr : X.Writes w) (real : ¬X.IsInit w) (mem : X.In w l) :
      GrantAt issued X w (fun t => if pass then if rank t = 1 then 4 else 5 else if rank t = 1 then 3 else 6) := by
    have source {t : Thread ℓ} {i : Nat} {r : StepOut Loc} (limit : i ≤ stop t) (read : (issued t)[i]? = some r) (hit : Touch r l true) :=
      allocation h a hi hx ad (u := u) limit read (by
        rcases target with ⟨_,rfl⟩ | ⟨_,j,hj,rfl⟩
        · exact .inl hit
        exact .inr ⟨j,hj,hit⟩)
    obtain ⟨name,_,_,ev,_⟩ := hx.events
    cases he : X.ev w with
    | init => exact (real ⟨_,_,he⟩).elim
    | own t rr k x =>
      obtain ⟨i,j,rfl,_,at_⟩ := Prog.own_name ev he
      obtain ⟨r,read,entry⟩ := Option.bind_eq_some_iff.mp at_
      cases x with
      | acc b =>
        simp only [Exec.In,Exec.fp,he,Ev.fp] at mem
        simp only [Exec.Writes,Exec.acc?,he,Option.any_some,writes_mapR] at wr
        obtain ⟨_,_,took⟩ := source (hx.past he) read (wr ▸ Touch.own entry mem)
        obtain ⟨grant,eq,own⟩ := (puts_at h target took).2 _ _ b entry wr mem
        subst k
        exact ⟨t,i,r,.acc b,read,grant,own,he⟩
      | _ => simp [Exec.Writes,Exec.acc?,he] at wr
    | unit i b =>
      obtain ⟨t,k,u,j,r,b0,_,read,hit,index,hb⟩ := Prog.unit_name ev he
      simp only [Access.mk.injEq] at hb
      simp only [Exec.In,Exec.fp,he] at mem
      simp only [Exec.Writes,Exec.acc?,he,Option.any_some] at wr
      rw [← writes_mapR name,hb.2,writes_mapR] at wr
      rw [hb.1] at mem
      simp only [Option.bind_eq_some_iff] at hit
      obtain ⟨us,hu,hj⟩ := hit
      obtain ⟨_,_,took⟩ := source (hx.unit ev index) read (.inr ⟨us,List.mem_of_getElem? hu,b0,List.mem_of_getElem? hj,mem,wr⟩)
      simp [(puts_at h target took).1] at hu
  refine ⟨fun _ _ => both (pass := true) (.inl ⟨rfl,rfl⟩),fun _ c l byte => ?_⟩
  exact both (pass := false) (.inr ⟨rfl,mem_bytes.mp byte⟩)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.writers
