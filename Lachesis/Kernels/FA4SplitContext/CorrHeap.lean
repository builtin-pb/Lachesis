import Kernels.FA4SplitContext.CorrWarp
import Kernels.FA4SplitContext.MapProtectDomains

/-! # Crossing from the heap classification into the correction script
Dispatch and the decoded global instruction force both the role and
the ordinary-store form before inspecting its data. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Exec Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E} {l : Loc}
  {x : Buffer} {i : Nat}

section
variable {e : Env Reg Location} {s z : State} {r : Record} {g : Guard Reg}
  {width : Nat} {ptr : Src Reg} {xs : List (Src Reg)}
  {b : Access Location Empty .thread}
  (line : e.code[s.pc]? = some (g,.st .weak (.sp .global) width ptr xs))
include line

private theorem weak (run : Valid e s r z) (hit : Ev.acc b ∈ r.own.flatten) :
    ∃ v, b.op = .write .weak v := by
  unfold Valid at run
  rw [line] at run
  rcases post_of_step run with ⟨u,v,_,yes⟩|⟨_,rfl,_⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at yes
    obtain ⟨addr,_,ls,_,ns,_,rfl,_⟩ := yes
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hit
    obtain ⟨⟨row,w⟩,_,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨_,rfl⟩
  simp at hit

private theorem weak_step (step : Next e s r z) (hit : Ev.acc b ∈ r.own.flatten) :
    ∃ v, b.op = .write .weak v := by
  rcases step with h|h
  · exact weak line h hit
  cases h with
  | error => simp [StepOut.fail] at hit
  | @unset _ _ _ _ full _ _ _ _ run _ =>
    simp [StepOut.fail] at hit
    exact weak (s:={s with regs:=full}) line run (List.mem_flatten.mpr hit)

end

theorem writes_partial (F : Frame H) (ht : t.1.val = 1)
    (who : H.X.thOf w = some t) (wr : H.X.Writes w) (hit : H.X.In w (none,l))
    (hx : x ∈ [Buffer.part,.logs]) (hi : i < c.bytes x) (at_ : AtByte f.ℓ (c.base x+i) (none,l)) :
    t.2.2.val/128 = 2 ∧ ∃ q k fp v, H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩) := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit j d =>
    obtain ⟨u,_,_,_,_,_,issue⟩ := H.issuer ev
    have same : u = t := by simpa [thOf,ev,issue] using who
    subst u
    exact (unit_not_global H ht ev issue wr hit (by rw [H.graph.space]; rfl)).elim
  | own u q k y =>
    have same : u = t := by simpa [thOf,ev] using who
    subst u
    obtain ⟨j,b,s,r,z,d,rfl,rfl,hr,seed,kn,path,step,line,good⟩ := heap_step H F ht ev wr hit
    simp only [Effect.permitted,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq,
      Nat.ble_eq,Bool.not_eq_true'] at good
    rcases good with (site|⟨⟨lo,hi'⟩,map⟩)|⟨⟨lo,hi'⟩,corr⟩
    · have warp := (atDispatch ht path seed kn).1 (by omega) (by omega)
      have code : lineAt s.pc = (none,W15.Check.addTicket) := by rw [site]; rfl
      rw [code] at line
      obtain ⟨v,_,rfl,rfl⟩ := W15.ticketEvent ht warp path seed kn site line hr step ev
      have fp : H.X.fp w = (arrayBytes c p.ℓ .counter 0 4).map (none,·) := by
        rw [fp_own ev]
        exact H.heap_names (i:=1) (by simp [H.launches])
          (fun _ => bytesAt.heap (H.bytes .counter (off:=0) (n:=4) (le_refl 4)))
      rw [In,fp] at hit
      obtain ⟨n,hn,atN⟩ := W15.belongs H (x:=.counter) (i:=0) (j:=4) (le_refl 4) (by simpa using hit)
      rw [(at_.same H.contract hi hn atN).1] at hx
      simp at hx
    · cases eq : lineAt s.pc with
      | mk g op =>
        rw [eq] at map line
        obtain ⟨d,hd,loc⟩ := map_protected H ht path seed kn lo hi' line map step hr ev wr hit
        have hx' := (map_slot H ht).1
        have mem : AtByte f.ℓ (c.base .maps+(128*t.2.1.val+d)) (none,l) := by
          rwa [← Nat.add_assoc]
        rw [(at_.same H.contract hi (by change 128*t.2.1.val+d < 128*c.slots; omega) mem).1] at hx
        simp at hx
    refine ⟨atCorrection ht path seed kn lo hi',?_⟩
    obtain ⟨_,m,eq,h⟩ := H.own ev
    cases eq
    rw [ownAt,hr,Option.bind_some] at h
    obtain ⟨st,hs,hm⟩ := Option.bind_eq_some_iff.mp h
    have raw : Ev.acc d ∈ r.own.flatten := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hm⟩
    cases eq : lineAt s.pc with
    | mk g op =>
      rw [eq] at line corr
      change Corr.clean op = false at corr
      unfold Corr.clean at corr
      split at corr
      · obtain ⟨v,hv⟩ := weak_step line step raw
        exact ⟨j,k,d.fp,v,by rw [← hv]; try rfl⟩
      contradiction

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.writes_partial
