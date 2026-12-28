import Kernels.FA4SplitContext.TileSetup
import Kernels.FA4SplitContext.PrepareLanes
import Proofs.Kit.Warp.Arrivals

/-! # Every forward warp's synchronization words

At a possible malformed suffix, the tensor-memory instructions can issue
before a warp meeting or arrive a second time after the first wait. Use
the footprint theorem for arbitrary positioning of this rendezvous. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Warp
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i : Nat} {r : Record} {s z : TState Reg} {op : Instr Reg} {wr : Bool}
  (H : History c S p f a) (ht : t.1.val = 1)

def outside (_ : Bool) (l : Location) : Prop :=
  ∀ x w μ m, l.2 ≠ .meet x w μ m

private theorem separate {l : Location} (h : Placed (S.prog.env t) op wr l) :
    outside wr l := by
  intro x w μ m
  rcases h with ⟨_,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|alloc|wg
  · rw [History.locate] at loc
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp loc
    exact (Warp.locate_np (ℓ := S.launches[t.1].ℓ) (d := S.launches[t.1].d) t.2 hl).1 x w μ m
  · rw [History.bar]; simp
  · rw [Launches.env_own,Launches.late]
    split <;> intro h <;> cases h
  · have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    rw [eq] at alloc
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp alloc
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hl
    simp
  · rw [Launches.env_own,Launches.late] at wg
    split at wg <;> cases wg <;> simp

set_option maxRecDepth 100000 in
theorem unpaired : forward.program.paired = false := by decide +kernel

include H ht in
private theorem valid (hv : Valid (S.prog.env t) s r z) :
    ∃ s μ, Fp outside (S.prog.env t) s μ r := by
  have plain : S.launches[t.1].multi = [] := by
    rw [Tile.second H ht]
    exact (H.contract.device f (by simp)).2.2.2.1
  have pair : (S.prog.env t).pair = none := by
    have hp : S.launches[t.1].d.paired = false := by rw [Tile.second H ht,Tile.kernel H,unpaired]
    have ren := Launches.pair_own t
    rw [Launches.own_plain plain,Warp.env_pair hp] at ren
    cases eq : (S.prog.env t).pair
    · rfl
    rw [eq] at ren
    contradiction
  have multi : (S.prog.env t).multi = [] := by
    rw [Launches.env_own,Launches.own_plain plain,Launches.late]
    split <;> rfl
  obtain ⟨_,op,_,h⟩ := Warp.step_fp pair hv multi
  exact ⟨_,_,h.mono rfl rfl (fun _ _ => separate)⟩

theorem places (hr : (H.runs t)[i]? = some r) (ht : t.1.val = 1) :
    ∃ s μ, Fp outside (S.prog.env t) s μ r := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at run hr
  rcases step with hv | fail
  · exact valid H ht hv
  cases fail with
  | error => exact ⟨(S.prog.env t).start,0,Fp.plain (by simp [StepOut.fail]) (by simp [StepOut.fail,Beside])⟩
  | unset _ _ _ hv _ =>
    obtain ⟨s,μ,hu,pre,sync,post,eq,hs,hp,hd⟩ := valid H ht hv
    refine ⟨s,μ,hu,pre,sync,post ++ [[.fail]],?_,hs,hp,?_⟩
    · simp [StepOut.fail,eq]
    intro st h
    rcases List.mem_append.mp h with h|h
    · exact hd _ h
    cases List.mem_singleton.mp h
    simp [Beside]

theorem check (ht : t.1.val = 1) (hr : (H.runs t)[i]? = some r)
    {k j x w μ m} {b : Access Location Empty .thread}
    (hb : (r.own[k]?).bind (·[j]?) = some (.acc b))
    (hl : (some 1,Loc.meet x w μ m) ∈ b.fp) :
    let l := (some 1,Loc.meet x w μ m)
    ∃ n, x = t.2.1.val ∧ w = t.2.2.val/32 ∧ b.fp = [l] ∧
      (∃ o ins, (r.own[n]?).bind (·[0]?) = some (.meet l o ins)) ∧
      (∃ sem v, (r.own[n+1]?).bind (·[0]?) =
        some (.acc ⟨[l],.read sem (.wait (.reached ((S.prog.env t).peers μ))) v⟩)) ∧
      (∀ k' j' y o ins, (r.own[k']?).bind (·[j']?) = some (.meet y o ins) → k' = n ∧ j' = 0) ∧
      ((k = n ∧ j = 1 ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        (n+1 < k ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        ∃ sm count v, b.op = .read sm (.wait (.reached count)) v) := by
  obtain ⟨s,d,h⟩ := places H hr ht
  obtain ⟨pre,y,ord,u,post,eq,loc,fp,uniq,kind⟩ :=
    h.meetAt (fun _ no => no x w μ m rfl) hb hl
  have raw := loc
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at raw
  obtain ⟨_,rfl,rfl,rfl,_⟩ := raw
  refine ⟨pre.length,rfl,rfl,fp,?_,?_,uniq,kind⟩
  · refine ⟨⟨s.pc,y⟩,u.ins,?_⟩
    simp [eq,List.append_assoc,syncEvs,meetEv,loc]
  · refine ⟨(if ord then .strong .acquire .cta else .weak),u.own 1,?_⟩
    simp [eq,List.append_assoc,syncEvs,loc]

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.check
