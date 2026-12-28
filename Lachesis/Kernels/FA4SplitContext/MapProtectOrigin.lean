import Kernels.FA4SplitContext.MapProtectPC
import Kernels.FA4SplitContext.InitFresh
import Kernels.FA4SplitContext.FInspect
import Kernels.FA4SplitContext.PrepareIsolation

/-! # Applying the instruction classification to the issued graph -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record} {l : Loc}
  (H : History c S p f a) {w i : H.E} {q : S.Thread × Nat} {k : Nat} {y : Ev Location}

theorem noLateFresh : NoLateFresh H := by
  intro t r s v ht lower _ h fp cap mem
  obtain ⟨lt,_,_,_⟩ := decoded_step H ht h
  have init := ((Effect.placement H ht h).1 _ mem).1 cap rfl
  exact lower.not_gt ((Effect.sites lt).2.1 init)

theorem unit_not_global (ht : t.1.val = 1) {b : Access Location H.E .unit} {a : Location}
    (event : H.X.ev w = .unit i b) (issue : H.X.ev i = .own t q k y)
    (writes : H.X.Writes w) (atW : H.X.In w a) (space : H.X.space a = .global) :
    False := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨u,n,d,j,r,b0,_,hr,hb0,hi,hb⟩ := Prog.unit_name hn event
  obtain ⟨_,_,_,hi',_⟩ := Prog.own_name hn issue
  have same : u = t := by cases hi.symm.trans hi'; rfl
  subst u
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at run hr
  simp only [Access.mk.injEq] at hb
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hb0
  simp only [Writes,acc?,event,Option.any_some] at writes
  rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at writes
  rw [In,fp_unit event,hb.1] at atW
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp atW
  rw [H.graph.space] at space
  exact (Effect.placement H ht step).2 st (List.mem_of_getElem? hs) b0
    (List.mem_of_getElem? hj) writes u hu space

theorem heap_step (F : Frame H) (ht : t.1.val = 1) (ev : H.X.ev w = .own t q k y)
    (wr : H.X.Writes w) (hit : H.X.In w (none,l)) :
    ∃ j b s r z d, q = (t,j) ∧ y = .acc d ∧ (H.runs t)[j]? = some r ∧
      b.pc = 31 ∧ Knows b (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)) ∧
      Corr.Route H t 33 b (j-33) s ∧ Next (S.prog.env t) s r z ∧
      (S.prog.env t).code[s.pc]? = some (lineAt s.pc) ∧
      Effect.permitted s.pc (lineAt s.pc).2 := by
  obtain ⟨j,h,rfl,own⟩ := H.own ev
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
  cases y with
  | acc d =>
    simp only [Writes,acc?,ev,Option.any_some,Warp.writes_mapR] at wr
    rw [In,fp_own ev] at hit
    obtain ⟨⟨κ,a⟩,ha,byte⟩ := List.mem_map.mp hit
    have visible : ¬ Seed.Quiet r := by
      intro quiet
      have place := quiet.2 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj) (κ,a) ha
      have owner := H.raw_owner own ha
      subst κ
      rcases place with ⟨n,o,eq⟩|⟨x,u,μ,m,eq⟩
      · obtain rfl : a = .byte n none o := eq
        cases byte
      obtain rfl : a = .meet x u μ m := eq
      cases byte
    obtain ⟨b,s,z,seed,kn,path,step⟩ := inspect F ht ev hr visible
    obtain ⟨lt,line,_⟩ := decoded_step H ht step
    refine ⟨j,b,s,r,z,d,rfl,rfl,hr,seed,kn,path,step,line,(Effect.sites lt).2.2 ?_⟩
    have facts := (Effect.placement H ht step).1 d
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
    exact (facts.2 wr _ ha).resolve_left fun h => h (by rw [byte]; rfl)
  | _ => simp [Writes,acc?,ev] at wr

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.noLateFresh
#print axioms Lachesis.FA4SplitContext.Tile.heap_step
