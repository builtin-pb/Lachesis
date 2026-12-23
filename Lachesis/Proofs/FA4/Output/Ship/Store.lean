import Proofs.FA4.Output.History
import Proofs.Kit.Copy

/-! # An executed tensor store, with both footprints in copy order

The instruction's actual coordinates are the ones checked by the staging
trace. Clipping removes exactly the same pairs on both sides of the copy.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.Flow Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i g u n : Nat} (H : History d f G)

include H

private theorem store_pairs {src dst : List Loc} {v : Val}
    (ho : Occurs ℓ t (f.wins t) ((Op.store g u).point i 0) (.store g u))
    (he : (runs t)[n]? = some (storeRec src dst v))
    (hp : f.pos t n = (Op.store g u).point i 0) :
    ∃ m ps, mapAt ℓ d 8 = some m ∧
      m.bytes (oCoords ℓ (work ℓ t.1 i) g u) (1024 + (oBase g + 16384*u)) = some ps ∧
      (ps.filterMap fun p => p.1.map fun _ => p.2).mapM
        ((ℓ.env d t.1 t.2).locate (.sp .shared) 1) = some src ∧
      (ps.filterMap Prod.fst).mapM (ℓ.allocLoc 1) = some dst ∧
      ∃ guard a b cs, d.body[(f.pos t n).pc]? = some (guard,
        .cpBulk (.sp .global) (.sp .shared) a b (.tile [cs]) none none false) := by
  obtain ⟨s,l,pc,c,base,x,x',hs,hi,_,hm,hpos,hpc,hf,hseen,hvld,_⟩ :=
    (H.book.check Cut.Labels.matrix).step he
  have hsite := hpos.symm.trans hp
  have ho' : s.o = i+1 := congrArg Point.outer hsite
  have ht : i < passes ℓ t.1 := ho.2.1
  obtain ⟨_,_,_,hg,hu⟩ := ho.2.2.1
  obtain ⟨y,rfl,hy⟩ := (Matrix.observed hi hm).staging ((Matrix.stageOp_iff hs).mpr (hsite.symm ▸ ho))
  simp only [Op.matches,decide_eq_true_eq] at hy
  subst y
  obtain ⟨instr,ds,⟨guard,hcode,hon⟩,hargs⟩ := hseen
  have ha := hargs.matrix
  simp only [Call.eval,List.map_cons,Term.eval,mapM_head] at ha
  obtain ⟨dst',src',cs,rfl,h₁,h₀,h₂⟩ := ha
  obtain ⟨c,hstep⟩ := took hcode hon hf hvld
  have hmt : (((ℓ.prog d).env t).tmap (x.num ((ℓ.prog d).env t) dst')).isSome := by
    rw [TState.num_of_val h₁]
    cases hm : ((ℓ.prog d).env t).tmap _ with
    | some _ => rfl
    | none =>
      rcases c with ⟨_ | _, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩ <;>
        simp [Instr.step, Env.dests, Option.bind_eq_some_iff, storeRec, h₁, hm] at hstep
  obtain ⟨m,ps,ls,ld,w,hmap,hbytes,hls,hld,hr,_⟩ := step_cpTileStore hmt hstep
  cases hr
  have hcs := congrArg (List.map (toInt 32)) (TState.map_num_of_mapM h₂)
  rw [Cut.Slice.word,ho',Nat.add_sub_cancel,
    (Cut.rows H.book.input.contract ht hg (by decide : 0 < 128) base s.j).1 _ hu,
    List.map_map,Function.comp_def] at hcs
  rw [TState.num_of_val h₀,hcs] at hbytes
  rw [TState.num_of_val h₁] at hmap
  refine ⟨m,ps,?_,hbytes,hls,?_,guard,dst',src',cs,?_⟩
  · rw [mapAt_eq H.book.input.decode]
    exact hmap
  · exact mapM_of_imp (fun x _ h =>
      (locate_global H.book.input.decode ℓ t.1 t.2 1 x).symm.trans h) hld
  · rw [hpos]
    rw [hpc] at hcode
    exact hcode

/-- The winning epilogue lane issues one store for each 64-column box.
Retain the record, events and locations to follow each byte of the copy. -/
theorem store (t : Thread ℓ) (hi : i < passes ℓ t.1) (hg : g < 2) (hu : u < 2) :
    ∃ s : Thread ℓ, ∃ n src dst v j r w m ps,
      s.1 = t.1 ∧ (runs s)[n]? = some (storeRec src dst v) ∧
      G.ev j = .own s (s,n) 0 (.issue .bulkGroup) ∧
      G.ev r = .unit j ⟨src,.read .weak (.feed .src) v⟩ ∧
      G.ev w = .unit j ⟨dst,.copy r⟩ ∧ Drain f G s i g u j r ∧
      mapAt ℓ d 8 = some m ∧
      m.bytes (oCoords ℓ (work ℓ t.1 i) g u) (1024 + (oBase g + 16384*u)) = some ps ∧
      (ps.filterMap fun p => p.1.map fun _ => p.2).mapM
        ((ℓ.env d s.1 s.2).locate (.sp .shared) 1) = some src ∧
      (ps.filterMap Prod.fst).mapM (ℓ.allocLoc 1) = some dst ∧
      ∃ guard a b cs, d.body[(f.pos s n).pc]? = some (guard,
        .cpBulk (.sp .global) (.sp .shared) a b (.tile [cs]) none none false) := by
  obtain ⟨x,hx,hx'⟩ := H.matrix.of_cta t (13*32) (by decide)
  obtain ⟨s,⟨hc,hs,hw⟩,-⟩ := f.unique x
  have hc := hc.trans hx
  have lane : s.2.val/32 = 13 := hs.trans (by rw [hx'])
  have ht : i < passes ℓ s.1 := by rw [hc]; exact hi
  have ho : Occurs ℓ s (f.wins s) ((Op.store g u).point i 0) (.store g u) :=
    occurs ht ⟨lane,hw,rfl,hg,hu⟩
  obtain ⟨n,r₀,he,hp,hrec⟩ := H.staging.at_point ho (H.reached (H.staging.required ⟨_,ho⟩))
  obtain ⟨src,dst,v,rfl,hsrc,_⟩ := hrec
  change (runs s)[n]? = some (storeRec src dst v) at he
  obtain ⟨j,r,w,hj,hr,hw',-⟩ := H.matrix.events.store_events he
  obtain ⟨m,ps,hmap,hb,hls,hld⟩ := H.store_pairs ho he hp
  rw [hc] at hb
  refine ⟨s,n,src,dst,v,j,r,w,m,ps,hc,he,hj,hr,hw',?_,hmap,hb,hls,hld⟩
  refine ⟨ht,lane,hw,hg,hu,⟨⟨n,_,(List.getElem?_eq_some_iff.mp he).1,hp,hj⟩,
    ⟨by simp [Exec.issueOf,hr],by simp [Exec.asyncOp,hj]⟩,.unit_read hr⟩,?_,_,_,hr⟩
  intro l hl
  simp only [Exec.In,Exec.fp,hr] at hl
  obtain ⟨k,hk,rfl⟩ := hsrc _ hl
  exact ⟨oBase g+16384*u+k,by omega,by omega,rfl⟩

#print axioms store

end Lachesis.FA4.Out.History
