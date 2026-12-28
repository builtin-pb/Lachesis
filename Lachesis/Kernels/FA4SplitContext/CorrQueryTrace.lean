import Kernels.FA4SplitContext.CorrQueryRegion
import Kernels.FA4SplitContext.CorrQueryOrigin
import Kernels.FA4SplitContext.CorrQueryPoints
import Kernels.FA4SplitContext.MapResolved

/-! # Recover an exact Q index, including through the indirect V records -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Exec Prepare Tile Loader
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e z : H.E} {k x u b q i j : Nat}
  {r : Record} {y : Ev Location} {w : Entry Location} {v : State}
  {P : Combine.Path H t (Loader.active c p f t b) v 89547}

def Evidence (H : History c S p f a) (x : Nat) (z : H.E) (y : Ev Location) :=
  (∃ fp op, y=.acc ⟨fp,op⟩) ∨
    ∃ e a j, H.X.ev e=.unit z a ∧ H.X.Writes e ∧
      Region j ∧ H.X.In e (Output.atByte x j)

theorem Pays.evidence (pay : Pays H x u e z y) (hu : u<2) : Evidence H x z y := by
  rcases pay with ⟨_,_,_,_,rfl⟩ | ⟨n,tx,v,ev⟩
  · exact .inl ⟨_,_,rfl⟩
  refine .inr ⟨e,_,8*u,ev,by rw [Writes,acc?,ev];rfl,.inl (by omega),?_⟩
  rw [In,fp_unit ev]
  simp only [Access.signal,shared,List.map_map]
  exact List.mem_map.mpr ⟨0,by simp,rfl⟩

theorem Marked.own (mk : Marked H t k z y) (hr : (H.runs t)[k]?=some r) :
    y ∈ r.own.flatten := by
  obtain ⟨_,h,mem⟩ := W15.Check.occurs mk.ev
  cases h.symm.trans hr
  exact mem

theorem Marked.in_unit {b : Access Location H.E .unit} (mk : Marked H t k z y)
    (hr : (H.runs t)[k]?=some r) (he : H.X.ev e = .unit z b) :
    ∃ d ∈ r.unit.flatten, b.fp=d.fp ∧ b.op.writes=d.op.writes := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,named,_⟩ := Prog.own_name hn mk.ev
  cases eq
  obtain ⟨_,_,_,_,_,d,_,get,hy,link,hb⟩ := Prog.unit_name hn he
  cases named.symm.trans link
  cases get.symm.trans hr
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  simp only [Access.mk.injEq] at hb
  exact ⟨d,List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩,
    hb.1,by rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR]⟩

private theorem touched (mk : Marked H t k z (.issue .bulkMb)) (hr : (H.runs t)[k]?=some r)
    (proof : Evidence H x z (.issue .bulkMb)) : ¬Avoids x r := by
  intro no
  rcases proof with ⟨_,_,bad⟩|⟨e,b,j,ev,wr,gap,hit⟩
  · cases bad
  obtain ⟨d,mem,fp,op⟩ := mk.in_unit hr ev
  rw [In,fp_unit ev,fp] at hit
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  apply no d mem _ j gap (lone.mem.mp hit)
  rw [← op]
  simpa only [Writes,acc?,ev,Option.any_some] using wr

private theorem relevant (L : Lane H t b) (U : H.Units)
    (ok : Combine.Checked P (Loader.active c p f t b).length)
    (pos : Combine.Point P k q) (get : (Loader.active c p f t b)[q]?=some w)
    (mk : Marked H t k z y) (proof : Evidence H t.2.1.val z y) (hr : (H.runs t)[k]?=some r) :
    ¬ Elsewhere c p.ℓ f.ℓ t.2.1.val b w := by
  have mem := mk.own hr
  rintro (⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,lo,hi,rfl⟩)
  · obtain ⟨_,_,rfl⟩ := pos.shape get hr
    simp only [tileRec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at mem
    subst y
    exact touched mk hr proof key_away
  obtain ⟨_,_,_,⟨tail,own,clean⟩,_⟩ := pos.shape get hr
  rw [own] at mem
  have issued : y=.issue .bulkMb := by
    obtain ⟨_,_,eq,at_⟩ := H.own mk.ev
    cases eq
    rw [ownAt,hr,Option.bind_some,own,List.getElem?_cons_zero,Option.bind_some] at at_
    exact (List.mem_singleton.mp (List.mem_of_getElem? at_))
  subst y
  obtain ⟨_,_,_,_,_,rfl⟩ := indirect_record L U ok pos get lo hi hr mk.ev
  exact touched mk hr proof value_away

theorem exact_position (L : Lane H t b) (U : H.Units)
    (ok : Combine.Checked P (Loader.active c p f t b).length)
    (sites : Positions c p f t b i j)
    (mk : Marked H t k z y) (proof : Evidence H t.2.1.val z y) :
    ∃ q w, Combine.Point P k q ∧ (Loader.active c p f t b)[q]?=some w ∧
    ((∃ u<2, Due c p.ℓ t.2.1.val u (i+10*u) q w) ∨
     (q=j+2 ∧ Opening t.2.1.val 1 w ∧
       (Loader.active c p f t b)[j]?=some (observe 1353 (shared t.2.1.val 8 8) false))) := by
  obtain ⟨r,hr,mem⟩ := mk.need
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; simp [Wanted] at mem
  obtain ⟨q,w,pos,get,shape⟩ := Combine.at_point P (ok.seen mk.ev) hr ne
  exact ⟨q,w,pos,get,(sites get shape mem).2.resolve_left (relevant L U ok pos get mk proof hr)⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.exact_position
