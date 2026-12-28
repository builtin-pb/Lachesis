import Kernels.FA4Backward.Main.ReductionCover
import Kernels.FA4Backward.Bounded

/-! # Multiplicity of global updates independent of numerical correctness

The count includes updates whose contribution happens to be zero.
Labels index the updates in any order of arrival. An empty label
list excludes every classified main-launch update to the word.
The classifier of main writes supplies `Issued` and the control proof
supplies `Once`. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {y : Cell}
  {ls : List Loc} {q : Nat}

theorem exists_update (D : Setup S) (ex : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hy : y.Valid D.c)
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hq : q ∈ labels D.c y) :
    ∃ e, Issued D H e ∧ H.X.Writes e ∧ H.X.ctaOf e = (1,writer D.c y q) ∧
      H.X.fp e = ls.map (none,·) := by
  obtain ⟨t,p,a,k,j,n,u,o,r,e,b,hj,addr,owner,hr,own,_,upd,fp,_⟩ :=
    produced D (fun _ => Main.complete ex hc) ex hy hq bytes
  have issued : Issued D H e :=
    ⟨t,n,y.x,q,p,a,k,u,o,b,hr,own,by rw [Exec.issueOf,upd]⟩
  have wr := (Bulk.update_mem upd).2.1
  have hg : ∀ l ∈ Bulk.word (D.localBytes t a (4*k)) j, H.X.space l = .global := by
    obtain ⟨ws,sub,eq⟩ := b.window hj
    rw [eq,← b.1.launch]
    intro z hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hz
    obtain ⟨m,d,rfl⟩ := bytesAt.heap sub hl
    exact H.heap t m d
  have ct := Bulk.cta own upd hg
  obtain ⟨_,_,_,_,_,ctas,_⟩ := H.graph
  rw [ctas] at ct
  exact ⟨e,issued,wr,ct.trans (Prod.ext b.1.launch owner.symm),fp⟩

/-- There is one update per label and no others at any byte. The
universal quantifier on `l` concerns one and the same list of events. -/
theorem exact_once (D : Setup S) (ex : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (once : Once D H) (hy : y.Valid D.c)
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls) :
    ∃ ev : Nat → H.E,
      (∀ q ∈ labels D.c y, H.X.ctaOf (ev q) = (1,writer D.c y q) ∧
        H.X.fp (ev q) = ls.map (none,·)) ∧
      ((labels D.c y).map ev).Nodup ∧
      ∀ l ∈ ls, ∀ e, (Issued D H e ∧ H.X.Writes e ∧ H.X.In e (none,l)) ↔
        e ∈ (labels D.c y).map ev := by
  classical
  have all := ex
  obtain ⟨_,_,cover,_⟩ := all
  obtain ⟨fallback,_⟩ := cover (.init (none,.heap 0 0)) (by simp [Prog.evAt])
  let ev (q : Nat) := if h : q ∈ labels D.c y then
    (exists_update D ex hc hy bytes h).choose else fallback
  have each (q) (hq : q ∈ labels D.c y) :
      Issued D H (ev q) ∧ H.X.Writes (ev q) ∧ H.X.ctaOf (ev q) = (1,writer D.c y q) ∧
        H.X.fp (ev q) = ls.map (none,·) := by
    dsimp only [ev]
    rw [dif_pos hq]
    exact (exists_update D ex hc hy bytes hq).choose_spec
  refine ⟨ev,fun q hq => (each q hq).2.2,?_,?_⟩
  · refine List.nodup_range.map_on fun p hp q hq eq => Collect.writer_injective D.inv.sizes y ?_
    exact (Prod.mk.inj (((each p hp).2.2.1.symm.trans
      (congrArg H.X.ctaOf eq)).trans (each q hq).2.2.1)).2
  intro l hl e
  have present (q) (hq : q ∈ labels D.c y) : H.X.In (ev q) (none,l) := by
    rw [Exec.In,(each q hq).2.2.2]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  constructor
  · rintro ⟨b,wr,hit⟩
    obtain ⟨⟨q,hq,ct⟩,_⟩ := b.rmw (Layout.stored hy) bytes hl hit wr
    obtain ⟨chosen,ww,cta,_⟩ := each q hq
    have same := b.unique chosen once (Layout.stored hy) bytes hl hit wr
      hl (present q hq) ww (ct.trans cta.symm)
    exact List.mem_map.mpr ⟨q,hq,same.symm⟩
  intro mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  exact ⟨(each q hq).1,(each q hq).2.1,present q hq⟩

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.exact_once
