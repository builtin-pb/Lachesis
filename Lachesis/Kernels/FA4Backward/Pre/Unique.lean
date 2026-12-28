import Kernels.FA4Backward.Pre.Workspace
import Kernels.FA4Backward.Pre.Produced

/-! # Unique preprocessing stores in an execution

Compare physical bytes after allocation and launch mapping. The script
classifies even a partial execution. Completion supplies the witnesses
and the exact 32-bit values in the two statistics buffers.
-/

namespace Lachesis.Backward.Pre
open Front Setup Exec

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {z z' : H.E} {l : Loc} {x : Buffer} {b h i w : Nat}

/-- The same thread may store to a number of rows. Apply the same
position map to both writes once their issuing thread is identified. -/
theorem Active.unique (ht : Active D t) (hu : Active D u) (ok : H.Sound)
    (who : H.X.thOf z = some t) (who' : H.X.thOf z' = some u)
    (wr : H.X.Writes z) (wr' : H.X.Writes z')
    (hit : H.X.In z (none,l)) (hit' : H.X.In z' (none,l)) : z = z' := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨x,hx,p,hp,loc,left⟩ := Classical.choose_spec (ht.workspace ok hn) who wr hit
  obtain ⟨y,_,q,hq,loc',right⟩ := Classical.choose_spec (hu.workspace ok hn) who' wr' hit'
  obtain ⟨rfl,rfl⟩ := D.inv.fresh_byte hx hp hq loc loc'
  rcases left with ⟨rfl,clear⟩|⟨buf,cta,lane,named⟩
  · rcases right with ⟨_,clear'⟩|⟨bad,_⟩
    · exact clear.unique clear' ok hit hit'
    simp at bad
  rcases right with ⟨rfl,_⟩|⟨_,cta',lane',named'⟩
  · simp at buf
  have same := Setup.thread_ext (ht.launch.trans hu.launch.symm)
    (cta.trans cta'.symm) (lane.trans lane'.symm)
  subst u
  exact inj (named.trans named'.symm)

/-- A recorded scalar yields its own event in the graph and maps
to the word at the original host address. The instruction itself
discards high bits, so at this point we keep the reduction modulo 2³². -/
theorem Saved.store (s : Saved D H b h i x w) (hx : x = .dot ∨ x = .log₂)
    (all : S.prog.Executes H.runs H.X) :
    ∃ t : S.Thread, ∃ n z ls, AtRow D b h i t ∧
      bytesAt D.A.ℓ (statistic D.c x b h i) 4 = some ls ∧
      H.X.ev z = .own t (t,n) 0 (.acc
        ⟨D.localBytes t (statistic D.c x b h i) 4,.write .weak (w % 2^32)⟩) ∧
      H.X.fp z = ls.map (none, ·) := by
  obtain ⟨t,row,n,hr⟩ := s
  have ok := row.toActive.stat_access hx (show packedRow h i < 128 by unfold packedRow; omega)
  rw [stat,row.by_batch,row.by_head,row.by_token] at ok
  obtain ⟨ls,hb,hm,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have entry : ownAt H.runs t n 0 0 = some (.acc
      ⟨D.localBytes t (statistic D.c x b h i) 4,.write .weak (w % 2^32)⟩) :=
    History.store (k:=0) (v:=w) hr (by decide) rfl
  obtain ⟨z,he⟩ := all.own_event entry
  refine ⟨t,n,z,ls,row,hb,he,?_⟩
  rw [fp_own he]
  simp only [Ev.fp,hm,D.inv.mapped_bytes D.ls hb]

/-- The last addition, multiplication or selection already produces a
32-bit word, including every allowed NaN payload. Each of the four
bytes sees the same unique preprocessing store. No fact about writes
by later launches is assumed. -/
theorem produced_words (D : Setup S) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (cf : Confined D.c D.A.ℓ H.X)
    (hb : b < D.c.batch) (hh : h < D.c.channels .q) (hi : i < D.c.queries) :
    ∃ dot log, (∀ T : Table, T.dot b h i = dot → T.log₂ b h i = log →
      Prepared D.c D.A.ℓ T b h i) ∧
    ∀ x w, (x = Buffer.dot ∧ w = dot ∨ x = .log₂ ∧ w = log) →
      w < 2^32 ∧ ∃ ls z, bytesAt D.A.ℓ (statistic D.c x b h i) 4 = some ls ∧
        H.X.fp z = ls.map (none, ·) ∧ H.X.wv z = .num w ∧
        H.X.Writes z ∧ ¬H.X.IsInit z ∧ H.X.IsThread z ∧
        (∃ t, AtRow D b h i t ∧ H.X.thOf z = some t) ∧
        ∀ l ∈ ls, H.X.In z (none,l) ∧ ∀ e u, H.X.Writes e → H.X.thOf e = some u →
          u.1.val = 0 → H.X.In e (none,l) → e = z := by
  obtain ⟨dot,log,sd,sl,prepared⟩ := produced D all hc cf hb hh hi
  refine ⟨dot,log,prepared,?_⟩
  intro x w pair
  have hx : x = .dot ∨ x = .log₂ := pair.imp And.left And.left
  let T : Table := ⟨fun _ _ _ => dot,fun _ _ _ => log,fun _ _ _ _ => 0,fun _ _ _ _ => 0⟩
  obtain ⟨hl,_,stage,_,add,eq⟩ := prepared T rfl rfl
  have fits : w < 2^32 ∧ Saved D H b h i x w := by
    rcases pair with ⟨rfl,hw⟩|⟨rfl,hw⟩ <;> rw [hw]
    · refine ⟨?_,sd⟩
      change stage 4 0 = dot at eq
      rw [← eq]
      exact AluOp.gives_f32_lt (add 3 (by decide) 0 (by decide))
    refine ⟨?_,sl⟩
    split at hl
    · change log = 0 at hl
      rw [hl]; decide
    exact AluOp.gives_f32_lt hl
  obtain ⟨t,n,z,ls,row,bytes,he,fp⟩ := fits.2.store hx all
  rw [Nat.mod_eq_of_lt fits.1] at he
  have who : H.X.thOf z = some t := by rw [thOf,he]
  have wr : H.X.Writes z := by rw [Writes,acc?,he] <;> rfl
  refine ⟨fits.1,ls,z,bytes,fp,?_,wr,?_,⟨_,_,_,_,he⟩,⟨t,row,who⟩,?_⟩
  · rw [wv,acc?,he] <;> rfl
  · simp [IsInit,he]
  intro l mem
  have hit : H.X.In z (none,l) := by
    rw [In,fp]
    exact List.mem_map.mpr ⟨l,mem,rfl⟩
  exact ⟨hit,fun e u hw hu active overlap =>
    (row.toActive.unique (u:=u) ⟨active⟩ (.inl all) who hu wr hw hit overlap).symm⟩

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.Active.unique
#print axioms Lachesis.Backward.Pre.Saved.store
#print axioms Lachesis.Backward.Pre.produced_words
