import Kernels.FA4Backward.Covers
import Kernels.FA4Backward.Post.Complete
import Kernels.FA4Backward.Main.ReductionSource

/-! # From the shared spill to a summand in the caller's result

The observation needed of a strip is local. The shared read takes
each word from a numeric store, the value of the designated product
where the caller will use it. Neither neighboring CTAs nor the order
of global updates enter that observation. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Exec Script

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {y : Cell}
  {T : Table} {ls : List Loc} {q : Nat}

def Delivered (D : Setup S) (H : History S) (T : Table) : Prop :=
  ∀ (t : S.Thread) x q p a k (n : Nat) (u : Told) o r, Strip D t x q p a k →
    (H.runs t)[n]? = some (Reduce.bulk D t p a k u) →
    H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup) →
    H.X.ev r = .unit o ⟨sharedBytes (block t) p (4*k),.read .weak (.feed .src) (u.unit 0 0)⟩ →
    ∀ j < k, ∃ s i g z, H.X.ev g = .own s (s,i) 0 (.acc
      ⟨sharedBytes (block t) (p+4*j) 4,.write .weak z⟩) ∧ z < 2^32 ∧
      (∀ l ∈ sharedBytes (block t) (p+4*j) 4, H.X.rf g l r) ∧
      ∀ y : Cell, y.Valid D.c → y.x = x → q ∈ labels D.c y →
        accumulator D.c y = a+4*j → Partial D.c D.A.ℓ T y q z

theorem Delivered.part (data : Delivered D H T)
    (ex : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (hy : y.Valid D.c) (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hq : q ∈ labels D.c y) :
    ∃ e z, Issued D H e ∧ H.Contribution ls (Backward.writer D.c y q) z e ∧
      Partial D.c D.A.ℓ T y q z := by
  obtain ⟨t,p,a,k,j,n,u,o,r,e,b,hj,addr,_,hr,own,read,upd,_,give,_⟩ :=
    produced D (fun _ => Main.complete ex hc) ex hy hq bytes
  have feeds := data t y.x q p a k n u o r b hr own read
  have ordinary : (u.unit 0 0).obj = false := by
    apply numeric read
    intro i hi
    obtain ⟨_,_,g,z,store,_,rf,_⟩ := feeds i hi
    exact ⟨g,z,by rw [wv,acc?,store]; rfl,rf⟩
  obtain ⟨_,_,_,z,store,fit,rf,part⟩ := feeds j hj
  exact ⟨e,z,⟨t,n,y.x,q,p,a,k,u,o,b,hr,own,by rw [Exec.issueOf,upd]⟩,
    give z (source D read ordinary hj store fit rf),part y hy rfl hq addr⟩

theorem Delivered.partials (data : Delivered D H T)
    (ex : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs) :
    Partials D H T := by
  classical
  intro y hy
  obtain ⟨lo,hi⟩ := Layout.accumulator_range D.inv.sizes (Layout.stored hy)
  obtain ⟨_,ls,bytes,_⟩ := D.inv.buffer_bytes D.ls D.adm (x:=.accum y.x)
    (o:=accumulator D.c y-D.c.base (.accum y.x)) (by decide : 0 < 4) (by omega)
  rw [Nat.add_sub_of_le lo] at bytes
  have each (q : Nat) : ∃ e z, q ∈ labels D.c y →
      Issued D H e ∧ H.Contribution ls (Backward.writer D.c y q) z e ∧
        Partial D.c D.A.ℓ T y q z := by
    by_cases hq : q ∈ labels D.c y
    · obtain ⟨e,z,h⟩ := data.part ex hc hy bytes hq
      exact ⟨e,z,fun _ => h⟩
    obtain ⟨_,_,cover,_⟩ := ex
    obtain ⟨e,_⟩ := cover (.init (none,.heap 0 0)) (by simp [Prog.evAt])
    exact ⟨e,0,fun h => (hq h).elim⟩
  choose ev w use using each
  refine ⟨ls,ev,w,bytes,fun q hq => (use q hq).2,History.covers D ex hc hy bytes ?_⟩
  intro l hl e b wr hit
  exact b.covered (w:=w) (unique D (.inl ex)) hy bytes
    (fun q hq => ⟨(use q hq).1,(use q hq).2.1⟩) hl hit wr

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Delivered.partials
