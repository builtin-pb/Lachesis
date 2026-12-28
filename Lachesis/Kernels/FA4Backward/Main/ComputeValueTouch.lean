import Kernels.FA4Backward.Main.ComputeValueClean
import Proofs.Kit.Commit
import Proofs.Kit.LemLast

/-! # Causality on one tensor cell

All tensor accesses use the generic proxy even when issued into the
other CTA. A read cannot see the eventual output of its own unit.
That case uses execution precedence, since pipelining applies only
between distinct instructions. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {o w e f : H.E} {l : Place} {x : Mma}
  {c r d j : Nat} {op : Op H.E .unit} {fs : List Place}

structure Touch (H : History S) (e : H.E) (l : Place) : Prop where
  hit : H.X.In e l
  ordinary : ¬H.X.IsInit e
  generic : H.X.proxy e = .generic
  address : H.X.address e = some 0

theorem Touch.cause (a : Touch H w l) (b : Touch H e l)
    (ne : w ≠ e) (order : H.X.BaseCause w e) : H.X.Cause w e :=
  order.cause ne a.generic b.generic (a.address.trans b.address.symm)

theorem Touch.of_unit (D : Setup S) (ev : H.X.ev e = .unit o ⟨fs,op⟩)
    (cells : ∀ b ∈ fs, ∃ c r d, b = (some 1,.cell c r d))
    (nm : ∀ a, op.operand? ≠ some (.map a))
    (hit : l ∈ fs) : Touch H e l := by
  obtain ⟨c,r,d,rfl⟩ := cells l hit
  have mem : H.X.In e (some 1,.cell c r d) := by
    rw [In,fp_unit ev]
    have sep : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,.cell c r d) := inferInstance
    exact sep.mem.mpr hit
  refine ⟨mem,by simp [IsInit,ev],?_,?_⟩
  · apply proxy_tmem mem _ _ (unit_ne_texture (i:=o) (by rw [issueOf,ev]))
    · rw [H.graph.space]
      simp [Launches.prog,D.ls,Vars.spaceOf]
    exact fun a => by simpa only [Exec.operand?,acc?,ev,Option.bind_some] using nm a
  cases fs with
  | nil => simp at hit
  | cons b bs =>
    obtain ⟨a,j,k,rfl⟩ := cells b (by simp)
    rw [Exec.address,ev]
    exact Launches.address_own (S:=S) (o:=some 1) (l:=.cell a j k) nofun bs

theorem Touch.output (h : Active D t) (ev : H.X.ev e = .unit o ⟨outFp t j x,op⟩)
    (nm : ∀ a, op.operand? ≠ some (.map a))
    (hit : l ∈ outFp t j x) : Touch H e l := by
  refine Touch.of_unit D ev ?_ nm hit
  intro b hb
  obtain ⟨r,d,_,rfl⟩ := Product.out_cell hb
  exact ⟨block t+j,r,d,by rw [h.launch]⟩

theorem Touch.source (prev : Touch H w l) (next : Touch H e l)
    (wr : H.X.Writes w) (rd : H.X.Reads e) (plain : ¬H.X.Writes e)
    (early : H.X.BaseCause w e)
    (others : ∀ f, H.X.Writes f → H.X.In f l → ¬H.X.IsInit f → f ≠ w →
      H.X.Cause f w ∨ H.X.Cause e f ∨ H.X.SameUnit e f) : H.X.rf w l e := by
  have ne : w ≠ e := by rintro rfl; exact plain wr
  have cause := prev.cause next ne early
  obtain ⟨a,rf⟩ := H.ok.wf.rf_total _ _ rd next.hit
  by_cases eq : a = w
  · exact eq ▸ rf
  have facts := H.ok.wf.rf_wf _ _ _ rf
  have ni : ¬H.X.IsInit a := fun hi =>
    H.ok.no_read_init rf hi wr prev.hit prev.ordinary ne cause
  rcases others a facts.1 facts.2.2.1 ni eq with bef|aft|self
  · exact (H.ok.co_cycle (H.ok.co_of_cause_rf rf wr prev.hit (Ne.symm eq) ne cause)
      (H.ok.co_of_cause facts.1 wr ⟨l,facts.2.2.1,prev.hit⟩ eq bef)).elim
  · exact (H.ok.not_cause_rf rf aft).elim
  exact (H.ok.noThinAir a (.tail (.single (.inr (.inr ⟨l,rf⟩)))
    (.inr (.inl ⟨self,plain,facts.1⟩)))).elim

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Touch.source
