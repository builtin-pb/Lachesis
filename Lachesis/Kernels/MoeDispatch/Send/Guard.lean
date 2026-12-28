import Kernels.MoeDispatch.Send.Arguments
import Kernels.DeepSeekRouter.Cluster.Load

/-! # The four widths select the specialized copy

Two aligned parameter loads give the widths, in pairs. Both words
of each instruction have their values from the host. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
open Router (pairRead PairSupplied)
noncomputable section

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 (PairSupplied (S:=S) t.1))}
    {i j pc m x y v w o : Nat} {b : Regs} {rs : Actions} {a : Src Reg}

theorem open_pairs (κ : Fin S.launches.length) : Open (S:=S) κ (PairSupplied (S:=S) κ) := by
  constructor
  · intro p o k v _ _ _ _ _ _ _ _ eq
    simp [argumentRead,pairRead] at eq
  intro l x a b c d _ _ _ _ _ _ _ _ eq
  simp [pairRead] at eq

private theorem strides (H : History S C) (hk : t.1.val/8%6 = 1)
    (p : T.Walk i j pc m b rs) (hp : Nat.blt pc Site.kernelEnd = true)
    (hc : kernelText.line pc = (none,.ld .weak (.sp .param) 4 [x,y] a))
    (ha : opd 0 b a = some (524288+o)) (ho : o%8 = 0) (he : o+8 ≤ 17608)
    (hv : (S.launches[t.1].ℓ.arg 1).field o 4 = v)
    (hw : (S.launches[t.1].ℓ.arg 1).field (o+4) 4 = w) :
    T.Walk i (j+1) (pc+1) m ((y,w)::(x,v)::b)
      (rs ++ [(j,pairRead (S:=S) t.1 pointers o 4 (.num v) (.num w))]) := by
  have arg : S.launches[t.1].d.params[1]? = some pointers := by rw [H.contract.call,hk]; rfl
  have bytes := H.param_bytes t (List.mem_of_getElem? arg) (n:=4*2) (o:=o)
    (by decide) rfl ho he
  have mem : (S.prog.env t).elems (.sp .param) 4 2 (524288+o) =
      some [paramBytes (S:=S) t.1 pointers o 4,paramBytes (S:=S) t.1 pointers (o+4) 4] := by
    change (S.prog.env t).elems _ _ _ (pointers.base+o) = _
    rw [Router.elems_of_bytes bytes]
    simp only [paramBytes, show List.range 2 = [0,1] from rfl, List.map_cons, List.map_nil,
      Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_assoc]
  let h := H.kernel_text t hk
  have line := p.here.fetch h hp hc
  let f := {Told.all with own := fun k => if k = 0 then Val.num v else Val.num w}
  let next := (((T.state j).set x (Val.loaded 4 (.num v) 0)).set y (Val.loaded 4 (.num w) 0)).adv
  have chosen : PairSupplied (S:=S) t.1 (T.recd j) := by
    refine (T.prefer j ⟨pairRead (S:=S) t.1 pointers o 4 (.num v) (.num w),next,?_,?_⟩).2.2
    · rw [Valid,line]
      refine ⟨f,.all,?_⟩
      simp only [step_unguarded,Instr.step,loadStep,p.here.kn.opd h ha,Option.bind_eq_bind,
        Option.bind_some,List.length_cons,List.length_nil,mem]
      rfl
    · refine ⟨?_,by simp [pairRead,refused],?_⟩
      · intro _ _ _ _ _ _ _ eq
        simp [pairRead,argumentRead] at eq
      rw [← hv,← hw]
      exact Router.pairSupplied arg (H.param_names t.1)
  obtain ⟨f,c,p'⟩ := p.read2 h hp hc ha mem
  have hr : T.recd j = pairRead (S:=S) t.1 pointers o 4 (f.own 0) (f.own 1) :=
    (p'.path.record (List.mem_append_right _ (.head _))).2.2
  obtain ⟨l,r⟩ := chosen 1 pointers o 4 _ _ arg (by decide) hr
  have fit (z : Nat) : (S.launches[t.1].ℓ.arg 1).field z 4 < 2^(8*4) := by
    rw [Nat.field,pow_mul]
    exact Nat.mod_lt _ (by positivity)
  change T.Walk _ _ _ _ ((y,reply f c 1)::(x,reply f c 0)::b)
    (rs ++ [(j,pairRead (S:=S) t.1 pointers o 4 (f.own 0) (f.own 1))]) at p'
  simp only [reply,l,r,Val.loaded,Nat.mod_eq_of_lt (fit _)] at p'
  rw [hv,hw] at p'
  exact p'

def widthReads (κ : Fin S.launches.length) (i : Nat) : Actions :=
  [(i+4,pairRead (S:=S) κ pointers 8224 4 (.num (width 0)) (.num (width 1))),
   (i+9,pairRead (S:=S) κ pointers 8232 4 (.num (width 2)) (.num (width 3)))]

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem guard_widths {z n u r : Nat} (H : History S C) (hk : t.1.val/8%6 = 1)
    (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (p : T.Walk i i 301 m (block n r u z) []) :
    T.Walk i (i+15) 316 m (block n r u z) (widthReads (S:=S) t.1 i) := by
  have h := H.kernel_text t hk
  have p := p.alu (ns := [256]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256,256]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [4,4]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := strides (o:=8224) (x:=203) (y:=204) H hk p rfl rfl rfl rfl (by decide)
    (arg.stride 0 (by decide)) (arg.stride 1 (by decide))
  have p := p.alu (ns := [7168,7168]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [224,224]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := strides (o:=8232) (x:=209) (y:=210) H hk p rfl rfl rfl rfl (by decide)
    (arg.stride 2 (by decide)) (arg.stride 3 (by decide))
  have p := p.alu (ns := [32,32]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [32,32]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end
end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.guard_widths
