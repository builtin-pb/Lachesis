import Kernels.DeepSeekRouter.Cluster.Upsweep

/-! # Publication of a warp total, then the two vector reads -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow
open AllReduce (VectorRead)

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

theorem test31 (x : Nat) :
    AluOp.apply (.setp .ne 32 true) [x%32,31] = ind (x%32 ≠ 31) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt_small (x := x%32) (by omega),
    toInt_small (x := 31) (by decide),ind]
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
private theorem scanOffset : ∀ i : Fin 256,
    AluOp.apply (.and 32) [i.val/8,124] = 4*(i.val/32) := by decide +kernel

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem publishWarp (H : History g S A B) (ht : t.1.val = 1) (d : Contribution)
    (h : Nat → Nat) (z : Nat) (p : Segment T i i 1036 10 3 (sweepRegs t A.ℓ d h z) []) :
    Segment T i (warpGate t i) 1044 10 3 (sweepRegs t A.ℓ d h z) (publishedTotal t i z) := by
  have hw := text H ht
  obtain ⟨hr,hu⟩ := limits H ht
  have p := p.alu (ns := [tid t%32,31]) (w := ind (tid t%32 ≠ 31)) hw rfl rfl rfl rfl rfl
    (test31 _)
  by_cases last : lastLane t
  · have p := p.next hw rfl rfl (congrArg some (ind_zero (not_not.mpr last)))
    have p := p.alu (ns := [tid t]) (w := tid t) hw rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [tid t,3]) (w := tid t/8) hw rfl rfl rfl rfl rfl
      (by rw [a_shr_div (P := 8) rfl,Nat.mod_eq_of_lt (by omega)])
    have p := p.alu (ns := [tid t/8,124]) (w := 4*warp t) hw rfl rfl rfl rfl rfl
      (scanOffset ⟨tid t,hu⟩)
    have p := p.alu (ns := [window t+1024]) (w := window t+1024) hw rfl rfl rfl rfl rfl rfl
    let a := window t + 1024 + 4*warp t
    have lt : a < 2^32 := by unfold a window warp; omega
    have p := p.alu (ns := [window t+1024,4*warp t]) (w := a)
      hw rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt lt)
    have mem := own_word H ht .scan (i := warp t)
      (by change 4*(tid t/32)+4 ≤ 64; omega)
    have p := p.put (ns := [z]) (ls := [Region.scan.word (rank t) (warp t)]) hw rfl rfl
      (show some (ofInt 32 (↑a + 0)) = some a from congrArg some (ofInt_add (by omega) lt))
      rfl (by rw [List.length_singleton,Env.elems_one]; exact congrArg (Option.map (fun l => [l])) mem)
    rw [warpGate,publishedTotal,ite_eq_left last,ite_eq_left last]
    refine p.keep _ ?_
    by_cases act : slot t < 8*rows A.ℓ <;>
      simp only [sweepRegs,scanIn,totals,Contribution.retained,act,↓reduceIte] <;>
      repeat' first | refine ⟨rfl,?_⟩ | trivial
  · have p := p.branch hw rfl rfl (congrArg some (ind_one last))
    rw [warpGate,publishedTotal,ite_eq_right last,ite_eq_right last]
    refine p.keep _ ?_
    by_cases act : slot t < 8*rows A.ℓ <;>
      simp only [sweepRegs,scanIn,totals,Contribution.retained,act,↓reduceIte] <;>
      repeat' first | refine ⟨rfl,?_⟩ | trivial

theorem scan_vec (H : History g S A B) (ht : t.1.val = 1) {o : Nat} (ho : o = 0 ∨ o = 4) :
    (S.prog.env t).elems (.sp .shared) 4 4 (window t + (1024 + 4*o)) =
      some (scanVec t o) := by
  have mem := own_bytes H ht .scan (o := 4*o) (n := 4*4) (by decide)
    (by change 4*o+4*4 ≤ 64; omega) (by omega) (by decide)
  rw [← Nat.add_assoc,show 1024 = Region.scan.start from rfl,elems_of_bytes mem]
  unfold scanVec
  apply congrArg some
  apply List.map_congr_left
  intro i _
  unfold Region.word Region.bytes
  apply List.map_congr_left
  intro j _
  congr 1
  omega

theorem Segment.readWarp {j pc m c x y z w o : Nat} {b : Regs} {rs : Events}
    (p : Segment T i j pc m c b rs) (H : History g S A B) (ht : t.1.val = 1)
    (hp : Nat.blt pc 2254 = true)
    (hc : cluster.line pc = (none,.ld .weak (.sp .shared) 4 [x,y,z,w] (.shared (1024+4*o))))
    (ho : o = 0 ∨ o = 4) :
    ∃ v : VectorRead, PreferredVec t (Follows (S := S) t.1 allow) o v ∧
      Segment T i (j+1) (pc+1) m c ((w,v.get 3)::(z,v.get 2)::(y,v.get 1)::(x,v.get 0)::b)
        (rs ++ [(j,readVec (scanVec t o) .weak v.told)]) := by
  have h := text H ht
  have mem := scan_vec H ht ho
  let op : Instr Reg := .ld .weak (.sp .shared) 4 [x,y,z,w] (.shared (1024+4*o))
  let s := T.state j
  have step (u : Told) (f : Pick) :
      Instr.step (S.prog.env t) s u f op =
        some (readVec (scanVec t o) .weak u,((((s.set x (reply u f 0)).set y (reply u f 1)).set z
          (reply u f 2)).set w (reply u f 3)).adv) := by
    simp only [op,Instr.step,loadStep,TState.val,h.window,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  have l := p.here.fetch h hp hc
  obtain ⟨u,f,hs⟩ := T.took l ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u f)))
  refine ⟨⟨u,f⟩,?_,⟨p.path.act (p.toWalk.active h hp) hr,?_⟩,?_⟩
  · rintro ⟨a,ha⟩
    have ok := T.prefer j ⟨_,_,valid_of l (step a .all),ha⟩
    rw [hr] at ok
    exact ok
  · rw [hz]
    exact ((((p.here.set _ _).set _ _).set _ _).set _ _).next
  · rw [hz]; exact p.phase

end Lachesis.Router.Cluster
