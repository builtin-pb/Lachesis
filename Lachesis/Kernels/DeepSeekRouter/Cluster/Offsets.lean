import Kernels.DeepSeekRouter.Cluster.SurveyData

/-! # Tile loop entry and exit

The optional expert histogram pointer is null. The tile and padding
loop writes only global arrays and has its own walk. At the rejoin,
write this CTA's first place for expert `tid` into its shared array. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {d : Contribution} {h : Nat → Nat} {a n : Nat}

theorem smallNe {x y : Nat} (hx : x < 8) (hy : y < 8) :
    AluOp.apply (.setp .ne 32 true) [x,y] = ind (x ≠ y) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt_small (x := x) (by omega),
    toInt_small (x := y) (by omega),ind]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem skipOptional (H : History g S A B) (ht : t.1.val = 1)
    (p : Segment T i i 1075 11 3 (tileRegs t A.ℓ d h a n) []) :
    Segment T i (i+7) 1086 11 3 ((851,rank t)::tileRegs t A.ℓ d h a n) [] := by
  have hw := text H ht
  have hr := (limits H ht).1
  have p := p.next hw rfl rfl rfl
  have p := p.alu (ns := [rank t]) (w := rank t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,0]) (w := ind (rank t ≠ 0))
    hw rfl rfl rfl rfl rfl (smallNe hr (by decide))
  have p := p.alu (ns := [0,0]) (w := 1) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [ind (rank t ≠ 0),1]) (w := 1)
    hw rfl rfl rfl rfl rfl (by unfold ind; split <;> rfl)
  have p := p.branch hw rfl rfl rfl
  have p := p.alu (ns := [rank t]) (w := rank t) hw rfl rfl rfl rfl rfl rfl
  refine p.keep _ ?_
  simp only [tileRegs,scanIn,totals,Contribution.retained]
  split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem save (H : History g S A B) (ht : t.1.val = 1)
    (p : Segment T i i 1554 11 3 (tileRegs t A.ℓ d h a n) []) :
    Segment T i (i+9) 1563 11 3 (tileRegs t A.ℓ d h a n)
      [(i+8,saveOffset t (startOf t A.ℓ h a))] := by
  have hw := text H ht
  obtain ⟨hr,hu⟩ := limits H ht
  let b := a * tile A.ℓ % 2^32
  have p := p.alu (ns := [a,field A.ℓ 104 4]) (w := b)
    hw rfl rfl rfl rfl rfl (shift H.contract)
  have p := p.alu (ns := [a,tile A.ℓ]) (w := b) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b,b,0]) (w := b) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b,partialSum h (rank t)]) (w := startOf t A.ℓ h a)
    hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tid t]) (w := tid t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tid t,2]) (w := 4*tid t) hw rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl]; omega)
  have p := p.alu (ns := [window t+2176]) (w := window t+2176) hw rfl rfl rfl rfl rfl rfl
  let addr := window t+2176+4*tid t
  have lt : addr < 2^32 := by unfold addr window; omega
  have p := p.alu (ns := [window t+2176,4*tid t]) (w := addr) hw rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt lt)
  have mem := own_word H ht .offsets (i := tid t) (by change 4*tid t+4 ≤ 1024; omega)
  have p := p.put (ns := [startOf t A.ℓ h a]) (ls := [Region.offsets.word (rank t) (tid t)]) hw rfl rfl
    (show some (ofInt 32 (↑addr + 0)) = some addr from congrArg some (ofInt_add (by omega) lt))
    rfl (by rw [List.length_singleton,Env.elems_one]; exact congrArg (Option.map (fun l => [l])) mem)
  refine p.keep _ ?_
  simp only [tileRegs,scanIn,totals,Contribution.retained]
  split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster
