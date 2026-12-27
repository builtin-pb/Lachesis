import Kernels.AllReduce.Norm.EndGrid
import Kernels.AllReduce.Norm.CountSpin
import Kernels.AllReduce.CountUpdate
import Kernels.AllReduce.Address

/-! # The acquire following the block count

Use the launch size for the blocking comparison. The parameter that supplies the new lengths is read independently, as an eight-byte word. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def beforeRem (n : Nat) : Nat :=
  AluOp.apply (.add 32) [AluOp.apply (.add 32) [n,8],4294967295]

def atRewrite (n a d s q z : Nat) : Regs :=
  [(29,a),(31,d),(35,AluOp.apply (.pack 32) [q,z]),(36,AluOp.apply (.pack 32) [d,s]),
   (413,8),(418,n),(421,beforeRem n),(422,14336)]

variable {S : Launches} {C : Calls} {t : S.Thread} {c r n d s q z i j m : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {rs : Actions}

def collect (κ : Fin S.launches.length) (j n : Nat) (u : Told) : Actions :=
  [(j,argumentRead (S := S) κ 584 8 (.num ((S.launches[κ].ℓ.arg 0).field 584 8))),
   (j+1,argumentRead (S := S) κ 576 4 (.num 8)),
   (j+4,countRead κ.val n u),(j+9,⟨[[.fence (.thread .acquire .gpu)]],[]⟩)]

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem acquire (H : History S C) (hl : Launch C t.1.val c r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (lo : 75 ≤ n) (hi : n ≤ 2048)
    (p : T.Walk i j 397 m (atCount n (C.place (8+r)) d s q z) rs) :
    ∃ u, T.Walk i (j+10) 407 m (atRewrite n (C.place (8+r)) d s q z)
      (rs ++ collect (S := S) t.1 j n u) := by
  have g := hl.words_at (H.admits t.1)
  have hb := g.bound
  have al := (H.contract.aligned.2.2 (8+r)).1
  let v := (S.launches[t.1].ℓ.arg 0).field 584 8
  have p := p.field (x := 412) (v := v) (o := 584) (n := 8)
    H h rfl rfl rfl (.inr rfl) rfl (by decide) rfl
  have p := p.field (x := 413) (o := 576) (n := 4)
    H h rfl rfl rfl (.inl rfl) rfl (by decide) hl.ranks.1
  have p := p.alu (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [n,1]) (w := n) h rfl rfl rfl rfl rfl (by rw [a_mul]; omega)
  obtain ⟨u,_,_,p⟩ := read_count p h
    (show some (ofInt 64 (↑(C.place (8+r)) + 32)) = some (C.place (8+r)+32) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.bytes_heap t (.inl rfl) g (by decide) (by omega) (by decide))
    (n := n) rfl (by omega) (by omega)
  have p := p.unpack (v := v) h rfl rfl rfl
  rw [show bits v (0*32) 32 = n from hl.unpack_shape.1,
      show bits v (1*32) 32 = 7168 from hl.unpack_shape.2] at p
  have p := p.alu (ns := [n,8]) (w := AluOp.apply (.add 32) [n,8]) h rfl rfl
    rfl rfl rfl rfl
  have p := p.alu (ns := [AluOp.apply (.add 32) [n,8],4294967295]) (w := beforeRem n)
    h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [7168,1]) (w := 14336) h rfl rfl
    rfl rfl rfl rfl
  have p := p.one (pc := Site.acquire) (out := ⟨[[.fence (.thread .acquire .gpu)]],[]⟩)
    h rfl rfl (fun _ _ => rfl)
  simp only [List.append_assoc] at p
  refine ⟨u,p.keep _ ?_⟩
  repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.AllReduce.Norm
