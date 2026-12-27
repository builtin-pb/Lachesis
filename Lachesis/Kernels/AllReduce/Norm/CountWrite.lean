import Kernels.AllReduce.Norm.CountAcquire

/-! # The two vectors and scalar reset

These lists are for arbitrary entering values. Only the turn and buffer size are used from the two packed pairs. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def low (d s q z : Nat) : List Nat :=
  let a := AluOp.apply (.add 32) [d,1]
  let b := AluOp.apply (.mulHi 32 false) [a,2863311531]
  let c := AluOp.apply (.shr 32 false) [b,1]
  let l := AluOp.apply (.mulLo 32) [c,3]
  [AluOp.apply (.sub 32) [a,l], bits (AluOp.apply (.pack 32) [d,s]) 0 32,
    bits (AluOp.apply (.pack 32) [q,z]) 0 32,2]

def high (n : Nat) : List Nat :=
  let rem := AluOp.apply (.rem 32 true) [beforeRem n,8]
  let total := AluOp.apply (.sub 32) [beforeRem n,rem]
  [AluOp.apply (.mulLo 32) [14336,total],AluOp.apply (.mulLo 32) [14336,n],0,0]

def write (κ j n d s q z : Nat) : Actions :=
  [(j+7,writeVec (heapVec κ 8 0 4 4) .weak 4 (low d s q z)),
   (j+12,writeVec (heapVec κ 8 16 4 4) .weak 4 (high n)),
   (j+13,writeVec (heapVec κ 8 32 4 1) .weak 4 [0])]

variable {S : Launches} {C : Calls} {t : S.Thread} {c r n d s q z i j m : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {rs : Actions}

theorem written (H : History S C) (row : C.rows[c]? = some n) (s z : Nat) :
    low (C.prior c).turn s C.size z ++ high n ++ [0] = words (C.prior (c+1)) :=
  H.update row s z

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem rewrite (H : History S C) (hl : Launch C t.1.val c r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (p : T.Walk i j 407 m (atRewrite n (C.place (8+r)) d s q z) rs) :
    T.Walk i (j+14) 421 m [] (rs ++ write t.1.val j n d s q z) := by
  have g := hl.words_at (H.admits t.1)
  have hb := g.bound
  have al := (H.contract.aligned.2.2 (8+r)).1
  let a := AluOp.apply (.add 32) [d,1]
  let b := AluOp.apply (.mulHi 32 false) [a,2863311531]
  let e := AluOp.apply (.shr 32 false) [b,1]
  let l := AluOp.apply (.mulLo 32) [e,3]
  have p := p.alu (ns := [d,1]) (w := a) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [a,2863311531]) (w := b) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b,1]) (w := e) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [e,3]) (w := l) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [a,l]) (w := AluOp.apply (.sub 32) [a,l]) h rfl rfl rfl rfl rfl rfl
  have p := p.unpack (v := AluOp.apply (.pack 32) [d,s]) h rfl rfl rfl
  have p := p.unpack (v := AluOp.apply (.pack 32) [q,z]) h rfl rfl rfl
  have p := p.put (xs := low d s q z) h rfl rfl
    (show some (ofInt 64 (↑(C.place (8+r)) + 0)) = some (C.place (8+r)+0) from
      congrArg some (ofInt_add (by omega) (by omega))) rfl
    (H.elems_heap t (u := 4) (.inl rfl) g (by decide) (by omega) (by decide))
  let rem := AluOp.apply (.rem 32 true) [beforeRem n,8]
  let total := AluOp.apply (.sub 32) [beforeRem n,rem]
  have p := p.alu (ns := [beforeRem n,8]) (w := rem) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [beforeRem n,rem]) (w := total) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [14336,total]) (w := AluOp.apply (.mulLo 32) [14336,total])
    h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [14336,n]) (w := AluOp.apply (.mulLo 32) [14336,n])
    h rfl rfl rfl rfl rfl rfl
  have p := p.put (xs := high n) h rfl rfl
    (show some (ofInt 64 (↑(C.place (8+r)) + 16)) = some (C.place (8+r)+16) from
      congrArg some (ofInt_add (by omega) (by omega))) rfl
    (H.elems_heap t (u := 4) (.inl rfl) g (by decide) (by omega) (by decide))
  have p := p.put (xs := [0]) h rfl rfl
    (show some (ofInt 64 (↑(C.place (8+r)) + 32)) = some (C.place (8+r)+32) from
      congrArg some (ofInt_add (by omega) (by omega))) rfl
    (H.elems_heap t (u := 1) (.inl rfl) g (by decide) (by omega) (by decide))
  simp only [List.append_assoc] at p
  exact p.keep _ trivial

end Lachesis.AllReduce.Norm
