import Kernels.DeepSeekRouter.Producer.Data

/-! # Registers live across cuts in the instruction walks -/

namespace Lachesis.Router.Producer
open Front Flow

variable {S : Launches} {t : S.Thread}

def routeRegs (t : S.Thread) : Regs :=
  [(6,262144),(7,524288),(9,lane t),(11,group t),(16,tid t),(20,1),(21,0),(22,row t)]

def inputs (t : S.Thread) (n correction : Nat) : Regs :=
  (2,256)::(3,n)::(8,tid t)::(14,correction)::(25,256*row t)::routeRegs t

def selectedRegs (t : S.Thread) (a b c d : Pair) : Regs :=
  (171,a.value)::(185,AluOp.apply (.and 32) [b.lower,65535])::
    (199,AluOp.apply (.and 32) [c.lower,65535])::
    (209,AluOp.apply (.and 32) [d.lower,65535])::(147,8)::routeRegs t

def memberBase (t : S.Thread) (d : Groups t) : Regs :=
  (211,4)::(210,32)::selectedRegs t d.a d.b d.c d.d

def memberA (t : S.Thread) (d : Groups t)  (u : Member d.a) : Regs :=
  (217,u.score)::(212,memberId t d.a)::memberBase t d

def memberB (t : S.Thread) (d : Groups t) (u : Member d.a) (v : Member d.b) : Regs :=
  (228,v.score)::(223,memberId t d.b)::memberA t d u

def memberC (t : S.Thread) (d : Groups t) (u : Member d.a) (v : Member d.b) (w : Member d.c) : Regs :=
  (239,w.score)::(234,memberId t d.c)::memberB t d u v

def memberD (t : S.Thread) (d : Groups t) (u : Member d.a) (v : Member d.b) (w : Member d.c) (x : Member d.d) : Regs :=
  (250,x.score)::(245,memberId t d.d)::memberC t d u v w

def loopRegs (t : S.Thread) (n last pad : Nat) (q : Quad) : Regs :=
  (297,q.a)::(301,q.b)::(300,q.c)::(298,q.d)::
    (303,pad)::(304,0)::(306,last)::(307,8)::(308,2^32-8+n)::
    (309,524296+4*n)::(310,n)::(255,8)::routeRegs t

private def savedRegs (t : S.Thread) (n pad : Nat) : Regs :=
  (303,pad)::(304,0)::(307,8)::(308,2^32-8+n)::
    (309,524296+4*n)::(310,n)::(255,8)::routeRegs t

def passRegs (t : S.Thread) (n pad : Nat) (q : Quad) : Regs :=
  (314,q.a)::(315,q.b)::(316,q.c)::(317,q.d)::savedRegs t n pad

def endRegs (t : S.Thread) (n pad last : Nat) (q : Quad) : Regs :=
  (306,last)::(297,q.a)::(301,q.b)::(300,q.c)::(298,q.d)::savedRegs t n pad

def scaleRegs (t : S.Thread) (x w : Nat) : Regs :=
  (510,w)::(402,x)::routeRegs t

end Lachesis.Router.Producer
