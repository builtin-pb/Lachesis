import Kernels.SparseAttention.GatherAddress
import Kernels.SparseAttention.PrologueDefs

/-! # Live registers at the gather loop heads

PC 2165 applies to all lanes. The election always picks the same lane.
Only that issuer enters 2189. Its register 2507 counts tiles across rows,
2527 within the row. Each step consumes four vectors of four slot numbers.
-/

namespace Lachesis.SparseAttention
open Front Flow

namespace Gather

def base (k : KLaunch) (u : Nat) : Regs :=
  [(2,0),(4,524288),(2498,Arr.len.addr k),(2499,2048),(2500,Arr.ids.addr k),
   (2501,2048),(2502,pool k),(2505,16*(4+u)),(2506,512*u)]

def row (k : KLaunch) (u r p I : Nat) : Regs :=
  (2504,p%2)::(2497,r)::(2507,I)::base k u

def loop (k : KLaunch) (u r p I j : Nat) : Regs :=
  (2527,j)::(2526,tiles k r)::(2509,count k r)::(2520,p%2)::
  (2519,2048*r)::row k u r p (I+j)

def slots (k : KLaunch) (u r j : Nat) : Regs :=
  let a := Box.source k r j u
  [(2535,a 0 0),(2536,a 0 1),(2537,a 0 2),(2538,a 0 3),
   (2540,a 1 0),(2541,a 1 1),(2542,a 1 2),(2543,a 1 3),
   (2545,a 2 0),(2546,a 2 1),(2547,a 2 2),(2548,a 2 3),
   (2549,a 3 0),(2550,a 3 1),(2551,a 3 2),(2552,a 3 3)]

def loaded (k : KLaunch) (u r p I j : Nat) : Regs :=
  slots k u r j ++ loop k u r p I j

def ready (k : KLaunch) (u r p I j : Nat) : Regs :=
  let s := (I+j)%3
  (2566,s)::(2569,8*s)::(2571,adr (8*s))::loaded k u r p I j

def second (k : KLaunch) (u r p I j : Nat) : Regs :=
  let s := (I+j)%3
  (2612,adr (16*s))::(2614,adr (Box.start s u 0 0))::(2619,place 1152)::
    (2621,1508705875169116160)::loaded k u r p I j

theorem disp {b : Regs} {r x w : Nat} (h : b.lookup r = some x) (hx : x < 2^w) :
    opd 0 b (.disp r w 0) = some x := by
  rw [opd,h]
  change some (ofInt w ((x : Int)+0)) = _
  rw [Int.add_zero,ofInt_nat hx]

end Gather

namespace Tree

/-- A complete warp's contributions to one transaction, in issue order. -/
def gHalf (k : KLaunch) (c r j s u i phase : Nat) (q : Tree) : Tree :=
  (List.range 4).foldr (fun g q =>
    (List.range 4).foldr (fun x q => gather k c r j s u g (i+x) phase q) q) q

def gPay (k : KLaunch) (c r j s u phase : Nat) (q : Tree) : Tree :=
  if skipped k r j u then
    complete c (Box.target s 0) phase (1+16*u)
      (complete c (Box.target s 4) phase (1+16*u) q)
  else gHalf k c r j s u 0 phase (gHalf k c r j s u 4 phase q)

end Tree
end Lachesis.SparseAttention
