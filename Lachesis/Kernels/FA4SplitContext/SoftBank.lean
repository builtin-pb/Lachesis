import Kernels.FA4SplitContext.SoftRow
import Kernels.FA4SplitContext.CorrActual
import Kernels.FA4SplitContext.CorrReady
import Kernels.FA4SplitContext.CorrTensorLane
import Kernels.FA4SplitContext.TileMeet

/-! # Registers kept by a softmax warp from ticket to ticket

There are i earlier tickets and k earlier key blocks. Register 1856
toggles once per key block. Register 1832 toggles on a block only
when it is not the first of a ticket, hence the extra ticket parity.
-/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Partial Tile
open Corr.Fix (Block slot)

def stage (tid : Nat) := tid/128
def flag (tid off : Nat) := off+8*stage tid
def loc (tid off : Nat) := 1024+flag tid off
def stripe (tid off : Nat) := 64*stage tid+off
def addr (tid off : Nat) := tensorAddr tid (stripe tid off)
def syncId (tid : Nat) := slot tid (stage tid)
def number (tid off : Nat) := 4*tid+off

def keep (c : FA4SplitContext.Call) (tid i : Nat) : Regs :=
  [(29,c.base .cuK),(37,1024),(43,tid/32),(130,3392),(137,3400),(1664,c.batch),
   (1670,addr tid 0),(1671,addr tid 32),(1831,1024+8*stage tid),(1834,0x3e47c895),
   (1836,loc tid 208),(1837,loc tid 96),(1845,(syncId tid).val),
   (1846,Corr.Fix.pair 0x3e47c895 0x3e47c895),(1847,loc tid 112),
   (1848,addr tid 48),(1849,loc tid 128),(1854,1024+4*tid),(1855,i%2)]

def keepKeys : List Nat :=
  [29,37,43,130,137,1664,1670,1671,1831,1834,1836,1837,1845,1846,1847,1848,1849,1854,1855]

def bank (c : FA4SplitContext.Call) (tid i k u : Nat) : Regs :=
  (1832,u%2)::(1856,k%2)::keep c tid i

def bankKeys : List Nat := 1832::1856::keepKeys
def enter (c : FA4SplitContext.Call) (tid i k : Nat) := bank c tid i k (i+k+1)
def leave (c : FA4SplitContext.Call) (tid i k : Nat) := bank c tid i k (i+k)

variable {c : FA4SplitContext.Call}

def ticket (B : Block c) := 65536*c.count B.b+B.s
def size (B : Block c) := high c B.b B.s-low c B.b B.s
def first (B : Block c) (tid i k : Nat) : Regs :=
  (1861,c.nk B.b)::(1879,low c B.b B.s)::(1884,high c B.b B.s-1)::enter c tid i k
def firstKeys : List Nat := 1861::1879::1884::bankKeys

def rest (B : Block c) (tid i k j : Nat) : Regs :=
  (2539,size B-1)::(2541,j)::leave c tid i (k+j+1)
def restKeys : List Nat := 2539::2541::bankKeys

def advance (B : Block c) (tid i k j top sum : Nat) : Regs :=
  (2542,top)::(2538,sum)::rest B tid i k j
def advanceKeys : List Nat := 2542::2538::restKeys

def exit (c : FA4SplitContext.Call) (tid i k top sum : Nat) : Regs :=
  (2185,top)::(2538,sum)::leave c tid i k

theorem inside {tid : Nat} (ht : tid < 256) : stage tid < 2 := by unfold stage; omega

theorem room {tid a n : Nat} (ht : tid < 256) (lo : a+n ≤ 64) :
    stripe tid a+n ≤ 512 := by
  unfold stripe
  have := inside ht
  omega

theorem extent {p f a : Launched} (B : Block c) (H : Host c p f a) :
    0 < size B ∧ size B ≤ 1024 := by
  obtain ⟨run,len,_⟩ := limits H B.hb B.hs
  have max := (H.block_bounds B.hb B.hs).2.2.2.2.1
  unfold size
  omega

end Lachesis.FA4SplitContext.Soft
