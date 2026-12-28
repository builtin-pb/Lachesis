import Kernels.FA4SplitContext.FSymbol
import Kernels.FA4SplitContext.FBarRegs
import Kernels.FA4SplitContext.CorrTensorLane
import Kernels.FA4SplitContext.MatrixOrigins

/-! # Tensor addresses carried across loops and conditional paths

The shift and mask depend on the thread number. After the mask the
entire address depends only on the warp number. The score loads use
two chunks of 32 columns. Scaling uses 16 columns per instruction,
and the two output passes use eight. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record}

namespace Address

def high (w : Nat) := 2^16 * (32 * (w%4))
def shifted (tid : Nat) := (AluOp.shl 32).apply [tid,16]
def half (w : Nat) := (AluOp.setp .gt 32 true).apply [w,3]
def offset (w : Nat) := AluOp.selp.apply [64,0,half w]

def inputs : List Live :=
  [⟨0,31,5309,id⟩,⟨39,31,5309,id⟩,⟨43,31,5309,fun tid => tid/32⟩,
   ⟨1665,2169,2171,fun tid => half (tid/32)⟩,
   ⟨1667,2171,2174,fun tid => offset (tid/32)⟩,
   ⟨1668,2172,2173,shifted⟩,⟨1669,2173,2174,fun tid => high (tid/32)⟩,
   ⟨3191,3550,4448,id⟩,
   ⟨3207,3571,3572,shifted⟩,⟨3208,3572,3580,fun tid => high (tid/32)⟩,
   ⟨3609,3803,3804,shifted⟩,⟨3610,3804,3812,fun tid => high (tid/32)⟩,
   ⟨4008,4032,4033,shifted⟩,⟨4009,4033,4034,fun tid => high (tid/32)⟩,
   ⟨4658,4636,5054,id⟩,
   ⟨4659,4637,4638,shifted⟩,⟨4660,4638,4639,fun tid => high (tid/32)⟩]

def score (w : Nat) := (AluOp.or 32).apply [offset w,high w]
def stripe (n w : Nat) := (AluOp.or 32).apply [high w,n]
def packet (n w : Nat) := (AluOp.add 32).apply [stripe 128 w,n]

def outputs : List Live :=
  [⟨1670,2174,3315,score⟩,
   ⟨1671,2175,3315,fun w => (AluOp.or 32).apply [score w,32]⟩,
   ⟨3209,3573,3790,stripe 240⟩,⟨3210,3574,3790,stripe 224⟩,
   ⟨3211,3575,3790,stripe 208⟩,⟨3212,3576,3790,stripe 192⟩,
   ⟨3213,3577,3790,stripe 176⟩,⟨3214,3578,3790,stripe 160⟩,
   ⟨3215,3579,3790,stripe 144⟩,⟨3216,3580,3790,stripe 128⟩,
   ⟨3611,3805,4022,stripe 368⟩,⟨3612,3806,4022,stripe 352⟩,
   ⟨3613,3807,4022,stripe 336⟩,⟨3614,3808,4022,stripe 320⟩,
   ⟨3615,3809,4022,stripe 304⟩,⟨3616,3810,4022,stripe 288⟩,
   ⟨3617,3811,4022,stripe 272⟩,⟨3618,3812,4022,stripe 256⟩,
   ⟨4010,4034,4441,stripe 128⟩,⟨4661,4639,5048,stripe 128⟩,
   ⟨4062,4089,4090,packet 8⟩,⟨4094,4117,4118,packet 16⟩,
   ⟨4126,4145,4146,packet 24⟩,⟨4155,4170,4171,packet 32⟩,
   ⟨4182,4193,4194,packet 40⟩,⟨4209,4216,4217,packet 48⟩,
   ⟨4236,4239,4240,packet 56⟩,⟨4263,4262,4263,packet 64⟩,
   ⟨4290,4285,4286,packet 72⟩,⟨4317,4308,4309,packet 80⟩,
   ⟨4344,4331,4332,packet 88⟩,⟨4371,4354,4355,packet 96⟩,
   ⟨4398,4377,4378,packet 104⟩,⟨4425,4400,4401,packet 112⟩,
   ⟨4452,4423,4424,packet 120⟩,⟨4679,4664,4665,packet 128⟩,
   ⟨4717,4698,4699,packet 136⟩,⟨4749,4726,4727,packet 144⟩,
   ⟨4781,4754,4755,packet 152⟩,⟨4810,4779,4780,packet 160⟩,
   ⟨4837,4802,4803,packet 168⟩,⟨4864,4825,4826,packet 176⟩,
   ⟨4891,4848,4849,packet 184⟩,⟨4918,4871,4872,packet 192⟩,
   ⟨4945,4894,4895,packet 200⟩,⟨4972,4917,4918,packet 208⟩,
   ⟨4999,4940,4941,packet 216⟩,⟨5026,4963,4964,packet 224⟩,
   ⟨5053,4986,4987,packet 232⟩,⟨5080,5009,5010,packet 240⟩,
   ⟨5107,5032,5033,packet 248⟩]

def byThread (d : Live) := { d with value := fun tid => d.value (tid/32) }
def regs := inputs ++ outputs.map byThread

end Address

def Address (tid : Nat) (s : State) : Prop := Live.Known Address.regs tid s

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
