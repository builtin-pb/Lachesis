import Kernels.GatedDelta.ProductSteps

/-! # The four products of warp 8 and the five of warp 10

The key dot products share their descriptor words with the query-key
products. The two products of the state use its rounded copy in columns
192..255. The last three consume the residual and the correction.
-/

namespace Lachesis.GatedDelta

inductive Contraction
  | kk | kkNext | qk | qkNext | ks | qs | solve | output | state

namespace Contraction

/-- The elections of the product's MMAs. -/
def sites : Contraction → List Nat
  | .kk => [3957,3967,3977,3990,4004,4018,4032,4046]
  | .kkNext => [4084,4098,4112,4126,4140,4154,4168,4182]
  | .qk => [4204,4222,4243,4264,4285,4306,4327,4348]
  | .qkNext => [4379,4400,4421,4442,4463,4489,4512,4529]
  | .ks => [4689,4709,4730,4751,4772,4793,4814,4835]
  | .qs => [4868,4883,4899,4915,4931,4947,4963,4980]
  | .solve => [5024,5039,5055,5072]
  | .output => [5116,5131,5147,5164]
  | .state => [5201,5215,5230,5246]

def offset (i : Nat) := 8192*(i/4) + 32*(i%4)
def key (u i : Nat) := 33792 + 16384*u + offset i
def query (u i : Nat) := 1024 + 16384*u + offset i

/-- The `i`th MMA, the chunk being in stage `u` of the shared operand. -/
def piece (op : Contraction) (i u : Nat) : Slice :=
  let acc := i != 0
  match op with
  | .kk => ⟨.square,256,key u i,key u i,acc⟩
  | .kkNext => ⟨.square,320,key u i,key u i,acc⟩
  | .qk => ⟨.square,256,query 0 i,key u i,acc⟩
  | .qkNext => ⟨.square,320,query 1 i,key u i,acc⟩
  | .ks => ⟨.tall,384,192+8*i,key u i,acc⟩
  | .qs => ⟨.tall,128,192+8*i,query u i,acc⟩
  | .solve => ⟨.tall,384,448+8*i,148480+8192*u+offset i,acc⟩
  | .output => ⟨.tall,128,448+8*i,173056+8192*u+offset i,true⟩
  | .state => ⟨.update,0,480+8*i,33792+16384*u+2048*i,true⟩

def depth : Contraction → Nat
  | .qs | .output => 2
  | .solve => 3
  | _ => 4

/-- The product of the chunk `j` after the body's first. -/
def steps (op : Contraction) (j : Nat) : List Step :=
  op.sites.zipIdx.map fun (pc,i) => ⟨some pc,.product op.depth j (op.piece i)⟩

end Contraction
end Lachesis.GatedDelta
