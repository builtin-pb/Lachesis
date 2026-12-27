import Kernels.GatedDelta.NumLane
import Kernels.GatedDelta.NumRan
import Kernels.GatedDelta.NumDiagonal
import Kernels.GatedDelta.State

/-! # The state's warps: residuals, corrections, outputs and the state's decay

A thread has a row of the state, 128 numbers in four blocks `b` of 32. Of the products with 64 tokens it has two sides `s` of 32
numbers `j`, at four coordinates of eight tokens each. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32 Arith)
namespace State
open Inverse (linesOf)

/-- Tensor Memory's stores name each pair of registers from the last pair on. -/
def back (r J : Nat) : Nat := r - 2*(J/2) + J%2

/-! Registers: of the state, its bf16 image and its decay; of the predictions, values, gates and residuals; of the queries' products;
of the corrections, their decays and the two images; of the outputs. -/

def stateReg (b j : Nat) := 2648 + 48*b + j
def imageReg (b J : Nat) := back (3054 + 24*b) J
def agedReg (b j : Nat) := back (3225 + 32*b) j
def keyReg (s j : Nat) := 3459 + 48*s + j
def valueReg (s J : Nat) := 3423 + 18*s + J
def gateReg (x : Nat) := 3325 + x
def residualReg (s J : Nat) := back (3746 + 16*s) J
def queryReg (s j : Nat) := 3766 + 48*s + j
def startReg (s j : Nat) := back (3956 + 32*s) j
def solvedReg (s j : Nat) := 3994 + 104*s + j
def correctionReg (s J : Nat) := back (4260 + 88*s) J
def decayedReg (s J : Nat) := back (4332 + 88*s) J
def decayReg (g h : Nat) := (if g = 7 then 4225 else 3343 + 10*g) + h
def logReg (g h : Nat) := (if g = 0 then 3334 else 3335 + 10*g) + h
def finalReg (s j : Nat) := 4432 + 48*s + j
def outputReg (s m : Nat) := 4628 + 6*(m/4) + m%4 + 25*s

/-! The lines that make them. -/

def imageLines (b j : Nat) : List Nat := [2460+17*b+j/2] ++ List.range' (2653-32*b-2*(j/2)) 2 ++ [2655+17*b+j/4,2670+17*b-j/4]
def agedLines (b j : Nat) : List Nat := [2460+17*b+j/2,2728,2729+16*b+j/2,2808+17*b-j/2]
def residualLines (s j : Nat) : List Nat := [2977+17*s-j/2,2995+16*s+j/2] ++ List.range' (3029+56*s+7*(j/4)) 7 ++ [3148+9*s-j/4]
def startLines (s j : Nat) : List Nat := [3180+17*s-j/2] ++ List.range' (3198+32*s+2*(j/2)) 2 ++ [3277+17*s-j/2]
def correctionLines (s j : Nat) : List Nat := List.range' (3320+57*s-2*(j/4)) 2 ++ List.range' (3322+57*s+5*(j/4)) 5 ++ [3471+58*s-j/4]
def decayLines (g h : Nat) : List Nat := (if g = 0 then List.range' 2874 8 else 2876 :: List.range' (2875+8*g) (if g = 7 then 5 else 7)) ++ [3443,3444]
def decayedLines (s j : Nat) : List Nat := List.range' (3320+57*s-2*(j/4)) 2 ++ (if j/4 = 7 then List.range' 3445 3 else List.range' (3422+3*(j/4)) 3) ++ List.range' (3448+2*(j/4)) (2*s) ++
      List.range' (3473+58*s+5*(j/4)) 5 ++ [3520+58*s-j/4]
def outputLines (s j : Nat) : List Nat := List.range' (3596+17*s+4*(j/8)) 4 ++ List.range' (3685-32*s-8*(j/8)) 8 ++ List.range' (3695+21*s+5*(j/8)) 4

theorem imageTerm : ∀ b < 4, ∀ j < 32, term (edgesAt (imageLines b j)) 7 (.reg (imageReg b (j/2)) (j%2) 16) =
    .cast f32 bf16 (.leaf (.reg (stateReg b j) 0 32)) := by decide +kernel

theorem agedTerm : ∀ b < 4, ∀ j < 32, term (edgesAt (agedLines b j)) 7 (.reg (agedReg b j) 0 32) =
    .two f32 .mul (.leaf (.reg (stateReg b j) 0 32)) (.leaf (.reg 2646 0 32)) := by decide +kernel

theorem residualTerm : ∀ s < 2, ∀ j < 32, term (edgesAt (residualLines s j)) 9 (.reg (residualReg s (j/2)) (j%2) 16) =
    .two bf16 .sub (.leaf (.reg (valueReg s (j/2)) (j%2) 16)) (.cast f32 bf16 (.two f32 .mul (.leaf (.reg (keyReg s j) 0 32)) (.leaf (.reg (gateReg (j/4)) (j%2) 32)))) := by decide +kernel

theorem startTerm : ∀ s < 2, ∀ j < 32, term (edgesAt (startLines s j)) 7 (.reg (startReg s j) 0 32) =
    .two f32 .mul (.two f32 .mul (.leaf (.reg (queryReg s j) 0 32)) (.leaf (.reg (gateReg (j/4)) (j%2) 32))) (.leaf (.reg 2354 (j%2) 32)) := by decide +kernel

theorem correctionTerm : ∀ s < 2, ∀ j < 32, term (edgesAt (correctionLines s j)) 7 (.reg (correctionReg s (j/2)) (j%2) 16) =
    .cast f32 bf16 (.leaf (.reg (solvedReg s j) 0 32)) := by decide +kernel

theorem decayTerm : ∀ g < 8, ∀ h < 2, term (edgesAt (decayLines g h)) 9 (.reg (decayReg g h) 0 32) =
    .approx .ex2 (.two f32 .add (.leaf (.reg 3333 0 32)) (.one f32 .neg (.leaf (.reg (logReg g h) 0 32)))) := by decide +kernel

theorem decayedTerm : ∀ s < 2, ∀ j < 32, term (edgesAt (decayedLines s j)) 9 (.reg (decayedReg s (j/2)) (j%2) 16) =
    .cast f32 bf16 (.two f32 .mul (.leaf (.reg (solvedReg s j) 0 32)) (.leaf (.reg (decayReg (j/4) (j%2)) 0 32))) := by decide +kernel

theorem outputTerm : ∀ s < 2, ∀ j < 32, term (edgesAt (outputLines s j)) 7 (.reg (outputReg s (j/2)) (j%2) 16) =
    .cast f32 bf16 (.leaf (.reg (finalReg s j) 0 32)) := by decide +kernel

/-- The lines whose equations a chunk does not keep: each changes its register in place. -/
def bad : List Nat := [2450,2452,2457,2943,2945,3590,3592]

/-- The lines of the 128 threads. -/
noncomputable abbrev lines : List Nat := (linesOf (chunk 1 0 0)).filter fun q => !bad.contains q

theorem masked {q : Nat} (h : bit (bits1 lines 0) q = true) : q ∈ lines := by
  rw [bit_eq,bits1_bit] at h; simpa using h

theorem lines_in : (∀ b < 4, ∀ j < 32, (∀ q ∈ imageLines b j, q ∈ lines) ∧ ∀ q ∈ agedLines b j, q ∈ lines) ∧ (∀ g < 8, ∀ h < 2, ∀ q ∈ decayLines g h, q ∈ lines) ∧
    ∀ s < 2, ∀ j < 32, ((((∀ q ∈ residualLines s j, q ∈ lines) ∧ ∀ q ∈ startLines s j, q ∈ lines) ∧ ∀ q ∈ correctionLines s j, q ∈ lines) ∧ ∀ q ∈ decayedLines s j, q ∈ lines) ∧ ∀ q ∈ outputLines s j, q ∈ lines := by
  have h : (((List.range 4).all fun b => (List.range 32).all fun j => (imageLines b j).all (bit (bits1 lines 0)) && (agedLines b j).all (bit (bits1 lines 0))) &&
    ((List.range 8).all fun g => (List.range 2).all fun h => (decayLines g h).all (bit (bits1 lines 0))) &&
    (List.range 2).all fun s => (List.range 32).all fun j => (residualLines s j).all (bit (bits1 lines 0)) && (startLines s j).all (bit (bits1 lines 0)) && (correctionLines s j).all (bit (bits1 lines 0)) &&
      (decayedLines s j).all (bit (bits1 lines 0)) && (outputLines s j).all (bit (bits1 lines 0))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true] at h
  exact ⟨fun b hb j hj => ⟨fun q hq => masked ((h.1.1 b hb j hj).1 q hq),fun q hq => masked ((h.1.1 b hb j hj).2 q hq)⟩,fun g hg i hi q hq => masked (h.1.2 g hg i hi q hq),
    fun s hs j hj => have h := h.2 s hs j hj; ⟨⟨⟨⟨fun q hq => masked (h.1.1.1.1 q hq),fun q hq => masked (h.1.1.1.2 q hq)⟩,fun q hq => masked (h.1.1.2 q hq)⟩,fun q hq => masked (h.1.2 q hq)⟩,fun q hq => masked (h.2 q hq)⟩⟩

/-- The value coordinate and the token of the thread `p`'s number `j` of the side `s`. -/
def coord (p s j : Nat) := 32*(p/32) + 16*s + p%32/4 + 8*(j%4/2)
def token (p j : Nat) := 8*(j/4) + 2*(p%4) + j%2

/-- What the registers of the 128 threads hold: the scale `s`, the sums `L` and products `G` of the gates, the values `V`, the state `S`, its image `H` and its
decay `Z`, the products `P` of the keys and `Y` of the queries, the residuals `R`, the scaled products `I`, the corrections `x`, `X` and `D`, and the outputs `o` and `O`. -/
structure Filled (F : Nat → Nat → Nat) (s : Nat) (L G : Nat → Nat) (V S H Z P Y R I x X D o O : Mat) : Prop where
  scale : ∀ p < 128, ∀ h < 2, bits (F p 2354) (32*h) 32 = s
  prod : ∀ p < 128, bits (F p 2646) 0 32 = G 63
  gate : ∀ p < 128, ∀ j < 32, bits (F p (gateReg (j/4))) (32*(j%2)) 32 = G (token p j)
  last : ∀ p < 128, bits (F p 3333) 0 32 = L 63
  log : ∀ p < 128, ∀ g < 8, ∀ h < 2, bits (F p (logReg g h)) 0 32 = L (8*g + 2*(p%4) + h)
  state : ∀ p < 128, ∀ b < 4, ∀ j < 32, bits (F p (stateReg b j)) 0 32 = S p (32*b+j)
  image : ∀ p < 128, ∀ b < 4, ∀ j < 32, bits (F p (imageReg b (j/2))) (16*(j%2)) 16 = H p (32*b+j)
  aged : ∀ p < 128, ∀ b < 4, ∀ j < 32, bits (F p (agedReg b j)) 0 32 = Z p (32*b+j)
  value : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (valueReg s (j/2))) (16*(j%2)) 16 = V (token p j) (coord p s j)
  key : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (keyReg s j)) 0 32 = P (token p j) (coord p s j)
  query : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (queryReg s j)) 0 32 = Y (token p j) (coord p s j)
  residual : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (residualReg s (j/2))) (16*(j%2)) 16 = R (token p j) (coord p s j)
  start : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (startReg s j)) 0 32 = I (token p j) (coord p s j)
  solved : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (solvedReg s j)) 0 32 = x (token p j) (coord p s j)
  correction : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (correctionReg s (j/2))) (16*(j%2)) 16 = X (token p j) (coord p s j)
  decayed : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (decayedReg s (j/2))) (16*(j%2)) 16 = D (token p j) (coord p s j)
  final : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (finalReg s j)) 0 32 = o (token p j) (coord p s j)
  output : ∀ p < 128, ∀ s < 2, ∀ j < 32, bits (F p (outputReg s (j/2))) (16*(j%2)) 16 = O (token p j) (coord p s j)

theorem place {i e : Nat} (hi : i < 64) (he : e < 128) : ∃ p < 128, ∃ s < 2, ∃ j < 32, i = token p j ∧ e = coord p s j := by
  refine ⟨32*(e/32) + 4*(e%8) + i%8/2,by omega,e/16%2,by omega,4*(i/8) + 2*(e/8%2) + i%2,by omega,?_,?_⟩
  · unfold token
    rw [show (4*(i/8) + 2*(e/8%2) + i%2)/4 = i/8 by omega,show (32*(e/32) + 4*(e%8) + i%8/2)%4 = i%8/2 by omega,show (4*(i/8) + 2*(e/8%2) + i%2)%2 = i%2 by omega]
    omega
  · unfold coord
    rw [show (4*(i/8) + 2*(e/8%2) + i%2)%4/2 = e/8%2 by omega,show (32*(e/32) + 4*(e%8) + i%8/2)/32 = e/32 by omega,show (32*(e/32) + 4*(e%8) + i%8/2)%32/4 = e%8 by omega]
    omega

/-- The thread that makes the decay a correction uses is its own. -/
theorem own {p s j : Nat} (hs : s < 2) : 32*((8*(coord p s j/32) + coord p s j%8)/8) + 4*((8*(coord p s j/32) + coord p s j%8)%8) + token p j%8/2 = p := by
  have a : coord p s j/32 = p/32 := by unfold coord; omega
  have b : coord p s j%8 = p%32/4 := by unfold coord; omega
  have c : token p j%8/2 = p%4 := by unfold token; omega
  rw [a,b,c]; omega

/-- **Warps 4 to 7 compute the claim's chunk**, of the weights and of the tensor cores' products. -/
theorem chunk_of {F : Nat → Nat → Nat} {s : Nat} {L G g β : Nat → Nat} {Q K V S H Z P Y R I x X D o O S' A W : Mat} (f : Filled F s L G V S H Z P Y R I x X D o O)
    (eqs : ∀ p < 128, ∀ q ∈ lines, eqAt (F p) q) (scan : Scan g L G) (weights : Weights s Q K β L A W)
    (ks : ∀ i < 64, ∀ e < 128, Product .tc 16 8 (H e) (K i) 0 (P i e))
    (qs : ∀ i < 64, ∀ e < 128, Product .tc 16 8 (H e) (Q i) 0 (Y i e))
    (solve : ∀ i < 64, ∀ e < 128, Product .tc 16 4 (fun j => R j e) (A i) 0 (x i e))
    (out : ∀ i < 64, ∀ e < 128, Product .tc 16 4 (fun j => X j e) (W i) (I i e) (o i e))
    (update : ∀ e < 128, ∀ d < 128, Product .tc 16 4 (fun j => D j e) (fun j => K j d) (Z e d) (S' e d)) :
    Chunk s Q K V g β S O S' := by
  obtain ⟨m1,m2,m3⟩ := lines_in
  have col {d : Nat} (hd : d < 128) : ∃ b < 4, ∃ j < 32, d = 32*b+j := ⟨d/32,by omega,d%32,by omega,by omega⟩
  refine ⟨L,G,A,W,H,R,X,D,fun i l => bits (F (32*(l/8) + 4*(l%8) + i%8/2) (decayReg (i/8) (i%2))) 0 32,scan,weights,?_,?_,?_,?_,?_,?_⟩
  · intro p hp d hd
    obtain ⟨b,hb,j,hj,rfl⟩ := col hd
    obtain ⟨v,h,h1⟩ := made (fun q h => eqs p hp q ((m1 b hb j hj).1 q h)) (imageTerm b hb j hj)
    cases h
    simp only [Num.val] at h1
    rwa [f.state p hp b hb j hj,f.image p hp b hb j hj] at h1
  · intro i hi l hl
    have hp : 32*(l/8) + 4*(l%8) + i%8/2 < 128 := by omega
    obtain ⟨v,⟨a,u,h,⟨w,h',h1⟩,h2⟩,h3⟩ := made (fun q h => eqs _ hp q (m2 (i/8) (by omega) (i%2) (by omega) q h)) (decayTerm (i/8) (by omega) (i%2) (by omega))
    cases h; cases h'
    simp only [Num.val] at h1 h2 h3
    rw [f.log _ hp _ (by omega) _ (by omega),show 8*(i/8) + 2*((32*(l/8) + 4*(l%8) + i%8/2)%4) + i%2 = i by omega] at h1
    rw [f.last _ hp] at h2
    exact ⟨u,v,h1,h2,h3⟩
  all_goals intro i hi e he
  · obtain ⟨p,hp,s,hs,j,hj,rfl,rfl⟩ := place hi he
    obtain ⟨a,b,h,⟨w,⟨c,d,h',h'',h1⟩,h2⟩,h3⟩ := made (fun q h => eqs p hp q ((m3 s hs j hj).1.1.1.1 q h)) (residualTerm s hs j hj)
    cases h; cases h'; cases h''
    simp only [Num.val] at h1 h2 h3
    rw [f.key p hp s hs j hj,f.gate p hp j hj] at h1
    rw [f.value p hp s hs j hj,f.residual p hp s hs j hj] at h3
    exact ⟨_,_,_,ks _ hi _ he,h1,h2,h3⟩
  · obtain ⟨p,hp,s,hs,j,hj,rfl,rfl⟩ := place hi he
    obtain ⟨a,h,h1⟩ := made (fun q h => eqs p hp q ((m3 s hs j hj).1.1.2 q h)) (correctionTerm s hs j hj)
    obtain ⟨y,⟨a',b,h',h'',h2⟩,h3⟩ := made (fun q h => eqs p hp q ((m3 s hs j hj).1.2 q h)) (decayedTerm s hs j hj)
    cases h; cases h'; cases h''
    simp only [Num.val] at h1 h2 h3
    rw [f.solved p hp s hs j hj] at h1 h2
    rw [f.correction p hp s hs j hj] at h1
    rw [f.decayed p hp s hs j hj] at h3
    refine ⟨_,_,solve _ hi _ he,h1,?_,h3⟩
    dsimp only
    rw [own hs,
      show token p j/8 = j/4 by unfold token; omega,show token p j%2 = j%2 by unfold token; omega]
    exact h2
  · obtain ⟨p,hp,s,hs,j,hj,rfl,rfl⟩ := place hi he
    obtain ⟨a,b,⟨a',b',h,h',h1⟩,h'',h2⟩ := made (fun q h => eqs p hp q ((m3 s hs j hj).1.1.1.2 q h)) (startTerm s hs j hj)
    obtain ⟨c,k0,h3⟩ := made (fun q h => eqs p hp q ((m3 s hs j hj).2 q h)) (outputTerm s hs j hj)
    cases h; cases h'; cases h''; cases k0
    simp only [Num.val] at h1 h2 h3
    rw [f.query p hp s hs j hj,f.gate p hp j hj] at h1
    rw [f.scale p hp _ (by omega),f.start p hp s hs j hj] at h2
    rw [f.final p hp s hs j hj,f.output p hp s hs j hj] at h3
    exact ⟨_,_,_,_,qs _ hi _ he,h1,h2,out _ hi _ he,h3⟩
  · obtain ⟨b,hb,j,hj,rfl⟩ := col he
    obtain ⟨a,c,h,h',h1⟩ := made (fun q h => eqs i hi q ((m1 b hb j hj).2 q h)) (agedTerm b hb j hj)
    cases h; cases h'
    simp only [Num.val] at h1
    rw [f.state i hi b hb j hj,f.prod i hi,f.aged i hi b hb j hj] at h1
    exact ⟨_,h1,update _ hi _ he⟩

end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.chunk_of
