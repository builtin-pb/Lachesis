import Kernels.GatedDelta.NumOwn

/-! # A chunk of warps 4 to 7

What the 128 threads leave in the buffers is the claim's chunk of what they found there. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat}
namespace State

theorem shapes_eq (p i n : Nat) : (chunk p i n).map Code.shape = (chunk (if p%32 = 0 then 0 else 1) 0 0).map Code.shape := by
  by_cases e : p%32 = 0
  · rw [ite_eq_left e]
    simp only [chunk,returned,e,ite_true,Nat.zero_mod,List.map_append,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs,enter,rounded,decays,values,residual,corrected,room,stored,Inverse.hold,Inverse.tell]
  · rw [ite_eq_right e]
    simp only [chunk,returned,e,ite_false,Bool.false_eq_true,show ¬(1%32 = 0) by decide,List.map_append,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs,enter,rounded,decays,values,residual,corrected,room,stored,Inverse.hold,Inverse.tell]

set_option maxRecDepth 100000

theorem holds (p i n : Nat) : (settle bad ((chunk p i n).map Code.shape)).1 = true := by
  rw [shapes_eq]; split <;> decide +kernel

theorem Crew.eqs (C : Crew σ c i n M F) : ∀ p < 128, ∀ q ∈ lines, eqAt (F p) q := by
  intro p hp q hq
  obtain ⟨t,lead,F₀,at_,-,-,B,-⟩ := C p hp
  obtain ⟨hq,nb⟩ := List.mem_filter.mp hq
  refine B.steady (holds p i n) q ?_ (by simpa using nb)
  rw [shapes_eq]
  split
  · have h : ((Inverse.linesOf (chunk 1 0 0)).all (bit (bits1 (Inverse.linesOf (chunk 0 0 0)) 0))) = true := by decide +kernel
    have := List.all_eq_true.mp h q hq
    rw [bit_eq,bits1_bit] at this
    simpa [Inverse.linesOf] using this
  · exact hq

theorem Crew.scale (C : Crew σ c i n M F) : ∀ p < 128, F p 2354 = factor k := by
  intro p hp
  obtain ⟨t,lead,F₀,at_,-,-,B,-,h⟩ := C p hp
  rw [B.keeps 2354 ?_,h]
  have e : (chunk p i n).flatMap Code.outs = ((chunk p i n).map Code.shape).flatMap Stretch.outs := by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun a _ => by cases a <;> rfl
  rw [e,shapes_eq]
  split <;> decide +kernel

/-! ## What the threads' registers hold, by the token and the coordinate -/

/-- Two numbers of 16 bits in a cell. -/
def two (a b : Nat) : Nat := a + 2^16*b

theorem two_bits (w : Nat) : w % 2^32 = two (bits w (16*0) 16) (bits w (16*1) 16) := by unfold two bits; omega

def seatOf (i e : Nat) := 32*(e/32) + 4*(e%8) + i%8/2
def slotOf (i e : Nat) := 4*(i/8) + 2*(e/8%2) + i%2

/-- The number of the token `i` and the coordinate `e` in the registers `r`, one in each. -/
def one1 (F : Nat → Nat → Nat) (r : Nat → Nat → Nat) : Mat := fun i e => F (seatOf i e) (r (e/16%2) (slotOf i e)) % 2^32
/-- The same, two in each. -/
def one2 (F : Nat → Nat → Nat) (r : Nat → Nat → Nat) : Mat := fun i e => bits (F (seatOf i e) (r (e/16%2) (slotOf i e/2))) (16*(slotOf i e%2)) 16

theorem seat_at {p s j : Nat} (hp : p < 128) (hs : s < 2) (hj : j < 32) : seatOf (token p j) (coord p s j) = p ∧ coord p s j/16%2 = s ∧ slotOf (token p j) (coord p s j) = j := by
  have a : coord p s j/32 = p/32 ∧ coord p s j%8 = p%32/4 ∧ coord p s j/16%2 = s ∧ coord p s j/8%2 = j%4/2 := by unfold coord; omega
  have b : token p j%8/2 = p%4 ∧ token p j/8 = j/4 ∧ token p j%2 = j%2 := by unfold token; omega
  unfold seatOf slotOf
  rw [a.1,a.2.1,a.2.2.1,a.2.2.2,b.1,b.2.1,b.2.2]; omega

theorem one1_at {r : Nat → Nat → Nat} {p s j : Nat} (hp : p < 128) (hs : s < 2) (hj : j < 32) : one1 F r (token p j) (coord p s j) = F p (r s j) % 2^32 := by
  obtain ⟨a,b,e⟩ := seat_at hp hs hj; unfold one1; rw [a,b,e]
theorem one2_at {r : Nat → Nat → Nat} {p s j : Nat} (hp : p < 128) (hs : s < 2) (hj : j < 32) : one2 F r (token p j) (coord p s j) = bits (F p (r s (j/2))) (16*(j%2)) 16 := by
  obtain ⟨a,b,e⟩ := seat_at hp hs hj; unfold one2; rw [a,b,e]

/-- The numbers of the rows of the state. -/
def row1 (F : Nat → Nat → Nat) (r : Nat → Nat → Nat) : Mat := fun e d => F e (r (d/32) (d%32)) % 2^32
def row2 (F : Nat → Nat → Nat) (r : Nat → Nat → Nat) : Mat := fun e d => bits (F e (r (d/32) (d%32/2))) (16*(d%2)) 16

/-- A cell of two tokens' numbers. -/
theorem pair_at {r : Nat → Nat → Nat} {i e : Nat} (hi : i < 32) (he : e < 128) : ∃ p < 128, ∃ s < 2, ∃ J < 16, e = coord p s (2*J) ∧ i = token p (2*J)/2 ∧
    F p (r s J) % 2^32 = two (one2 F r (2*i) e) (one2 F r (2*i+1) e) := by
  obtain ⟨p,hp,s,hs,j,hj,e1,e2⟩ := place (i := 2*i) (e := e) (by omega) he
  have j0 : j%2 = 0 := by unfold token at e1; omega
  obtain ⟨J,rfl⟩ : ∃ J, j = 2*J := ⟨j/2,by omega⟩
  refine ⟨p,hp,s,hs,J,by omega,e2,by omega,?_⟩
  rw [two_bits,e1,show token p (2*J)+1 = token p (2*J+1) by unfold token; omega,e2,one2_at hp hs hj]
  have : coord p s (2*J) = coord p s (2*J+1) := by unfold coord; omega
  rw [this,one2_at hp hs (by omega)]
  congr 3 <;> first | omega | (congr 1; omega)

/-- **What a chunk leaves** in the buffers. -/
structure Leaves (σ : Scene H) (c : Fin k.nctas) (n : Nat) (H' Z R I X D O : Mat) : Prop where
  image : ∀ e < 128, ∀ j < 64, ∀ {T}, 10000*n+2722 < T → T ≤ 10000*n+10000 → σ.Kept [.cell c e (192+j)] T (two (H' e (2*j)) (H' e (2*j+1)))
  aged : ∀ e < 128, ∀ d < 128, ∀ {T}, 10000*n+2860 < T → T ≤ 10000*n+5000 → σ.Kept [.cell c e d] T (Z e d)
  residual : ∀ i < 32, ∀ e < 128, ∀ {T}, 10000*n+9 < T → T ≤ 10000*n+200 → σ.Kept [.cell c e (448+i)] T (two (R (2*i) e) (R (2*i+1) e))
  start : ∀ i < 64, ∀ e < 128, ∀ {T}, 10000*n+167 < T → T ≤ 10000*n+230 → σ.Kept [.cell c e (128+i)] T (I i e)
  correction : ∀ i < 32, ∀ e < 128, ∀ {T}, 10000*n+258 < T → T ≤ 10000*n+10000 → σ.Kept [.cell c e (448+i)] T (two (X (2*i) e) (X (2*i+1) e))
  decayed : ∀ i < 32, ∀ e < 128, ∀ {T}, 10000*n+3579 < T → T ≤ 10000*n+10000 → σ.Kept [.cell c e (480+i)] T (two (D (2*i) e) (D (2*i+1) e))
  output : ∀ i < 64, ∀ e < 128, ∀ {T}, 10000*n+3737 < T → T ≤ 10000*n+10000 → σ.Kept (bytes c 2 (output n + entry i e)) T (O i e)

theorem Crew.leaves (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) :
    Leaves σ c n (row2 F imageReg) (row1 F agedReg) (one2 F residualReg) (one1 F startReg) (one2 F correctionReg) (one2 F decayedReg) (one2 F outputReg) := by
  constructor
  · intro e he j hj T h0 h1
    have := C.image hσ he (b := j/16) (j := j%16) (T := T) (by omega) (by omega) (by omega)
    rw [show 192 + 16*(j/16) + j%16 = 192+j by omega,two_bits] at this
    unfold row2
    rwa [show 2*j/32 = j/16 by omega,show 2*j%32/2 = j%16 by omega,show 2*j%2 = 0 by omega,show (2*j+1)/32 = j/16 by omega,show (2*j+1)%32/2 = j%16 by omega,show (2*j+1)%2 = 1 by omega]
  · intro e he d hd T h0 h1
    have := C.aged hσ he (b := d/32) (j := d%32) (T := T) (by omega) (by omega) (by omega)
    rwa [show 32*(d/32) + d%32 = d by omega] at this
  · intro i hi e he T h0 h1
    obtain ⟨p,hp,s,hs,J,hJ,e1,e2,e3⟩ := pair_at (F := F) (r := residualReg) hi he
    rw [← e3,e1,e2]
    exact C.residual hσ hp hs hJ (by omega)
  · intro i hi e he T h0 h1
    obtain ⟨p,hp,s,hs,j,hj,rfl,rfl⟩ := place hi he
    rw [one1_at hp hs hj]
    exact C.start hσ hp hs hj (by omega)
  · intro i hi e he T h0 h1
    obtain ⟨p,hp,s,hs,J,hJ,e1,e2,e3⟩ := pair_at (F := F) (r := correctionReg) hi he
    rw [← e3,e1,e2]
    exact C.correction hσ hp hs hJ (by omega)
  · intro i hi e he T h0 h1
    obtain ⟨p,hp,s,hs,J,hJ,e1,e2,e3⟩ := pair_at (F := F) (r := decayedReg) hi he
    rw [← e3,e1,e2]
    exact C.decayed hσ hp hs hJ (by omega)
  · intro i hi e he T h0 h1
    obtain ⟨p,hp,s,hs,j,hj,rfl,rfl⟩ := place hi he
    rw [one2_at hp hs hj]
    have := C.outputs hσ (p := p) (s := s) (x := j/8) (m := j/2%4) (h := j%2) (T := T) hp hs (by omega) (by omega) (by omega) h0 h1
    rwa [show 4*(j/8)+j/2%4 = j/2 by omega,show 2*(j/2)+j%2 = j by omega] at this

/-- What a chunk finds in the buffers. -/
structure Finds (σ : Scene H) (c : Fin k.nctas) (n : Nat) (L G : Nat → Nat) (V S P Y x o : Mat) : Prop where
  sum : ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate n j)) (10000*n+5000) (L j)
  prod : ∀ j < 64, σ.Kept (bytes c 4 (State.prod n j)) (10000*n+5000) (G j)
  value : ∀ i < 64, ∀ e < 128, σ.Kept (bytes c 2 (State.value n + entry i e)) (10000*n+5000) (V i e)
  state : ∀ e < 128, ∀ d < 128, σ.Kept [.cell c e d] (10000*n+2440) (S e d)
  key : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (384+i)] (10000*n+100) (P i e)
  query : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (128+i)] (10000*n+100) (Y i e)
  solved : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (384+i)] (10000*n+300) (x i e)
  final : ∀ i < 64, ∀ e < 128, σ.Kept [.cell c e (128+i)] (10000*n+300) (o i e)

theorem bits_all {v : Nat} (h : v < 2^32) : bits v 0 32 = v := by unfold bits; omega

/-- **What the threads' registers hold** is what they found, and what they leave. -/
theorem Crew.filled (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {L G : Nat → Nat} {V S P Y x o : Mat} (f : Finds σ c n L G V S P Y x o) :
    Filled F (GatedDelta.scale k % 2^32) L G V S (row2 F imageReg) (row1 F agedReg) P Y (one2 F residualReg) (one1 F startReg) x (one2 F correctionReg) (one2 F decayedReg) o (one2 F outputReg) := by
  have L32 : ∀ j < 64, L j < 2^32 := fun j hj => by have := (f.sum j hj).1; rwa [bytes_span] at this
  have G32 : ∀ j < 64, G j < 2^32 := fun j hj => by have := (f.prod j hj).1; rwa [bytes_span] at this
  constructor
  · intro p hp h hh
    rw [C.scale p hp]
    have e : ∀ x h, h < 2 → bits (cat 32 (x%2^32) (x%2^32)) (32*h) 32 = x%2^32 := fun x h hh => by
      have lt := Nat.mod_lt x (show 0 < 2^32 by decide)
      unfold cat
      rw [Nat.mod_eq_of_lt lt,pair_num lt lt hh]; split <;> rfl
    have f : (k.arg 21).field 0 4 = GatedDelta.scale k % 2^32 := by unfold Nat.field GatedDelta.scale; simp
    unfold factor
    rw [f]
    exact e _ h hh
  · intro p hp; rw [(C.gates hσ flow f.sum f.prod hp).1,bits_all (G32 _ (by decide))]
  · intro p hp j hj
    have := (C.gates hσ flow f.sum f.prod hp).2.2.1 (j/4) (by omega) (j%2) (by omega)
    exact this.trans (congrArg G (by unfold token; omega))
  · intro p hp; rw [(C.gates hσ flow f.sum f.prod hp).2.1,bits_all (L32 _ (by decide))]
  · intro p hp g hg h hh; rw [(C.gates hσ flow f.sum f.prod hp).2.2.2 g hg h hh,bits_all (L32 _ (by omega))]
  · intro p hp b hb j hj
    obtain ⟨e,lt⟩ := C.state hσ flow f.state hp hb hj
    rw [e,bits_all lt]
  · intro p hp b hb j hj
    unfold row2
    rw [show (32*b+j)/32 = b by omega,show (32*b+j)%32 = j by omega,show (32*b+j)%2 = j%2 by omega]
  · intro p hp b hb j hj
    unfold row1
    rw [show (32*b+j)/32 = b by omega,show (32*b+j)%32 = j by omega]; unfold bits; omega
  · intro p hp s hs j hj
    have := C.values hσ flow f.value (p := p) (s := s) (x := j/8) (m := j/2%4) (h := j%2) hp hs (by omega) (by omega) (by omega)
    rwa [show 4*(j/8)+j/2%4 = j/2 by omega,show 2*(j/2)+j%2 = j by omega] at this
  · intro p hp s hs j hj; obtain ⟨e,lt⟩ := C.keys hσ flow f.key hp hs hj; rw [e,bits_all lt]
  · intro p hp s hs j hj; obtain ⟨e,lt⟩ := C.queries hσ flow f.query hp hs hj; rw [e,bits_all lt]
  · intro p hp s hs j hj; rw [one2_at hp hs hj]
  · intro p hp s hs j hj; rw [one1_at hp hs hj]; unfold bits; omega
  · intro p hp s hs j hj; obtain ⟨e,lt⟩ := C.solved hσ flow f.solved hp hs hj; rw [e,bits_all lt]
  · intro p hp s hs j hj; rw [one2_at hp hs hj]
  · intro p hp s hs j hj; rw [one2_at hp hs hj]
  · intro p hp s hs j hj; obtain ⟨e,lt⟩ := C.final hσ flow f.final hp hs hj; rw [e,bits_all lt]
  · intro p hp s hs j hj; rw [one2_at hp hs hj]

end State

/-- An operation reads 32 bits of the scale. -/
theorem calc_low {o : Lachesis.Float.Arith} {x s w : Nat} (h : Calc Lachesis.Float.f32 o [x,s%2^32] w) : Calc Lachesis.Float.f32 o [x,s] w := by
  rw [flt_iff (.inl rfl)] at h ⊢
  have := ex_mod (f := Lachesis.Float.f32) (.inl rfl) s
  simp only [List.map_cons,List.map_nil] at h ⊢
  rwa [show s % 2^32 = s % 2^Lachesis.Float.f32.bits from rfl,this] at h

theorem Weights.low {s : Nat} {Q K A W : Mat} {β L : Nat → Nat} (h : Weights (s%2^32) Q K β L A W) : Weights s Q K β L A W := by
  obtain ⟨M,U,h1,h2⟩ := h
  refine ⟨M,U,h1,fun i hi j hj => ?_⟩
  obtain ⟨t,kk,qk,u,v,a,b,c,d,⟨p,q,e1,e2,e3⟩,f⟩ := h2 i hi j hj
  exact ⟨t,kk,qk,u,v,a,b,c,d,⟨p,q,e1,calc_low e2,e3⟩,f⟩

theorem Chunk.low {s : Nat} {Q K V S O S' : Mat} {g β : Nat → Nat} (h : Chunk (s%2^32) Q K V g β S O S') : Chunk s Q K V g β S O S' := by
  obtain ⟨L,G,A,W,H,R,X,D,decay,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨L,G,A,W,H,R,X,D,decay,h1,h2.low,h3,h4,h5,h6,fun i hi e he => ?_,h8⟩
  obtain ⟨q,u,z,w,a,b,c,r⟩ := h7 i hi e he
  exact ⟨q,u,z,w,a,b,calc_low c,r⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.Crew.leaves
#print axioms Lachesis.GatedDelta.State.Crew.filled
#print axioms Lachesis.GatedDelta.Chunk.low
