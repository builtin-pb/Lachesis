import Kernels.GatedDelta.HeapWrites
import Kernels.GatedDelta.NumKept
import Kernels.GatedDelta.NumTensor
import Kernels.GatedDelta.NumCrewShared

/-! # The output that is sent is the output that the block has computed

The copy of a half tile finds what is kept in the output's buffer at the time of the copy. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Output Paths
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H}

/-- The two layouts of a tile are one. -/
theorem spot_entry {a u e y : Nat} (he : e < 64) (hy : y < 2) : 8192*u + spot a e y = entry a (64*u+e) + y := by
  have low : ∀ m < 8, ∀ e < 64, ∀ y < 2, (2*e+y) ^^^ (m*16) = ((2*e) ^^^ (16*m)) + y := by decide +kernel
  have h := low (a%8) (Nat.mod_lt _ (by decide)) e he y hy
  rw [(spot_low he hy).1]
  unfold entry Inverse.cell
  dsimp only
  rw [Slice.and112,show (64*u+e)/64 = u by omega,show (64*u+e)%64 = e by omega,show 0 + 2*(64*a+e) = 128*a+2*e by omega,show (128*a+2*e)/8/16%8 = a%8 by omega,xor_split (by omega) (by omega)]
  omega

/-- **What is sent is what is kept in the output's buffer** when its half of the chunk is copied. -/
theorem Scene.Books.sent_value (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) {b h : Nat} {O : Mat}
    (hO : ∀ (c : Fin k.nctas) (i : Nat), i < tasks k c → seqNo k c i = b → headNo k c i = h → ∀ j < chunks k c i, ∀ a < 64, 64*j+a < GatedDelta.rows k b → ∀ e < 128,
      σ.Kept (bytes c 2 (State.output (prior k c i + j) + entry a e)) (10000*(prior k c i + j) + (5101 + e/64)) (O (64*j+a) e)) : (K.writes hσ he c).SentValue b h O := by
  rintro _ u w i r o _ ⟨t,s,S,ev,hb,hh,rfl,rfl,rfl,rfl⟩ a ha hr e he'
  have hO := hO t.1 s.i S.of.task hb hh s.j S.of.chunk
  have hu := S.of.half
  obtain ⟨i',v,-,er⟩ := S.unit
  have fp : H.X.fp r = tileShared t.1 (s.base k t.1) (inside (rowEnd k t.1 s.i) (start k (seqNo k t.1 s.i) + 64*s.j)) := by rw [Exec.fp,er]; rfl
  have at_ {a e : Nat} (ha : a < 64) (hr : 64*s.j+a < GatedDelta.rows k b) (he : e < 64) := hO a ha hr (64*s.u+e) (by omega)
  have span_ {o : Nat} : span H (bytes t.1 2 o) = 16 := Scene.span_sm (w := 2)
  have rd : H.X.Reads r := by simp [Exec.Reads,Exec.acc?,er,_root_.Lachesis.Op.reads]
  let val (z : Nat) : Nat := (((inside (rowEnd k t.1 s.i) (start k (seqNo k t.1 s.i) + 64*s.j))[z]?).map fun x => bits (O (64*s.j+x.1) (64*s.u+x.2.1)) (8*x.2.2) 8).getD 0
  have at0 := at_ ha hr he'
  refine ⟨by have := at0.1; rw [span_] at this; exact this,fun y hy z hz => ?_⟩
  have kept : ∀ z l, (H.X.fp r)[z]? = some l → ∃ T, σ.Timed r l T ∧ σ.Left l T (val z) := by
    intro z l hz
    rw [fp] at hz
    unfold tileShared at hz
    rw [List.getElem?_map] at hz
    obtain ⟨⟨a',e',y'⟩,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
    obtain ⟨m1,m2⟩ := mem_inside.mp (List.mem_of_getElem? hx)
    obtain ⟨h1,h2,h3⟩ := mem_idx.mp m1
    dsimp only at h1 h2 h3 m2
    have L := (at_ h1 (by unfold GatedDelta.rows; unfold rowEnd at m2; rw [← hb]; omega) h2).2 y' _ (by unfold bytes; rw [List.getElem?_map,List.getElem?_range h3]; rfl)
    have place : State.output (prior k t.1 s.i + s.j) + entry a' (64*s.u+e') + y' = s.base k t.1 + GatedDelta.spot a' e' y' := by
      rw [Nat.add_assoc,← spot_entry h2 h3,← Nat.add_assoc]; rfl
    dsimp only at L
    rw [place] at L
    have bits_ : (H.X.space (sm t.1 (s.base k t.1 + GatedDelta.spot a' e' y'))).bits = 8 := by rw [(Scene.space_sm H _ _).1]; rfl
    refine ⟨_,S.timed _ (mem_shared.mpr ⟨_,List.mem_of_getElem? hx,rfl⟩),?_⟩
    have time : s.time k t.1 = 10000*(prior k t.1 s.i + s.j) + (5101 + (64*s.u+e')/64) := by
      rw [show (64*s.u+e')/64 = s.u by omega]
      unfold Half.time clock Half.chunk
      have : s.u = 0 ∨ s.u = 1 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    rw [time]
    dsimp only [val]
    rw [hx]
    rw [bits_] at L
    exact L
  obtain ⟨n,hn,-,sl⟩ := Scene.Left.read (K.flow hσ) rd val kept (fun h => by rw [h] at hz; cases hz)
  have hz' := hz
  rw [fp] at hz'
  unfold tileShared at hz'
  rw [List.getElem?_map] at hz'
  obtain ⟨⟨a',e',y'⟩,hx,eq⟩ := Option.map_eq_some_iff.mp hz'
  obtain ⟨h1,h2,h3⟩ := mem_idx.mp (mem_inside.mp (List.mem_of_getElem? hx)).1
  have eq : GatedDelta.spot a' e' y' = GatedDelta.spot a e y := by simp only [sm,Loc.byte.injEq] at eq; omega
  obtain ⟨rfl,rfl,rfl⟩ := spot_inj h2 h3 he' hy eq
  have sl := sl z _ hz
  rw [show (H.X.space (sm t.1 _)).bits = 8 by rw [(Scene.space_sm H _ _).1]; rfl] at sl
  rw [hn]
  unfold Val.part
  change some (bits n (8*z) 8) = _
  rw [sl]
  dsimp only [val]
  rw [hx]
  change some (bits _ (8*y') 8) = _
  unfold bits
  rw [pow_mul]
  rfl

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.sent_value
