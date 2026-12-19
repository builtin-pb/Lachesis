import Proofs.FA4.Invariance.Compare
import Proofs.FA4.Invariance.Drain
import Proofs.FA4.Invariance.Statistic

/-!
# From the compared accumulator to final memory

The safety and accuracy proof supplies actual storage and unique final
words. Follow the two stores again on the tapes carrying the assumed
approximation choices, at the logical row selected by coverage.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)
open Softmax (single convert)

/-- O and LSE have exactly these final bit patterns at this coordinate.
The byte lists come from the launch's own addresses. -/
def FinalWords (d : KDecoded) {ℓ : KLaunch} {E : Type}
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (i e h b o l : Nat) : Prop :=
  ∃ os ls, oBytes ℓ d i e h b = some os ∧ bytesAt ℓ (lseAt ℓ i h b) 4 = some ls ∧
    (∀ w, Ends G os w ↔ w = o) ∧ (∀ w, Ends G ls w ↔ w = l)

namespace Exact

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {φ : Nat → List Nat → Nat} {i e h b : Nat}

theorem last (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : Shape ℓ d) (hv : Values f16 ℓ d) (hx : RunsWith φ ℓ d G) (ha : G.Admitted)
    (hi : i < seqQ ℓ) (hh : h < heads ℓ) (hb : b < batches ℓ)
    (hk : ∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d i j h b ≤ 2^10) :
    ∃ a : Track d φ G i h b, a.B.z+1 = keys ℓ ∧
      ∀ u, ∃ (x : ThreadTape d a.runs u) (rs : List Cut.Row),
        Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) a.f x rs ∧ FixedApprox φ x := by
  obtain ⟨runs,f,H,pages⟩ := hx.history hd hc ha
  obtain ⟨tile,ht,r,hr,hrow,hhead,hbatch⟩ := hs.row hc hi hh hb
  let t : Thread ℓ := (⟨tile%ℓ.grid.1,by rw [hc.grid_size]; exact Nat.mod_lt _ hc.admits.x_pos.1⟩,
    ⟨r,by rw [H.matrix.threads]; omega⟩)
  let p := tile/ℓ.grid.1
  have hw : work ℓ t.1 p = tile := Nat.mod_add_div tile ℓ.grid.1
  have hp := hc.work_lt.mp (hw.symm ▸ ht : work ℓ t.1 p < tiles ℓ)
  have hz := hs.toTileShape.counts.1
  let B : Matrix.Block ℓ t.1 := ⟨p,keys ℓ-1,r/128,hp,by omega,by omega⟩
  obtain ⟨x,rs,page,fixed⟩ := pages t
  have inputs : TileInputs ℓ d := ⟨hv,hs.toTileShape⟩
  obtain ⟨s,inv⟩ := H.invariant inputs page (show Matrix.Soft B t from ⟨rfl,rfl⟩)
  have hB : work ℓ t.1 B.tile = tile := hw
  refine ⟨⟨runs,f,t,x,rs,B,s,H,inputs,page,fixed,inv,?_,hB ▸ hhead,hB ▸ hbatch,?_⟩,
    Nat.sub_add_cancel hz,pages⟩
  · rw [hB]; dsimp only [B,t]; omega
  · rwa [hB,hhead,hbatch]

theorem output (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : Shape ℓ d) (hv : Values f16 ℓ d) (hx : RunsWith φ ℓ d G) (ha : G.Admitted)
    (hi : i < seqQ ℓ) (he : e < 128) (hh : h < heads ℓ) (hb : b < batches ℓ)
    (hk : ∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d i j h b ≤ 2^10) :
    ∃ a : Track d φ G i h b, a.B.z+1 = keys ℓ ∧
      ∃ o < 2^16, ∃ l < 2^32, FinalWords d G i e h b o l ∧ (f32.ex false l).fin = true ∧
      (∃ y, (single .fma).gives [arg ℓ 9 0 4,a.s.m,
        φ (Log.first+Statistic.index d a.B.g) [a.s.sum]] y ∧
        (single .mul).gives [y,0x3f317218] l) ∧
      ∀ w, a.written e w → (f32.ex false w).fin = true → |val f32 w| ≤ 2^45 →
        ∃ z hi lo, convert.gives [hi,lo] z ∧ o = bits z (16*(e%2)) 16 ∧
          (single .mul).gives [w,φ (Normalize.start a.B.g+Drain.index d a.B.g) [a.s.sum]]
            (if e%2 = 0 then lo else hi) ∧ (f32.ex false (if e%2 = 0 then lo else hi)).fin = true := by
  obtain ⟨os,ls,hos,hls,o,ho,l,hl,eo,el,numeric⟩ := Proof.final_words hd hc hs hv hx.complete ha hi he hh hb
  obtain ⟨a,hz,pages⟩ := last hd hc hs hv hx ha hi hh hb hk
  obtain ⟨u,hu,hr⟩ := a.H.matrix.of_cta a.t (256+a.t.2.val%128) (by omega)
  have ht : Matrix.Correction a.t.1 u := ⟨congrArg Fin.val hu,by omega⟩
  have hru : u.2.val%128 = a.t.2.val%128 := by omega
  obtain ⟨y,rs,page,fix⟩ := pages u
  obtain ⟨i₁,i₂,d₁,d₂,addr₁,addr₂,hi₁,hp₁,hl₁,h₁,hi₂,hp₂,hl₂,h₂⟩ :=
    a.inv.statistics_at a.H a.hv a.page hz hu hr page
  obtain ⟨_,_,-,-,-,-,-,hf,hrange⟩ := a.product he
  have hpos : 0 < val f32 a.s.sum := lt_of_lt_of_le (by norm_num) (hrange hz).1
  have hlog := Statistic.statistic a.H ht hz page fix hi₁ hp₁ hl₁ h₁ hi₂ hp₂ hl₂ h₂ hs.signed
    (by rw [hru,← Nat.add_assoc,a.hi]; exact hi)
    (ls:=ls) (by rw [hru,← Nat.add_assoc,a.hi,a.hh,a.hb]; exact hls)
    ((el l).mpr rfl) hf hpos
  have hfin := (numeric _ (2^15) le_rfl hk (fun _ _ => hv.magnitude _)).2.1
  refine ⟨a,hz,o,ho,l,hl,⟨os,ls,hos,hls,eo,el⟩,hfin,hlog,?_⟩
  intro w hw hwf hwb
  unfold Track.written at hw
  rw [← hru] at hw
  obtain ⟨hrcp,ev,z,high,low,hwrite,hv',hmul,hcvt⟩ :=
    Drain.drain a.H ht hz page fix hi₁ hp₁ hl₁ h₁ he hw hf hpos
  obtain ⟨addr,hm,hbytes⟩ := Option.bind_eq_some_iff.mp hos
  have endv := (a.H.ship (b:=a.B) a.hv.toTileShape ht he hwrite hv'
    (by rw [hru,a.hi,a.hh,a.hb]; exact hm) hbytes).2
  exact ⟨z,high,low,hcvt,(endv o).mp ((eo o).mpr rfl),hmul,
    (divide_round hwf hwb hf (hrange hz) hrcp hmul).1⟩

#print axioms output

end Exact

end Lachesis.FA4.Out
