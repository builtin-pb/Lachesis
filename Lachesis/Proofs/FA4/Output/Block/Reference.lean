import Proofs.FA4.Output.Block.Exponent
import Proofs.FA4.Output.Block.Score
import Proofs.FA4.Output.Row.Block

/-!
# The saved reference in the static stream

Use the earlier visit of the same softmax tape to identify the previous
maximum and to bound the correction used in the retention example.
The last two estimates apply to the scores before normalization.
They bound the gap to any earlier score and the error of each
unconverted probability relative to the saved word.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile k w : Nat} {a b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ : ℝ}

theorem Invariant.previous (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows) (hz : b.z ≠ 0) :
    ∃ (a : Block ℓ c) (ha : a.z+1 < keys ℓ) (s' : Row),
      a.next ha = b ∧ Invariant a f G x s' := by
  let a : Block ℓ c := {b with z := b.z-1, hz := by have := b.hz; omega}
  have ha : a.z+1 < keys ℓ := by dsimp only [a]; have := b.hz; omega
  have hb : a.next ha = b := by simp [Block.next,a,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
  obtain ⟨s',h'⟩ := H.invariant hv hp (show Matrix.Soft a t from ⟨h.lane.cta,h.lane.group⟩)
  exact ⟨a,ha,s',hb,h'⟩

theorem Invariant.centered (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size f16 0 ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ) :
    let r := scale ℓ*val f32 s.m
    (f32.ex false s.factor).fin = true ∧
    Online.Move (r - (if b.z = 0 then r else scale ℓ*val f32 s.old)) (val f32 s.factor) ∧
    (∀ k < 128, 128*(keys ℓ-1-b.z)+k < seqK ℓ → scale ℓ*val f32 (s.S k)-r ≤ 8.0001) ∧
    |r| ≤ κ ∧ s.offset < 2^32 ∧ (f32.ex false s.offset).fin = true ∧
      |val f32 s.offset+r| ≤ κ/2^24+1/2^150 := by
  obtain ⟨_,_,-,soft⟩ := h.softmax
  have ho (hz : b.z ≠ 0) : s.old < 2^32 ∧ (f32.ex false s.old).fin = true ∧
      |val f32 s.old| ≤ 8*2^36 ∧ |scale ℓ*val f32 s.old| ≤ 2^10 := by
    obtain ⟨a,ha,s',rfl,h'⟩ := h.previous H hv hp hz
    obtain ⟨hw,hf,hm,hr,-⟩ := h'.reference H hv hp ht hi hκ
    rw [(h'.next ha h H hp).1]
    exact ⟨hw,hf,hm,hr.trans hu⟩
  obtain ⟨-,hf,-,hr,-⟩ := h.reference H hv hp ht hi hκ
  have he k (hk : k < 128) := hv.scaled_score ht hi hκ (h.scores.dot k hk).1
  obtain ⟨ha,hg,hx⟩ := soft.center.move (Softmax.TileMask hv.toTileShape b _) (Softmax.active hv.toTileShape b) hv.scale
    (fun k hk => ⟨(h.scores.words hk).1,(h.scores.dot k hk).2⟩)
    (fun k hk hl => (he k hk hl).1.trans hu) ho
  obtain ⟨-,-,-,_,h₁,h₂⟩ := soft.center.saved (Softmax.TileMask hv.toTileShape b _)
    (Softmax.active hv.toTileShape b) (fun _ => h.scores.words) (fun hz => ⟨(ho hz).1,(ho hz).2.1⟩)
  have hn := Softmax.bias_error hv.scale h₁ h₂ hf hr hu
  exact ⟨ha,hg,hx,hr,hn⟩

#print axioms Invariant.centered

namespace Invariant

variable (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
  (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
  (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
  (hu : κ ≤ 2^10)
  (hκ : ∀ j < seqK ℓ, scale ℓ*size f16 0 ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)

include h H hv hp ht hi hu hκ

theorem gap (ha : a.tile = b.tile) (hg : a.g = b.g) (hz : a.z ≤ b.z)
    (hk : k < 128) (hj : 128*(keys ℓ-1-a.z)+k < seqK ℓ)
    (hw : scoreBits d a (t.2.val%128) k 8 = some w) :
    scale ℓ * val f32 w - scale ℓ * val f32 s.m ≤ 8.0001 := by
  induction he : b.z using Nat.strong_induction_on generalizing b s with
  | ind z ih =>
    obtain ⟨-,move,hl,-⟩ := h.centered H hv hp ht hi hu hκ
    rcases hz.lt_or_eq with hz|hz
    · have hn : b.z ≠ 0 := by omega
      rw [ite_eq_right hn] at move
      have hd := (Online.Transport.one.prepend move).dist
      rw [add_zero] at hd
      obtain ⟨b',ha',s',rfl,h'⟩ := h.previous H hv hp hn
      rw [(h'.next ha' h H hp).1] at hd
      have hu' : b'.z < z := by rw [← he]; exact Nat.lt_succ_self _
      have hb' : a.z ≤ b'.z := Nat.le_of_lt_succ hz
      have hprev := ih b'.z hu' h' ht hi ha hg hb' rfl
      linarith only [hprev,hd]
    · obtain rfl := Block.phase_inj hg (by simp only [Block.phase,ha,hz])
      rw [Option.some.inj (hw.symm.trans (h.scores.dot k hk).1)]
      exact hl k hk hj

theorem p32_error (hk : k < 128) (hj : 128*(keys ℓ-1-b.z)+k < seqK ℓ) :
    let w := (2:ℝ)^(scale ℓ * (val f32 (s.S k)-val f32 s.m))
    (f32.ex false (s.P32 k)).fin = true ∧ 0 ≤ val f32 (s.P32 k) ∧
      |val f32 (s.P32 k)-w| ≤ (0.000106+0.0000035*κ)*w + 1/2^50 := by
  obtain ⟨_,_,-,soft⟩ := h.softmax
  obtain ⟨-,-,hg,hr,hn⟩ := h.centered H hv hp ht hi hu hκ
  have he := hv.scaled_score ht hi hκ (h.scores.dot k hk).1 hj
  have hκ' := hv.budget hκ
  obtain ⟨hf,hp,-,hx⟩ := Softmax.probability (P := s.P32)
    (s := scale ℓ * val f32 (s.S k)) (Nat.mod_lt _ (by decide : 0 < 256^4)) hv.scale
    (Softmax.TileMask hv.toTileShape b _) (fun j hj => (soft.p32 j hj).1)
    (fun _ => h.scores.words) hn hκ' hu hr hk
    (fun _ => ⟨he.1,by change |scale ℓ * val f32 (s.S k) - scale ℓ * val f32 (s.S k)| ≤ _; rw [sub_self,abs_zero]; positivity,hg k hk hj⟩)
  rw [ite_eq_left hj] at hx
  obtain ⟨x,hx,hs,hp'⟩ := hx
  refine ⟨hf,hp,?_⟩
  simpa only [one_mul,sub_zero,mul_sub] using Online.Transport.one.weight hκ' hu hx hs hp'

#print axioms gap
#print axioms p32_error

end Invariant
end Lachesis.FA4.Out
