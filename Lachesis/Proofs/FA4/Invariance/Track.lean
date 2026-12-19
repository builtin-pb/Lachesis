import Proofs.FA4.Invariance.Soft
import Proofs.FA4.Invariance.Carry

/-!
# A row on its own execution tape

Keep the logical query, head and batch fixed. The schedule, warp and
physical block remain private to each side of the comparison. Moving to
the predecessor exposes the links already proved for the online stream.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Softmax (single)

structure Track (d : KDecoded) (φ : Nat → List Nat → Nat) {ℓ : KLaunch} {E : Type}
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (i h b : Nat) where
  runs : Thread ℓ → List (StepOut Loc)
  f : Profile ℓ runs
  t : Thread ℓ
  x : ThreadTape d runs t
  rows : List Cut.Row
  B : Matrix.Block ℓ t.1
  s : Row
  H : History d f G
  hv : TileInputs ℓ d
  page : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows
  fixed : FixedApprox φ x
  inv : Invariant B f G x s
  hi : 256*query ℓ (work ℓ t.1 B.tile) + 128*B.g + t.2.val%128 = i
  hh : head ℓ (work ℓ t.1 B.tile) = h
  hb : batch ℓ (work ℓ t.1 B.tile) = b
  budget : ∀ j < seqK ℓ,
    scale ℓ * size f16 0 ℓ d i j (head ℓ (work ℓ t.1 B.tile)) (batch ℓ (work ℓ t.1 B.tile)) ≤ 2^10

namespace Track

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {φ : Nat → List Nat → Nat} {i h b e k w : Nat}

abbrev written (a : Track d φ G i h b) (e w : Nat) : Prop :=
  AccWord a.f G a.B true 7 (a.t.2.val%128) e w

theorem width (a : Track d φ G i h b) (hw : a.written e w) : w < 2^32 := by
  obtain ⟨_,_,v,-,-,-,-,hv⟩ := hw
  cases h : G.wv v <;> simp only [h,Val.part,Option.some.injEq] at hv
  all_goals first | contradiction | rw [← hv]; exact Nat.mod_lt _ (by decide : 0 < 2^32)

theorem before (a : Track d φ G i h b) (hz : a.B.z ≠ 0) :
    ∃ r : Track d φ G i h b, r.B.z+1 = a.B.z ∧ a.s.old = r.s.m ∧ a.s.prev = r.s.sum ∧
      ∀ e < 128, ∀ w, r.written e w →
        (a.s.factor = 0x3f800000 ∧ a.s.O e = w) ∨ (single .mul).gives [w,a.s.factor] (a.s.O e) := by
  obtain ⟨B,hB,s,he,inv⟩ := a.inv.previous a.H a.hv a.page hz
  have hnext : Invariant (B.next hB) a.f G a.x a.s := he.symm ▸ a.inv
  have htile := congrArg Matrix.Block.tile he
  have hg := congrArg Matrix.Block.g he
  have hz' := congrArg Matrix.Block.z he
  change B.tile = a.B.tile at htile
  change B.g = a.B.g at hg
  let r : Track d φ G i h b :=
    { a with
      B := B, s := s, inv := inv, hi := by rw [hg,htile,a.hi], hh := by rw [htile,a.hh],
      hb := by rw [htile,a.hb], budget := by rw [htile]; exact a.budget }
  obtain ⟨ho,hp⟩ := inv.next hB hnext a.H a.page
  obtain ⟨hf,hu,-⟩ := a.inv.centered a.H a.hv a.page rfl a.hi le_rfl a.budget
  exact ⟨r,hz',ho,hp,fun _ hc _ hw =>
    inv.rescale hB hnext a.H hf hu.le hc hw⟩

theorem prior (a : Track d φ G i h b) (hz : a.B.z ≠ 0) :
    a.s.old < 2^32 ∧ (f32.ex false a.s.old).fin = true ∧ |val f32 a.s.old| ≤ 8*2^36 := by
  obtain ⟨r,-,ho,-⟩ := a.before hz
  obtain ⟨hw,hf,hm,-⟩ := r.inv.reference r.H r.hv r.page rfl r.hi r.budget
  rw [ho]
  exact ⟨hw,hf,hm⟩

def X (a : Track d φ G i h b) := Softmax.score ℓ (a.B.z == 0) a.s.S

theorem mask (a : Track d φ G i h b) :
    Softmax.Mask (seqK ℓ) (128*(keys ℓ-1-a.B.z)) a.s.S a.X :=
  Softmax.TileMask a.hv.toTileShape a.B _

theorem score (a : Track d φ G i h b) (hk : k < 128) :
    Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      (fun j => word16 ℓ d 5 [j,i,h,b])
      (fun j => word16 ℓ d 6 [j,128*(keys ℓ-1-a.B.z)+k,h,b]) 0 8 = some (a.s.S k) := by
  have h := (a.inv.scores.dot k hk).1
  unfold scoreBits inputWord inputRow at h
  simp only [a.hi,a.hh,a.hb] at h
  exact h

theorem group (a : Track d φ G i h b) : a.B.g = i%256/128 := by
  have := a.hi
  have := a.B.hg
  omega

open Softmax

theorem branch (a : Track d φ G i h b) :
    ∃ u, Peak (a.B.z == 0) a.s.old a.X u ∧ (f32.ex false u).fin = true ∧
      if a.B.z = 0 then a.s.m = u ∧ a.s.factor = 0x3f800000
      else ∃ diff delta, (single .sub).gives [a.s.old,u] diff ∧
        (f32.ex false diff).fin = true ∧ (single .mul).gives [arg ℓ 9 0 4,diff] delta ∧
        a.s.m = Softmax.select delta a.s.old u ∧
        a.s.factor = Softmax.select delta 0x3f800000 (φ (factorPC d) [delta]) := by
  obtain ⟨n,_,v,soft⟩ := a.inv.softmax
  by_cases hz : a.B.z = 0
  · have h := soft.center
    rw [Center,show (a.B.z == 0) = true by simp [hz]] at h
    obtain ⟨u,_,_,hp,hs,-⟩ := h
    simp only [↓reduceIte] at hs
    have hf := (a.inv.maximum a.H a.hv a.page).1.2
    rw [hs.2.1] at hf
    refine ⟨u,?_,hf,?_⟩
    · simp only [X,hz,beq_self_eq_true]; exact hp
    · rw [ite_eq_left hz]
      exact ⟨hs.2.1,hs.2.2.1⟩
  · have hd := a.H.book.input.decode
    have setup := v.setup (Cut.checked hd) a.H.book.input a.page a.inv.lane a.hv.keys a.hv.keyCount
    have src := v.sources setup (a.inv.scores.inputs a.H) (a.B.z == 0)
    have seg := v.path
    have pc := soft_pc v a.page
    have hreg := soft.register
    have pe : (a.B.z == 0) = false := by simp [hz]
    rw [pe] at src seg pc hreg
    obtain ⟨u,diff,delta,hp,hs,hm,hcur,hfac⟩ := decision hd a.fixed seg pc src hreg
    have peak : Peak (a.B.z == 0) a.s.old a.X u := by unfold X; rwa [pe]
    have act := Softmax.active a.hv.toTileShape a.B
    obtain ⟨ho,hf,hr⟩ := a.prior hz
    obtain ⟨where',-,-,san⟩ := peak.maximum a.mask act (fun _ => a.inv.scores.words)
      (fun _ => ⟨ho,.inl hf⟩)
    have upper : (f32.ex false u).fin = true ∧ |val f32 u| ≤ 8*2^36 := by
      rcases where' with ⟨_,rfl⟩|⟨k,hk,_,rfl⟩
      · exact ⟨hf,hr⟩
      exact (a.inv.scores.dot k hk).2
    rw [san] at hs
    have hbound : |val f32 a.s.old - val f32 u| ≤ 2^120 :=
      (abs_sub _ _).trans (by linarith only [hr,upper.2])
    have hdiff := (Float.f32_sub hs hf upper.1 hbound).1
    refine ⟨u,peak,upper.1,?_⟩
    rw [ite_eq_right hz]
    exact ⟨diff,delta,hs,hdiff,hm,hcur,hfac⟩

theorem bias (a : Track d φ G i h b) :
    ∃ v, (single .mul).gives [arg ℓ 9 0 4,a.s.m] v ∧ (single .sub).gives [0,v] a.s.offset ∧
      (f32.ex false a.s.offset).fin = true := by
  obtain ⟨_,_,-,soft⟩ := a.inv.softmax
  obtain ⟨-,-,-,v,hv,hn⟩ := soft.center.saved a.mask (Softmax.active a.hv.toTileShape a.B)
    (fun _ => a.inv.scores.words) (fun hz => ⟨(a.prior hz).1,(a.prior hz).2.1⟩)
  obtain ⟨-,-,-,-,-,hf,-⟩ := a.inv.centered a.H a.hv a.page rfl a.hi le_rfl a.budget
  exact ⟨v,hv,hn,hf⟩

#print axioms branch
#print axioms before

end Track

end Lachesis.FA4.Out.Exact
