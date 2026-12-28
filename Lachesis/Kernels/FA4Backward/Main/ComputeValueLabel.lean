import Kernels.FA4Backward.Main.ComputeValueWhere
import Kernels.FA4Backward.Main.ComputeValueProduct

/-! # Tensor-cell labels with precise addresses, directions and ordinals -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Load Pulse

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {p : Product t} {c r d i n k : Nat} {slot : Option Nat} {pos : S.Thread → Nat → Nat}

inductive Kind (D : Setup S) (t : S.Thread) : Nat → Product t → Option Nat → Prop where
  | score {s i : Nat} (hs : s < work D t) (hi : i < 8) :
      Kind D t (Issuer.scoreAt s i) (.score t 17408 1024 0 i) none
  | gv {s i : Nat} (hs : s < work D t) (hi : i < 8) :
      Kind D t (Issuer.gvAt s i) (.score t 50176 115712 256 i) none
  | key {s i : Nat} (hs : s < work D t) (hi : i < 8) :
      Kind D t (Issuer.dkAt D t s i) (.kv t 256 99328 i (if i=0 then s != 0 else true))
        (some (256+8*i))
  | value {s i : Nat} (hs : s < work D t) (hi : i < 8) :
      Kind D t (Issuer.dvAt s i) (.kv t 0 82944 i (if i=0 then s != 0 else true))
        (some (0+8*i))
  | query {s q i : Nat} (hs : s < work D t) (hq : q < 2) (hi : i < 8) :
      Kind D t (Issuer.dqAt D t s q i) (.dq t q i (if i=0 then q != 0 else true)) none

theorem Kind.facts (a : Kind D t k p slot) (h : Active D t) (even : block t%2=0)
    (el : lane t = leader D t) :
    p.Ready ∧ Packed p slot ∧ (Issuer.products D t)[k]? = some (.mma p) := by
  cases a with
  | score hs hi => exact ⟨Product.ready_score h even (.inl rfl) (.inl rfl) (.inl rfl) hi,
      packed_score,Issuer.score_at el hs hi⟩
  | gv hs hi => exact ⟨Product.ready_score h even (.inr rfl) (.inr rfl) (.inr rfl) hi,
      packed_score,Issuer.gv_at el hs hi⟩
  | key hs hi => exact ⟨Product.ready_kv h even (.inr rfl) (.inr rfl) hi _,
      packed_kv,Issuer.dk_at el hs hi⟩
  | value hs hi => exact ⟨Product.ready_kv h even (.inl rfl) (.inl rfl) hi _,
      packed_kv,Issuer.dv_at el hs hi⟩
  | query hs hq hi => exact ⟨Product.ready_dq h even hq hi _,packed_query,
      Issuer.dq_at el hs hq hi⟩

theorem issued (ht : Active D t) (el : lane t = leader D t)
    (hit : (Issuer.products D t)[k]? = some (.mma p)) :
    ∃ q slot, Kind D t k q slot := by
  have key : Issuer.mark t p.x.d (.mma p) = true := by rw [Issuer.mark_mma]; simp
  have atK := Issuer.destination ht el hit key
  generalize p.x.d = x at atK
  cases atK with
  | score hs hi => exact ⟨_,_,.score hs hi⟩
  | gv hs hi => exact ⟨_,_,.gv hs hi⟩
  | key hs hi => exact ⟨_,_,.key hs hi⟩
  | value hs hi => exact ⟨_,_,.value hs hi⟩
  | query hs hq hi => exact ⟨_,_,.query hs hq hi⟩

inductive Label (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (e : H.E) (t : S.Thread) (c r d : Nat) : Nat → AsyncOp → Prop where
  | multiply {k : Nat} {slot : Option Nat} {p : Product t} {u : Told} {v : Pick}
      (role : warp t=12) (even : block t%2=0) (el : lane t = leader D t)
      (kind : Kind D t k p slot)
      (hr : (H.runs t)[pos t (Issuer.site D t k)]? = some (p.record u v))
      (owner : ∃ j < 2, block t+j = c) (row : r < 128)
      (act : Component H e p.x slot d) :
      Label D H pos e t c r d (Issuer.site D t k) p.x.issue
  | read {i x g : Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hi : i < work D t) (hx : x < 2) (hg : g < 2)
      (owner : block t=c) (row : tid t%128 = r)
      (lo : Compute.readCol t x g ≤ d) (up : d < Compute.readCol t x g+32)
      (rd : H.X.Reads e) : Label D H pos e t c r d (readAt D t i x g) .tcLd
  | store {i x g pc m : Nat} {u : Told} {ws : List Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hi : i < work D t) (hx : x < 2) (hg : g < 2)
      (owner : block t=c) (row : tid t%128 = r)
      (lo : Compute.writeCol t x g ≤ d) (up : d < Compute.writeCol t x g+16)
      (wr : H.X.Writes e)
      (hr : (H.runs t)[pos t (writeAt D t i x g)]? =
        some (Reduce.tcWrite t m pc (Compute.writeCol t x g) u ws)) :
      Label D H pos e t c r d (writeAt D t i x g) .tcSt
  | final {s : Nat} {x : Grad} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hx : x = .k ∨ x = .v) (hs : s < 2) (owner : block t=c) (row : tid t%128 = r)
      (lo : Final.column t x s ≤ d) (up : d < Final.column t x s + 32)
      (rd : H.X.Reads e) :
      Label D H pos e t c r d ((statBook D t).baseAt (work D t)+Final.atBurst D t x s) .tcLd
  | query {i k : Nat} (hw : warp t < 4) (hi : i < work D t) (hk : k < 2)
      (owner : block t=c) (row : tid t%128 = r) (lo : 64+32*k ≤ d) (up : d < 64+32*k+32)
      (rd : H.X.Reads e) :
      Label D H pos e t c r d ((reduceBook D t).baseAt i+2+k) .tcLd

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.issued
