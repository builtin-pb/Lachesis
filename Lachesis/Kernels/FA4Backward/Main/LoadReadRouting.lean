import Kernels.FA4Backward.Main.LoadReadHolding
import Kernels.FA4Backward.Main.LoadReadInput
import Kernels.FA4Backward.Main.ComputeValueSegments

/-! # Identifying the shared pages of an operand

The location test filters the accumulator inputs, packed TMEM
operands, distinguishing the exchanged dS operand of dQ. The two stages of
the narrow Q and dO planes use the quotient of the term index. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open FA4Causal (spot spot2)

def Routed (D : Setup S) (t : S.Thread) (k : Nat) (ls : List Place) (op : AsyncOperand) :=
  ∀ ⦃c p⦄, (some 1,sm c p) ∈ ls →
    (∃ a i j h rows g, c = block t+h ∧ h < 2 ∧ i < work D t ∧ j < 2 ∧
      Contains a j p ∧ Lease D t a i k ∧ op = .src ∧ ls = sharedFp t h rows g) ∨
    ∃ i q n h, i < work D t ∧ q < 2 ∧ n < 8 ∧ h < 2 ∧
      k = Issuer.dqAt D t i q n ∧ op = .src ∧
      ls = sharedFp t h 64 (fun l z y => 181248 + spot (128*q+16*n+z) l y)

theorem route (access : Lease D t a i k)
    (hi : i < work D t) (hj : j < 2) (hh : h < 2)
    {rows : Nat} {g : Nat → Nat → Nat → Nat}
    (span : ∀ l < rows, ∀ z < 16, ∀ y < 2, Contains a j (g l z y)) :
    Routed D t k (sharedFp t h rows g) .src := by
  intro c p hit
  obtain ⟨l,hl,w,hw,d,hd,eq⟩ := mem_sharedFp.mp hit
  simp [sm_eq] at eq
  exact .inl ⟨a,i,j,h,rows,g,by omega,hh,hi,hj,by
    rw [show p = g l w d by omega]; exact span _ hl _ hw _ hd,access,rfl,rfl⟩

def Routes (D : Setup S) (t : S.Thread) (k : Nat) (g : Product t) : Prop :=
  ∀ ⦃r⦄, r < 2 → ∀ ⦃ls op⦄, (ls,op) ∈ g.inputs r → Routed D t k ls op

theorem Routes.both {g : Product t}
    (row : ∀ h < 2, Routed D t k (g.rows h) (if g.x.aTmem then .tmem else .src))
    (col : ∀ h < 2, Routed D t k (g.cols h) .src) : Routes D t k g := by
  intro r hr ls op mem
  rw [Product.inputs] at mem
  simp only [List.mem_cons,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|acc
  · exact row r hr
  · exact col 0 (by decide)
  · exact col 1 (by decide)
  split at acc
  · obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp acc)
    intro c p hit; exact (not_out hit).elim
  cases acc

theorem Routed.left (o : Nat) (start : a.start (n/4) = o + 16384*(n/4))
    (width : 128*a.rows = 16384)
    (access : Lease D t a i k) (hi : i < work D t) (hn : n < 8) (hh : h < 2) :
    Routed D t k (sharedFp t h 128 fun l z y => spot2 o l (16*n+z) y) .src := by
  apply route access hi (show n/4 < 2 by omega) hh
  intro l hl z hz y hy
  have bound := spot_row (r:=l) (c:=(16*n+z)%64) (by omega) hy
  unfold Contains
  rw [start,width,spot2]
  omega

theorem Routed.right (o : Nat) (start : a.start (n/4) = o + 8192*(n/4))
    (width : 128*a.rows = 8192)
    (access : Lease D t a i k) (hi : i < work D t) (hn : n < 8) (hh : h < 2) :
    Routed D t k (sharedFp t h 64 fun l z y =>
      o + 8192*((16*n+z)/64) + spot l ((16*n+z)%64) y) .src := by
  apply route access hi (show n/4 < 2 by omega) hh
  intro l hl z hz y hy
  have bound := spot_row (r:=l) (c:=(16*n+z)%64) (by omega) hy
  unfold Contains
  rw [start,width]
  omega

theorem Routes.kv {acc : Bool} {d o : Nat}
    (start : a.start 0 = o) (width : 128*a.rows = 16384)
    (access : Lease D t a i k) (hi : i < work D t) (hn : n < 8) :
    Routes D t k (.kv t d o n acc) := by
  apply Routes.both
  · intro h _ c p mem
    change (some 1,sm c p) ∈ packedFp t h (d+8*n) at mem
    simp [packedFp,rectangle,sm_eq] at mem
  intro h hh
  change Routed D t k (sharedFp t h 64 fun l z y => o + spot (16*n+z) l y) .src
  apply route access hi (show 0 < 2 by decide) hh
  intro l hl z hz y hy
  have bound := spot_row (r:=16*n+z) hl hy
  unfold Contains
  rw [start,width]
  omega

theorem Routes.dq {acc : Bool} {w : Nat}
    (access : Lease D t .kt i (Issuer.dqAt D t i w n)) (hi : i < work D t) (hn : n < 8) (hw : w < 2) :
    Routes D t (Issuer.dqAt D t i w n) (.dq t w n acc) := by
  apply Routes.both
  · intro h hh c p _
    exact .inr ⟨i,w,n,h,hi,hw,hn,hh,rfl,rfl,rfl⟩
  intro h hh
  change Routed D t (Issuer.dqAt D t i w n) (sharedFp t h 64 fun l z y => 148480 + spot (128*w+16*n+z) l y) .src
  apply route access hi (show 0 < 2 by decide) hh
  intro l hl z hz y hy
  have bound := spot_row (r:=128*w+16*n+z) hl hy
  change 148480 ≤ _ ∧ _ < 148480+32768
  omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Routes.kv
