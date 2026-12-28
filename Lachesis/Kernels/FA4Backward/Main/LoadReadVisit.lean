import Kernels.FA4Backward.Main.LoadReadStatOrder
import Kernels.FA4Backward.Main.LoadReadHeld
import Kernels.FA4Backward.Main.LoadReadCovered
import Kernels.FA4Backward.Main.LoadReadRecycle

/-! # The six accesses to the loader's address ranges

An address in V or K changes purpose during the epilogue. Both
uses and both writes belong to one census, so the change itself
is subject to the same overlap test as an ordinary reuse.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


inductive Visit (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c p : Nat) (x : H.E) : Prop where
  | tile {t : S.Thread} {a : Tile.Plane} {i j : Nat} (w : Writer D H pos t a i j x)
  | operand {t : S.Thread} {a : Tile.Plane} {i j k h : Nat}
      (b : Holding D H pos t a i j k h c p x)
  | store {t : S.Thread} {d : Grad} {s k : Nat} (w : Spill D H pos t d s k x)
  | bulk {t : S.Thread} {d : Grad} {s : Nat} (r : Transfer D H pos t d s x)
  | fill {t : S.Thread} {z : Feed} {i : Nat} (w : StatFill D H pos t z i x)
  | use {t : S.Thread} {z : Feed} {i : Nat} (r : StatUse D H pos t z i x)

theorem Site.visit {a : Act} (site : Site D t j a)
    (all : S.prog.Executes H.runs H.X) (ht : Active D t)
    (hr : (H.runs t)[pos t j]? = some r) (form : shape t a m r)
    (here : AtIssue H t (pos t j) x) (hp : TileByte p ∨ 214016 ≤ p)
    (hit : H.X.In x (some 1,sm c p)) : Visit D H pos c p x := by
  cases site with
  | loader tag =>
    have lo : 1024 ≤ p := by unfold TileByte at hp; omega
    rcases tag.data (pos:=pos) all lo hr form here hit with ⟨_,_,_,w⟩|⟨_,_,w⟩
    · exact .tile w
    exact .fill w
  | mma hw even elect get =>
    obtain ⟨_,_,_,_,b⟩ := held (pos:=pos) ⟨ht,even,hw,elect⟩ get form hr here hp hit
    exact .operand b
  | statistic hw hi get =>
    obtain ⟨_,q⟩ := use_of_stat (pos:=pos) ht hw hi get form hr here hp hit
    exact .use q
  | store hw get =>
    obtain ⟨_,_,_,w⟩ := spill_of_store (pos:=pos) ht hw get hr form here
    exact .store w
  | reduce hw get =>
    obtain ⟨_,_,w⟩ := transfer (pos:=pos) ht hw get form hr here hit
    exact .bulk w

theorem Traffic.classify (traffic : Traffic D H pos) (path : Evidence D H pos)
    (hp : TileByte p ∨ StatsByte p)
    (ni : ¬ H.X.IsInit x) (mem : H.X.IsMemOp x) (hit : H.X.In x (some 1,sm c p)) :
    Visit D H pos c p x := by
  obtain ⟨t,j,a,m,r,ht,site,hr,form,here⟩ := traffic hp ni mem hit
  exact site.visit path.runs ht hr form here (hp.imp_right (fun b => b.1)) hit

theorem tile_only (a : TileByte p) (b : StatsByte p) : False := by
  unfold TileByte at a
  unfold StatsByte at b
  omega

theorem Spill.writes {d : Grad} (w : Spill D H pos t d i k x) :
    H.X.Writes x := by
  obtain ⟨_,_,_,ev⟩ := w.event
  rw [Writes,acc?,ev]
  rfl

theorem Visit.writer (site : Visit D H pos c p x) (wr : H.X.Writes x) :
    (∃ t a i j, Writer D H pos t a i j x) ∨
    (∃ t d s k, Spill D H pos t d s k x) ∨
    (∃ t z i, StatFill D H pos t z i x) := by
  cases site with
  | tile w => exact .inl ⟨_,_,_,_,w⟩
  | store w => exact .inr (.inl ⟨_,_,_,_,w⟩)
  | fill w => exact .inr (.inr ⟨_,_,_,w⟩)
  | bulk r =>
    obtain ⟨_,_,_,ev⟩ := r.event
    simp [Writes,acc?,ev,Op.writes] at wr
  | operand b =>
    obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := b.read
    simp [Writes,acc?,ev,Op.writes] at wr
  | use r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := r.read
    simp [Writes,acc?,ev,Op.writes] at wr

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Traffic.classify
#print axioms Lachesis.Backward.Main.Load.Visit.writer
