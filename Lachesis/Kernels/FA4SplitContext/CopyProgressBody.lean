import Kernels.FA4SplitContext.CopyProgressPair

/-! # The complete list of parity tests on the two phases of the ring -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {winner : Fin 32}
  {x β n m pc j h b r d u tx count top i lo hi : Nat}
  {c : FA4SplitContext.Call} {k fk : KLaunch}

theorem more (first : 0<j) (eq : j+count=n) :
    Piece e x β n (β+endAt j) (moreKeys c k fk e winner x b h top count (2*j) i)
      (β+endAt n) := by
  induction count generalizing i j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j
    exact .local_ Peers.nil rfl
  | succ count ih =>
    rw [moreKeys,show 2*j+2=2*(j+1) by omega]
    exact (pair first (by omega)).append (ih (by omega) (by omega))

theorem acquire {a prev : Nat} : Piece e x β n a (acquireAt c x b prev) a := by
  unfold acquireAt
  split <;> apply Piece.local_ <;> first | rfl | simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem body {tile : Nat} (eq : hi-1-lo+1=n) :
    Piece e x β n β (copies e winner c k fk x b tile h 4294967295 lo hi) (β+endAt n) := by
  have pos : 0<n := by omega
  rw [copies]
  have again := more (c:=c) (e:=e) (x:=x) (β:=β) (k:=k) (fk:=fk) (b:=b) (h:=h)
    (winner:=winner) (j:=1) (top:=hi-2) (count:=hi-1-lo) (i:=0) (by omega) (by omega : 1+(hi-1-lo)=n)
  change Piece e x β n (β+15) _ _ at again
  refine (((((((((charge (j:=0) (by omega) (by decide)).append (key (by decide))).append
    (qcharge (u:=0) (by decide) (by decide))).append (query (by decide))).append
    (qcharge (u:=1) (by decide) (by decide))).append (query (by decide))).append
    acquire).append (charge (j:=1) (by omega) (by decide))).append
    (value (by decide))).append again

theorem last :
    Piece e x β n (β+endAt n) (Loader.finish c e winner x (2*n)) (β+endAt n+2) := by
  let a := β+endAt n
  let stop := [read4 1304 (shared x 2384 4) (shared x 2388 4) (shared x 2392 4)
    (shared x 2396 4) 0 0 c.batch 0, release 1306 (shared x 2376 8)]
  have first : Piece e x β n a stop a := .local_ (by simp [stop]) rfl
  have second : Piece e x β n a
      (byWinner e winner 1309 (release 1313 (shared x 264 8))) (a+1) := by
    apply Piece.local_ <;> unfold byWinner <;> split <;> first | rfl | simp
  have back : Piece e x β n (a+1) (rearm e (shared x) winner) (a+2) := by
    apply Piece.local_ <;> unfold rearm <;> split <;> first | rfl | simp
  have tail : Piece e x β n (a+1) (drain e (shared x) winner (2*n) 0) (a+2) := by
    apply Piece.wait (.drain (k:=2*n) le_rfl (by omega))
    apply Piece.wait (.drain (k:=2*n+1) (by omega) (by omega))
    apply Piece.wait (.drain (k:=2*n+2) (by omega) (by omega))
    apply Piece.wait (.drain (k:=2*n+3) (by omega) (by omega))
    apply Piece.wait (.finish (o:=24) (by decide) (by omega))
    apply Piece.wait (.finish (o:=8) (by decide) (by omega))
    exact back
  exact .wait (.finish (o:=2368) (by decide) le_rfl)
    (first.append (.wait (.finish (o:=256) (by decide) le_rfl) (second.append tail)))

end Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece.body
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece.last
