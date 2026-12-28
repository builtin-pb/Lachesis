import Kernels.FA4SplitContext.MapNoCopy

/-! # A map read in the script occurs at one of the V copies -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Strip
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {kl fk : KLaunch} {S : Launches} {p f : Launched} {t : S.Thread}
  {x b n h j i u pc off sig row col top lo hi pair prev : Nat}
  {env : Env Reg Location} {win : Fin 32} {xs ys : List (Entry Location)} {y : Entry Location}

def Asks (c : FA4SplitContext.Call) (kl : KLaunch) (x : Nat)
    (env : Env Reg Location) (win : Fin 32) (xs : List (Entry Location)) : Prop :=
  ∀ y ∈ xs, ∀ ⦃m r⦄, y.shape m r → ∀ ⦃ls d v rest⦄,
    r.unit = [⟨ls,.read .weak (.feed (.map d)) v⟩::rest] →
    win = env.lane ∧ d = c.base .maps + 128*x ∧ ls = workspace c kl x 0 128 ∧
      1191 ≤ y.pc ∧ y.pc < 1303

namespace Asks
theorem quiet (h : Quiet xs) : Asks c kl x env win xs := by
  intro y hy _ _ shape _ _ _ _ unit
  rw [h _ hy shape] at unit
  cases unit

theorem append (u : Asks c kl x env win xs) (v : Asks c kl x env win ys) :
    Asks c kl x env win (xs++ys) := List.forall_mem_append.mpr ⟨u,v⟩

theorem direct_copy {buf line} :
    Asks c kl x env win (byWinner env win pc (direct line c kl x buf n col row h off sig)) := by
  unfold byWinner
  apply append (xs:=[exchange env pc (fun _ => 0)])
    (quiet (Quiet.cons.mpr ⟨NoCopy.meeting,Quiet.nil⟩))
  split
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    rintro _ _ ⟨_,_,rfl⟩ _ _ _ _ unit
    simp [tileRec] at unit
  exact quiet Quiet.nil

theorem value_copy {line} (lower : 1191 ≤ line) (upper : line < 1303) :
    Asks c kl x env win (byWinner env win pc (indirect line c kl fk x n col row h off sig)) := by
  unfold byWinner
  apply append (xs:=[exchange env pc (fun _ => 0)])
    (quiet (Quiet.cons.mpr ⟨NoCopy.meeting,Quiet.nil⟩))
  split
  next yes =>
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    rintro _ _ ⟨_,_,unit,_,_⟩ _ _ _ _ eq
    cases unit.symm.trans eq
    exact ⟨yes,rfl,rfl,lower,upper⟩
  exact quiet Quiet.nil

theorem key : Asks c kl x env win (keys env win c kl x pc j row h) :=
  direct_copy.append (direct_copy.append direct_copy)

theorem query : Asks c kl x env win (queries env win c kl x pc j row h) :=
  direct_copy.append (direct_copy.append direct_copy)

theorem value (lower : 1191 ≤ pc) (upper : pc+13 < 1303) :
    Asks c kl x env win (values env win c kl x pc fk b j row h) := by
  unfold values
  dsimp only
  refine append (value_copy ?_ ?_) (value_copy ?_ ?_) <;> omega

private theorem tests {B} :
    Asks c kl x env win (beginKV env B win pc j n) ∧
    Asks c kl x env win (beginQ env B win pc j n) := by
  constructor <;> apply quiet <;> by_cases eq : win = env.lane <;>
    simp [beginKV,beginQ,Quiet.cons,Quiet.nil,byWinner,eq,NoCopy.meeting,NoCopy.arrive,NoCopy.wait]

theorem loop : Asks c kl x env win (moreKeys c kl fk env win x b h top n j i) := by
  induction n generalizing i j with
  | zero => exact quiet Quiet.nil
  | succ n ih =>
    rw [moreKeys]
    refine append ?_ ih
    unfold issuePair
    exact append (append (append tests.1 key) tests.1) (value (by decide) (by decide))

theorem move : Asks c kl x env win (segment env win c kl fk x b pair h prev lo hi) := by
  have no : Quiet (acquireAt c x b prev) := by
    unfold acquireAt
    split <;> simp [Quiet.cons,Quiet.nil,NoCopy.fence]
  simp only [segment,copies,List.append_assoc]
  exact tests.1.append (key.append (tests.2.append (query.append (tests.2.append (query.append
    ((quiet no).append (tests.1.append ((value (by decide) (by decide)).append
      (loop.append (quiet Quiet.finish))))))))))

theorem live : Asks c p.ℓ t.2.1.val (S.prog.env t)
    (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)) (active c p f t b) := by
  refine append (quiet Quiet.work) ?_
  unfold loadTile
  dsimp only
  rw [← List.cons_append]
  refine append (quiet ?_) (append (quiet Quiet.changes) move)
  simp [offsets,Quiet.cons,Quiet.nil,NoCopy.load]

end Asks
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Asks.live
