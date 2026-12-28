import Kernels.FA4SplitContext.CopyVisit

/-! # Actions that issue no asynchronous copies -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Strip
open Dispatch (Location)

def NoCopy (x : Entry Location) := ∀ ⦃m r⦄, x.shape m r → r.unit = []
def Quiet (xs : List (Entry Location)) := ∀ x ∈ xs, NoCopy x

namespace NoCopy
variable {e : Env Reg Location} {pc n v j a k : Nat} {x y z w : List Location}

theorem load : NoCopy (read pc x v) := by
  rintro _ _ ⟨_,rfl⟩ <;> rfl

theorem twin : NoCopy (twins pc x y v j) := by
  rintro _ _ ⟨_,_,rfl⟩ <;> rfl

theorem quad : NoCopy (Prepare.read4 pc x y z w v j a k) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩ <;> rfl

theorem wait {odd} : NoCopy (observe pc x odd) := by
  rintro _ _ ⟨_,_,rfl⟩ <;> rfl

theorem arrive : NoCopy (release pc x n) := by
  rintro _ _ ⟨_,rfl⟩ <;> rfl

theorem endStep : NoCopy leave := by
  rintro _ _ rfl <;> rfl

theorem fence {op} : NoCopy (fenceAt pc op) := by
  rintro _ _ rfl <;> rfl

theorem meeting {g} : NoCopy (exchange e pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> rfl

theorem wg {l} : NoCopy (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl

theorem bar : NoCopy (Prepare.barrier e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl


theorem sync : NoCopy (warpSync e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl

theorem waitStart : NoCopy Tile.start := by
  rintro _ _ rfl <;> rfl

theorem init : NoCopy (initFence pc) := by
  rintro _ _ rfl <;> rfl

theorem commit : NoCopy (mark pc (.commitGroup true)) := by
  rintro _ _ rfl <;> rfl

theorem readers : NoCopy (mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl <;> rfl

theorem set {c kl field} : NoCopy (edit pc x c kl j field) := by
  rintro _ _ ⟨_,_,rfl,_⟩; rfl

theorem store {D} : NoCopy (seed pc D j k) := by
  rintro _ _ rfl; rfl

end NoCopy

namespace Quiet
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread} {b x j : Nat}
  {env : Env Reg Location} {win : Fin 32} {xs ys : List (Entry Location)} {y : Entry Location}

theorem nil : Quiet [] := by simp [Quiet]
theorem cons : Quiet (y::xs) ↔ NoCopy y ∧ Quiet xs := by simp [Quiet]
theorem append : Quiet (xs++ys) ↔ Quiet xs ∧ Quiet ys := List.forall_mem_append

attribute [local simp] NoCopy.load NoCopy.twin NoCopy.quad NoCopy.wait NoCopy.arrive NoCopy.endStep
  NoCopy.fence NoCopy.meeting NoCopy.wg NoCopy.bar NoCopy.sync NoCopy.waitStart NoCopy.init
  NoCopy.commit NoCopy.readers NoCopy.set NoCopy.store nil cons append

theorem front : Quiet (opening c p f t) := by
  have first : Quiet (loaderStart c p f t) := by
    unfold loaderStart prepareSlot
    split <;> simp [arguments,prologue,copyMap,inPair]
  refine append.mpr ⟨first,?_⟩
  unfold loader_scan loads fetch requestCount
  dsimp only
  split <;> split <;> simp [rounds]

theorem work : Quiet (working c p f t b) := by
  refine append.mpr ⟨front,?_⟩
  unfold Loader.choices prior
  split <;> simp

theorem changes {ls k prev} : Quiet (changed env win ls c k b prev) := by
  unfold changed
  split
  · exact nil
  unfold group
  split <;> simp [replacements]

theorem closing {B n} : Quiet (drain env B win j n) := by
  unfold drain rearm
  split <;> simp

theorem finish : Quiet (Loader.finish c env win x j) := by
  by_cases win' : win = env.lane <;> simp [Loader.finish,byWinner,win',closing]

theorem idle : Quiet (resting c p f t) := by
  simp [resting,front,closing]

end Quiet
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Quiet.idle
