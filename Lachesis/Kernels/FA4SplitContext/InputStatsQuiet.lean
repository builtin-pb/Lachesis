import Kernels.FA4SplitContext.CorrHandshakeOnly
import Kernels.FA4SplitContext.CorrWriterGraph

/-! # Identifying correction reads in the shared arrays -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Corr.Fix
open Corr.Fix.Output (atByte used)
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {k : KLaunch}
  {m pc n u v w q i j b a d : Nat} {buf : Buffer}
  {x y z h : List Location} {e : Env Front.Reg Location} {r : Record}

/-- A read in the statistic or staging area of a block. -/
def Seen (r : Record) (x j : Nat) : Prop :=
  ∃ fp v, Ev.acc ⟨fp,.read .weak .ret v⟩ ∈ r.own.flatten ∧ atByte x j ∈ fp

def Quiet (a : Entry Location) : Prop :=
  ∀ ⦃m r x j⦄, a.shape m r → used j → Seen r x j → False

def Far (ls : List Location) : Prop :=
  ∀ ⦃x j⦄, used j → atByte x j ∉ ls

namespace Far
theorem param : Far (Tile.field t b i n) := by
  intro x j _
  simp [Tile.field,Dispatch.paramBytes,atByte]

theorem arg : Far (Tile.params t b) := by
  intro x j _
  simp [Tile.params,Dispatch.paramBytes,atByte]

theorem header : Far (Tile.words c k buf i) := by
  intro x j _ mem
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hl
  unfold arrayLoc at eq
  cases loc : k.allocLoc 1 (c.base buf + (4*i+d)) with
  | none => rw [loc] at eq; simp [atByte] at eq
  | some l =>
    rw [loc] at eq
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
    simp [atByte] at eq

theorem mail (lo : 2368 ≤ b) (hi : b+4 ≤ 2432) : Far (shared i b 4) := by
  intro x j yes mem
  obtain ⟨d,lt,loc⟩ := W15.shared_byte mem
  simp [atByte] at loc
  unfold used at yes
  omega

end Far

namespace Quiet
theorem load (away : Far x) : Quiet (read pc x v) := by
  rintro _ _ _ _ ⟨_,rfl⟩ yes ⟨fp,u,mem,hit⟩
  simp at mem
  rw [mem.1] at hit
  exact away yes hit

theorem twin (left : Far x) (right : Far y) : Quiet (twins pc x y v w) := by
  rintro _ _ _ _ ⟨_,_,rfl⟩ yes ⟨fp,u,mem,hit⟩
  simp at mem
  rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact left yes hit
  exact right yes hit

theorem quad (a : Far x) (b : Far y) (c : Far z) (d : Far h) :
    Quiet (read4 pc x y z h q n v w) := by
  rintro _ _ _ _ ⟨_,_,_,_,rfl⟩ yes ⟨fp,u,mem,hit⟩
  simp at mem
  rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact a yes hit
  · exact b yes hit
  · exact c yes hit
  exact d yes hit

theorem wait {odd} : Quiet (observe pc x odd) := by
  rintro _ _ _ _ ⟨_,_,rfl⟩ _ ⟨_,_,mem,_⟩; simp at mem

theorem endStep : Quiet leave := by
  rintro _ _ _ _ rfl _ ⟨_,_,mem,_⟩; simp at mem

theorem start : Quiet Tile.start := by
  rintro _ _ _ _ rfl _ ⟨_,_,mem,_⟩; simp at mem

theorem fence {op} : Quiet (fenceAt pc op) := by
  rintro _ _ _ _ rfl _ ⟨_,_,mem,_⟩; simp at mem

theorem meeting {g} : Quiet (exchange e pc g) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ _ ⟨_,_,mem,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv] at mem

theorem wg {l} : Quiet (Tile.adjust e pc l) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ ⟨_,_,mem,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv] at mem

theorem bar {id halt} : Quiet (Prepare.named e pc id n halt) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ ⟨_,_,mem,_⟩ <;> cases halt <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv] at mem

theorem barrier : Quiet (Prepare.barrier e pc) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ ⟨_,_,mem,_⟩ <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv] at mem

theorem tc {kind ops check} : Quiet (tensor e pc q kind ops check) := by
  rintro _ _ _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ _ ⟨_,_,mem,_⟩ <;>
    simp [syncEvs,meetEv] at mem

theorem tcDone {store} : Quiet (tensorWait e pc store) := by
  rintro _ _ _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ _ ⟨_,_,mem,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv] at mem

theorem scaled {vec} : Quiet (rescaled e pc q x vec v) := by
  rintro _ _ _ _ ⟨_,_,shape⟩
  exact tc shape

theorem pair : Quiet (pairOut pc x y v w) := by
  rintro _ _ _ _ rfl _ ⟨_,_,mem,_⟩; simp at mem

theorem single {allow} : Quiet (Combine.store pc x allow) := by
  rintro _ _ _ _ ⟨_,_,rfl⟩ _ ⟨_,_,mem,_⟩; simp at mem

theorem four {fs allow} : Quiet (write4 pc fs allow) := by
  rintro _ _ _ _ ⟨vs,_,rfl⟩ _ ⟨_,_,mem,_⟩
  simp at mem

theorem post : Quiet (release pc x) := by
  rintro _ _ _ _ ⟨_,rfl⟩ _ ⟨_,_,mem,_⟩; simp at mem

end Quiet
end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.Quiet.meeting
