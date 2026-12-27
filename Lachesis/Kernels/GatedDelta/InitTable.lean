import Kernels.GatedDelta.Meet
import Kernels.GatedDelta.Sync

/-! # Publication of the 70 mbarriers

The first warp elects once per direction of a channel. The four
channels whose releases use another word have a second array which
is initialized but never queried. -/

namespace Lachesis.GatedDelta
open Front

def elected {k : KLaunch} (t : Thread k) : Prop :=
  k.leader t.1 (wp t) full % 32 = ln t

instance {k : KLaunch} (t : Thread k) : Decidable (elected t) :=
  by unfold elected; infer_instance

/-- Sites of the full and return array elections in program order. -/
def Site.initializers : List (Channel × Nat × Nat) :=
  [(.key,102,113), (.query,121,130), (.value,136,145), (.gate,155,166),
   (.beta,175,187), (.state,196,205), (.qs,210,219), (.kk,224,234),
   (.ks,240,248), (.inverse,253,263), (.weights,270,280), (.rounded,286,295),
   (.residual,300,309), (.correction,314,323), (.decayed,328,336), (.output,341,349)]

def MbWord.initial (w : MbWord) : MbCount :=
  let n := if w.back then
    (if w.channel.paired then w.channel.backCount else 1) else w.channel.fullCount
  ⟨n, by
    obtain ⟨x,b,_⟩ := w
    unfold n
    cases b <;> cases x <;> simp [Channel.paired, Channel.fullCount, Channel.backCount]⟩

def banks (x : Channel) (back : Bool) : List MbWord :=
  (List.range x.depth).map fun j => ⟨x,back,j⟩

def Tree.bank {k : KLaunch} (t : Thread k) (x : Channel) (back : Bool) (pc : Nat)
    (lead : Bool) (q : Tree) : Tree :=
  elect t pc (if lead then
    (banks x back).foldr (fun w => init t.1 w.off w.initial) q else q)

def Tree.initialize {k : KLaunch} (t : Thread k) (lead : Bool) (q : Tree) : Tree :=
  Site.initializers.foldr (fun (x,a,b) q => bank t x false a lead (bank t x true b lead q)) q

def seeds : List MbWord :=
  Site.initializers.flatMap fun (x,_,_) => banks x false ++ banks x true

theorem seeds_exact :
    (seeds.map MbWord.off).Nodup ∧ seeds.length = 70 ∧
    ∀ w ∈ seeds, w.off < 560 ∧ w.off % 8 = 0 := by decide +kernel

theorem mem_seeds (w : MbWord) (hs : w.stage < w.channel.depth) : w ∈ seeds := by
  have all : ∀ x : Channel, x ∈ Site.initializers.map Prod.fst := by
    intro x
    cases x <;> decide
  obtain ⟨⟨_,a,b⟩,hx,he⟩ := List.mem_map.mp (all w.channel)
  cases w with
  | mk x c j =>
    cases he
    apply List.mem_flatMap.mpr
    refine ⟨(_,a,b),hx,?_⟩
    cases c
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hs,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hs,rfl⟩)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.seeds_exact
