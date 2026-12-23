import Proofs.Snapshot.Shared.Project.Packet
import Proofs.Kit.Value.Map
import Proofs.Kit.TensorRows
import Proofs.Kit.Sym

/-!
# Counting and tracing the bytes at one destination

The same permutation proves the transaction count and accounts for
every byte in shared memory, including the part written as zeros.
Source indices refer to the clipped read in this very unit.
-/
namespace Lachesis.Project
open Front Flow

variable {L : Type} {x y m n t : Nat} {w : Win} {ad : Nat → Option Nat} {g : Bool}
    {s : State} {e : Env Nat L} {cs : List (Src Nat)} {map : Tmap}
    {rm u : List (Access L Nat .unit)} {lm : List L} {loc : Nat → L}

/-- The map places exactly the physical bytes of a contiguous interval.
This allows a swizzle or a different internal traversal. -/
def Covers (map : Tmap) (x n : Nat) := ∀ {coords ps}, map.bytes coords x = some ps →
  (ps.map Prod.snd).Perm ((List.range n).map (x + ·))

theorem Covers.rows (al : x % 128 = 0)
    (row : ∀ a ∈ map.axes.head?, a.box * a.stride = 128)
    (unit : ∀ a ∈ map.axes, a.step = 1)
    (size : 128 * (map.axes.tail.map Axis.box).prod = n) : Covers map x n := by
  subst n
  exact fun h => Tmap.packed_rows h al row unit

def Delivery (e : Env Nat L) (s : State) (cs : List (Src Nat)) (x n : Nat)
    (map : Tmap) (rm u : List (Access L Nat .unit)) (lm : List L) (loc : Nat → L) : Prop :=
  ∃ ps ls ld lf v z,
    map.bytes (cs.map fun c => toInt 32 (s.num e c)) x = some ps ∧
    u = rm ++ ([⟨ls,.read .weak (.feed .src) v⟩, ⟨ld,.copy rm.length⟩,
      .signal lm (.mb 0 (-n)) z] ++ if lf.isEmpty then [] else [⟨lf,.write .weak 0⟩]) ∧
    (ld ++ lf).Perm ((List.range n).map loc) ∧
    ∀ i < n, ∃ a, (a,x+i) ∈ ps ∧
      match a with
      | some addr => ∃ j : Nat, ld[j]? = some (loc i) ∧
          ∃ l, ls[j]? = some l ∧ e.locate (.sp .global) 1 addr = some l
      | none => loc i ∈ lf

theorem Packet.deliver (p : Packet e s cs x y m g w ad map rm u)
    (foot : Covers map x n)
    (address : ∀ i < n, ∀ l, (ad (x+i)).bind (e.locate w 1) = some l → l = loc i)
    (send : (do let b ← ad m
                if g then e.mapa b (route g (← e.rank b) (← e.rank m)) else pure b) = some t)
    (word : e.mbar w t = some lm) :
    Delivery e s cs x n map rm u lm loc := by
  obtain ⟨_,ps,ls,ld,lf,target,bar,v,z,table,rd,data,fill,tx,mb,record⟩ := p
  cases Option.some.inj (tx.symm.trans send)
  cases Option.some.inj (mb.symm.trans word)
  have perm := foot table
  have slots (i : Nat) (hi : i < n) : (ad (x+i)).bind (e.locate w 1) = some (loc i) := by
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr
      (List.mem_map_of_mem (f:=fun a => x+a) (List.mem_range.mpr hi)))
    change b = x+i at eq
    subst b
    cases a with
    | none =>
      obtain ⟨l,_,atL⟩ := Sym.mapM_some_mem fill _ (List.mem_filter.mpr ⟨mem,rfl⟩)
      exact atL.trans (congrArg some (address i hi l atL))
    | some a =>
      obtain ⟨l,_,atL⟩ := Sym.mapM_some_mem data _ (List.mem_filter.mpr ⟨mem,rfl⟩)
      exact atL.trans (congrArg some (address i hi l atL))
  have count : ps.length = n := by simpa using perm.length_eq
  rw [count] at record
  refine ⟨ps,ls,ld,lf,v,z,table,record,?_,?_⟩
  · let put := fun (a : Option Nat × Nat) => loc (a.2 - x)
    have write (a : Option Nat × Nat) (h : a ∈ ps) :
        (ad a.2).bind (e.locate w 1) = some (put a) := by
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem h))
      unfold put
      rw [← eq, Nat.add_sub_cancel_left]
      exact slots _ (List.mem_range.mp hj)
    have dataEq := mapM_some (g:=put) (f:=fun a => (ad a.2).bind (e.locate w 1))
      (l:=ps.filter (·.1.isSome)) (fun a h => write a (List.mem_filter.mp h).1)
    have zeroEq := mapM_some (g:=put) (f:=fun a => (ad a.2).bind (e.locate w 1))
      (l:=ps.filter (·.1.isNone)) (fun a h => write a (List.mem_filter.mp h).1)
    rw [Option.some.inj (data.symm.trans dataEq),Option.some.inj (fill.symm.trans zeroEq),← List.map_append]
    have split := List.filter_append_perm (fun a : Option Nat × Nat => a.1.isSome) ps
    rw [show (fun a : Option Nat × Nat => !a.1.isSome) = fun a => a.1.isNone from
      not_comp_isSome] at split
    refine (split.map put).trans ?_
    simpa [put,List.map_map,Function.comp_def] using perm.map (fun a => loc (a-x))
  · intro i hi
    have member := perm.mem_iff.mpr (List.mem_map_of_mem (f:=fun a => x+a) (List.mem_range.mpr hi))
    obtain ⟨⟨a,b⟩,mem,hit⟩ := List.mem_map.mp member
    change b = x+i at hit
    subst b
    exact ⟨a,mem,load_byte (dst:=fun a => (ad a).bind (e.locate w 1)) rd data fill mem (slots i hi)⟩

end Lachesis.Project
