import Kernels.FA4SplitContext.W15Locations
import Kernels.FA4SplitContext.CombineReply

/-! # The events which can contribute to a forward meeting word

A returned wait sees arrivals. The extra arrival of a tensor-memory
allocator requires a wait in the same record, already returned. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Warp
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i j k x w μ m : Nat} {r : Record} (H : History c S p f a)

theorem counted (x w μ m : Nat) : H.X.Counted (some 1,.meet x w μ m) where
  init z hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,by simp [H.launches]⟩ (l := .meet x w μ m) nofun
  acc e hl hi := by
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
        (some 1,.meet x w μ m) := inferInstance
    cases he : H.X.ev e with
    | init => exact (hi ⟨_,_,he⟩).elim
    | unit a b =>
      obtain ⟨_,_,_,hn,_⟩ := H.graph
      obtain ⟨u,i,d,j,r,y,_,hr,hy,_,hb⟩ := Prog.unit_name hn he
      simp only [Access.mk.injEq] at hb
      rw [In,fp_unit he,hb.1] at hl
      have raw := lone.mem.mp hl
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
      have mem := List.mem_of_getElem? hj
      have at_ := List.mem_of_getElem? hs
      have ht : u.1.val = 1 := by
        obtain ⟨q,rfl⟩ := H.raw_record hr
        obtain ⟨y,_,rfl⟩ := Launches.mem_unit
          (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
        obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
        exact Option.some.inj (Prod.mk.inj eq).1
      obtain ⟨_,_,hu,_⟩ := places H hr ht
      exact (hu st at_ _ mem _ raw x w μ m rfl).elim
    | own t q k y =>
      have ht := (Option.some.inj (H.owner he hl)).symm
      obtain ⟨i,j,rfl,hy⟩ := H.own he
      have raw : (some 1,Loc.meet x w μ m) ∈ y.fp :=
        lone.mem.mp (by rwa [In,fp_own he] at hl)
      cases y <;> try contradiction
      case acc b =>
        obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hy
        obtain ⟨_,_,_,fp,_,_,_,kind⟩ := check H ht hr hit raw
        obtain ⟨_,_⟩ := b
        simp only at fp kind
        subst fp
        rcases kind with ⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
        · exact .inl ⟨_,_,_,_,_,he⟩
        · exact .inl ⟨_,_,_,_,_,he⟩
        · exact .inr (.inr ⟨_,_,_,_,_,_,rfl⟩)
      case meet l y a =>
        cases List.mem_singleton.mp raw
        exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)

def Early (H : History c S p f a) (x w m : Nat) (e : H.E) : Prop :=
  let l := (some 1,Loc.meet x w full m)
  ∃ t : S.Thread, ∃ i k sem v o ins,
    H.X.ev e = .own t (t,i) k (.acc ⟨[l],.rmw sem .rendezvousArrive none v⟩) ∧
    t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val/32 = w ∧
    ownAt H.runs t i k 0 = some (.meet l o ins)

theorem arrival {e : H.E} (arr : H.X.Arrival (some 1,.meet x w full m) e) :
    Early H x w m e ∨ ∃ b : H.E, ∃ t q k sem v,
      H.X.ev b = .own t q k
        (.acc ⟨[(some 1,.meet x w full m)],.read sem (.wait (.reached 32)) v⟩) ∧
      H.X.Before b e := by
  obtain ⟨u,q,k,s,y,he⟩ := arr
  obtain ⟨i,j,rfl,h⟩ := H.own he
  have ht := (Option.some.inj (H.raw_owner h (l:=Loc.meet x w full m) (κ:=some 1) (.head _))).symm
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,b,d,_,⟨o,ins,offer⟩,⟨sem,v,wait⟩,_,kind⟩ := check H ht hr hy (.head _)
  rcases kind with ⟨rfl,_⟩|⟨lt,_⟩|⟨_,_,_,eq⟩
  · exact .inl ⟨u,i,k,s,y,o,ins,he,ht,b.symm,d.symm,by rw [ownAt,hr]; exact offer⟩
  · rw [(Tile.units H ht).1] at wait
    obtain ⟨e',held⟩ := H.earlier he (j:=0) (.inr ⟨rfl,lt⟩)
      (by rw [ownAt,hr]; exact wait)
    refine .inr ⟨e',u,_,_,sem,v,held,?_⟩
    have write : H.X.Writes e := by simp [Writes,acc?,he,Op.writes]
    exact Relation.TransGen.single (.inl (.inl ⟨.inl (by simp [blocks,acc?,held,Op.blocks]),
      H.po held he (.inr ⟨rfl,lt⟩),
      .inr ⟨.inl write,.inr (.inl fun h => h.2 (by simp [Reads,acc?,he,Op.reads]))⟩⟩))
  cases eq

private theorem beside {s y o ins}
    (h : ownAt H.runs t i k j = some
      (.acc ⟨[(some 1,.meet x w full m)],.rmw s .rendezvousArrive none y⟩))
    (o₁ : ownAt H.runs t i k 0 = some (.meet (some 1,.meet x w full m) o ins)) :
    j = 1 ∧ ∀ k' o' u, ownAt H.runs t i k' 0 =
      some (.meet (some 1,.meet x w full m) o' u) → k' = k := by
  have ht := (Option.some.inj (H.raw_owner h (l:=Loc.meet x w full m) (κ:=some 1) (.head _))).symm
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,_,_,_,_,_,uniq,kind⟩ := check H ht hr hy (.head _)
  obtain rfl : k = n := (uniq k 0 _ _ _ (by rw [ownAt,hr] at o₁; exact o₁)).1
  refine ⟨?_,?_⟩
  · rcases kind with ⟨_,rfl,_⟩|⟨lt,_⟩|⟨_,_,_,eq⟩
    · rfl
    · omega
    · cases eq
  intro k' o' u h'
  exact (uniq k' 0 _ _ _ (by rw [ownAt,hr] at h'; exact h')).1

theorem same {e e' : H.E} (h : Early H x w m e) (h' : Early H x w m e')
    (eq : H.laneOf e = H.laneOf e') : e = e' := by
  obtain ⟨t,i,k,s,y,o,ins,ev,ht,tx,tw,ho⟩ := h
  obtain ⟨u,i',k',s',y',o',ins',ev',hu,ux,uw,ho'⟩ := h'
  rw [H.laneOf_own ev,H.laneOf_own ev'] at eq
  have lane := congrArg Fin.val eq
  simp only [Tile.lane] at lane
  obtain rfl : t = u := AllReduce.thread_ext (ht.trans hu.symm) (tx.trans ux.symm) (by omega)
  have meet : (S.prog.env t).meet full m = (some 1,Loc.meet x w full m) := by
    rw [History.meet,ht,tx,tw]
  have ii : i = i' := by
    rw [← meet] at ho ho'
    rcases lt_trichotomy i i' with lt|rfl|gt
    · exact (Nat.lt_irrefl m (Combine.ordered H ho ho' lt)).elim
    · rfl
    · exact (Nat.lt_irrefl m (Combine.ordered H ho' ho gt)).elim
  subst i'
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,j,eq,hname,hx⟩ := Prog.own_name hn ev
  obtain ⟨_,j',eq',hname',hx'⟩ := Prog.own_name hn ev'
  cases eq
  cases eq'
  obtain ⟨rfl,only⟩ := beside H hx ho
  obtain rfl := only k' _ _ ho'
  obtain rfl := (beside H hx' ho').1
  exact inj (hname.trans hname'.symm)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.same
