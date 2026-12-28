import Kernels.SpeculativeTree.Origin
import Kernels.SpeculativeTree.Arrival
import Proofs.Kit.Warp.Valid

/-! # Rendezvous words count actual arrivals

An arrival and its lane's offer are at adjacent positions of the
same stage. We retain both positions so two events with the same
lane and meeting number can be identified by their execution names. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
    {t : S.Thread} {i j k μ c w m : Nat} {o : Option Nat}

theorem counted (κ : Fin S.launches.length) (c w μ m : Nat) :
    H.X.Counted (some κ.val,.meet c w μ m) where
  init z hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word κ (l := .meet c w μ m) nofun
  acc e hl hi := by
    cases he : H.X.ev e with
    | init => exact (hi ⟨_,_,he⟩).elim
    | unit a b =>
      obtain ⟨_,_,_,hn,_⟩ := H.graph
      obtain ⟨u,i,d,j,r,x,_,hr,hx,_⟩ := Prog.unit_name hn he
      rw [H.noUnits u i r hr] at hx
      simp at hx
    | own t q k x =>
      obtain ⟨i,j,rfl,hx⟩ := H.own he
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
          (some κ.val,.meet c w μ m) := inferInstance
      have raw : (some κ.val,Loc.meet c w μ m) ∈ x.fp :=
        lone.mem.mp (by rwa [In,fp_own he] at hl)
      cases x <;> try contradiction
      case acc a =>
        obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hx
        rcases (Meet.origin H hr hit _ _ _ _ _ raw).2 with
          ⟨rfl,_,⟨sm,b,rfl⟩,_⟩|⟨rfl,_,sm,n,b,rfl⟩
        · exact .inl ⟨_,_,_,_,_,he⟩
        · exact .inr (.inr ⟨_,_,_,_,_,_,rfl⟩)
      case meet l x a =>
        cases List.mem_singleton.mp raw
        exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)

theorem meet_safe (κ : Fin S.launches.length) (c w μ m : Nat) :
    ¬H.X.RaceAt (some κ.val,.meet c w μ m) ∧ H.X.FedAt (some κ.val,.meet c w μ m) := by
  have h := H.counted κ c w μ m
  constructor
  · rintro ⟨a,b,ha,hb,ia,ib,la,lb,_,ne,_⟩
    exact ne (h.atomic (.inr ha) hb ia ib la lb)
  · intro a b hr ia no la
    exact (Bool.false_ne_true (no.symm.trans (h.reads (.inl hr) ia la).2)).elim

theorem arrived_at {sem v}
    (hit : ownAt H.runs t i k j = some
      (.acc ⟨[(o,.meet c w μ m)],.rmw sem .rendezvousArrive none v⟩)) :
    (o,Loc.meet c w μ m) = (S.prog.env t).meet μ m ∧ k=0 ∧ j=1 ∧
      ∃ x ins, ownAt H.runs t i 0 0 = some (.meet (o,.meet c w μ m) x ins) := by
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨eq,h⟩ := Meet.origin H hr hx o c w μ m (.head _)
  rcases h with ⟨a,b,_,x,ins,he⟩|⟨_,_,_,_,_,he⟩
  · exact ⟨eq,a,b,x,ins,by rw [ownAt,hr]; exact he⟩
  · cases he

theorem arrival {a : H.E} (h : H.X.Arrival (o,.meet c w μ m) a) :
    ∃ t : S.Thread, ∃ i sem v x ins,
      (o,Loc.meet c w μ m) = (S.prog.env t).meet μ m ∧
      H.X.ev a = .own t (t,i) 0 (.acc ⟨[(o,.meet c w μ m)],.rmw sem .rendezvousArrive none v⟩) ∧
      ownAt H.runs t i 0 0 = some (.meet (o,.meet c w μ m) x ins) := by
  obtain ⟨t,q,k,sem,v,he⟩ := h
  obtain ⟨i,j,rfl,hx⟩ := H.own he
  obtain ⟨eq,rfl,_,x,ins,ho⟩ := H.arrived_at hx
  exact ⟨_,_,_,_,_,_,eq,he,ho⟩

theorem same_arrival {a b : H.E} {sem sem' v v'}
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨[(o,.meet c w μ m)],.rmw sem .rendezvousArrive none v⟩))
    (hb : H.X.ev b = .own t (t,i) 0 (.acc ⟨[(o,.meet c w μ m)],.rmw sem' .rendezvousArrive none v'⟩)) :
    a = b := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e s y} (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨[(o,.meet c w μ m)],.rmw s .rendezvousArrive none y⟩)) :
      name e = .own t i 0 1 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    obtain rfl : i = n := (Prod.mk.inj eq).2
    obtain rfl := (H.arrived_at ho).2.2.1
    exact hname
  exact inj ((one ha).trans (one hb).symm)

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.counted
