import Kernels.FA4SplitContext.PrepareOrigin
import Kernels.FA4SplitContext.PrepareIsolation
import Proofs.Kit.Warp.Valid

/-! # Rendezvous words count actual arrivals

An arrival and its lane's offer are at adjacent positions of the
same stage. We retain both positions so two events with the same
lane and meeting number can be identified by their execution names. -/

namespace Lachesis.FA4SplitContext
open Front Exec

variable {call : Call} {S : Launches} {A B C : Launched} (H : History call S A B C)
    {t : S.Thread} {i j k μ c w m : Nat}

structure History.Meetings (κ : Fin S.launches.length) : Prop where
  origin : ∀ {t : S.Thread} {i : Nat} {r}, t.1.val = κ.val → (H.runs t)[i]? = some r →
    Dispatch.Meet.Origin (S:=S) t r
  units : ∀ {e : H.E} {a b c w μ m}, H.X.ev e = .unit a b →
    H.X.In e (some κ.val,.meet c w μ m) → False

namespace Prepare
def firstIndex (H : History call S A B C) : Fin S.launches.length := ⟨0,by simp [H.launches]⟩

theorem instances : H.Meetings (firstIndex H) where
  origin ht hr := (record H ht hr).2
  units he hl := by
    obtain ⟨u,i,r,eq,hr,hu⟩ := H.unit_owner he hl
    exact hu (record H (Option.some.inj eq).symm hr).1

variable {κ : Fin S.launches.length} (G : H.Meetings κ)
include G

theorem counted (c w μ m : Nat) :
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
    | unit a b => exact (G.units he hl).elim
    | own t q k x =>
      have ht := (Option.some.inj (H.owner he hl)).symm
      obtain ⟨i,j,rfl,hx⟩ := H.own he
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
          (some κ.val,.meet c w μ m) := inferInstance
      have raw : (some κ.val,Loc.meet c w μ m) ∈ x.fp :=
        lone.mem.mp (by rwa [In,fp_own he] at hl)
      cases x <;> try contradiction
      case acc a =>
        obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hx
        rcases (G.origin ht hr hit _ _ _ _ _ raw).2 with
          ⟨rfl,_,⟨sm,b,rfl⟩,_⟩|⟨rfl,_,sm,n,b,rfl⟩
        · exact .inl ⟨_,_,_,_,_,he⟩
        · exact .inr (.inr ⟨_,_,_,_,_,_,rfl⟩)
      case meet l x a =>
        cases List.mem_singleton.mp raw
        exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)

theorem arrived_at {sem v}
    (hit : ownAt H.runs t i k j = some
      (.acc ⟨[(some κ.val,.meet c w μ m)],.rmw sem .rendezvousArrive none v⟩)) :
    (some κ.val,Loc.meet c w μ m) = (S.prog.env t).meet μ m ∧ k=0 ∧ j=1 ∧
      ∃ x ins, ownAt H.runs t i 0 0 = some (.meet (some κ.val,.meet c w μ m) x ins) := by
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hit
  have ht := (Option.some.inj (H.raw_owner hit (l:=Loc.meet c w μ m) (κ:=some κ.val) (.head _))).symm
  obtain ⟨eq,h⟩ := G.origin ht hr hx (some κ.val) c w μ m (.head _)
  rcases h with ⟨a,b,_,x,ins,he⟩|⟨_,_,_,_,_,he⟩
  · exact ⟨eq,a,b,x,ins,by rw [ownAt,hr]; exact he⟩
  · cases he

theorem arrival {a : H.E} (h : H.X.Arrival (some κ.val,.meet c w μ m) a) :
    ∃ t : S.Thread, ∃ i sem v x ins,
      (some κ.val,Loc.meet c w μ m) = (S.prog.env t).meet μ m ∧
      H.X.ev a = .own t (t,i) 0 (.acc ⟨[(some κ.val,.meet c w μ m)],.rmw sem .rendezvousArrive none v⟩) ∧
      ownAt H.runs t i 0 0 = some (.meet (some κ.val,.meet c w μ m) x ins) := by
  obtain ⟨t,q,k,sem,v,he⟩ := h
  obtain ⟨i,j,rfl,hx⟩ := H.own he
  obtain ⟨eq,rfl,_,x,ins,ho⟩ := arrived_at H G hx
  exact ⟨_,_,_,_,_,_,eq,he,ho⟩

theorem same_arrival {a b : H.E} {sem sem' v v'}
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨[(some κ.val,.meet c w μ m)],.rmw sem .rendezvousArrive none v⟩))
    (hb : H.X.ev b = .own t (t,i) 0 (.acc ⟨[(some κ.val,.meet c w μ m)],.rmw sem' .rendezvousArrive none v'⟩)) :
    a = b := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e s y} (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨[(some κ.val,.meet c w μ m)],.rmw s .rendezvousArrive none y⟩)) :
      name e = .own t i 0 1 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    obtain rfl : i = n := (Prod.mk.inj eq).2
    obtain rfl := (arrived_at H G ho).2.2.1
    exact hname
  exact inj ((one ha).trans (one hb).symm)

end Prepare
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Prepare.counted
