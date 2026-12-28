import Kernels.FA4Backward.Main.Rounds
import Kernels.FA4Backward.Coordinates
import Proofs.Kit.Warp.Count
import Proofs.Kit.Launches
import Proofs.Exist.Launches

/-! # Arrival counts of the main kernel's cluster barriers

Use the record positions of each thread's own pair of instructions.
Neither their positions nor the intervening warp rendezvous numbers
need agree across warps. As in MegaMoeEightGpus.Rounds, a returned wait identifies
all 1024 arrival events, even in the done part of a stall. Unlike a
global count of visits, a round has its own word in the model.
-/

namespace Lachesis.Backward.Main.Cluster
open Front Setup Exec Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {t u : S.Thread} {k i j m pc n : Nat} {v : Told} {a b : H.E}

abbrev word (t : S.Thread) (k : Nat) : Place :=
  (some t.1.val,.cround (block t - block t%2) k)

def Same (t u : S.Thread) : Prop :=
  u.1.val = t.1.val ∧ block u - block u%2 = block t - block t%2

theorem Same.active (h : Active D t) (hs : Same t u) : Active D u :=
  ⟨hs.1.trans h.launch⟩

theorem Same.word_eq (hs : Same t u) (k : Nat) : word u k = word t k := by
  rw [word,word,hs.1,hs.2]

private theorem actual (t : S.Thread) (k : Nat) :
    (S.prog.env t).round k = (some t.1.val,.cround ((job t).ℓ.clusters.clu (block t)) k) := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem round_word (h : Active D t) (k : Nat) : (S.prog.env t).round k = word t k := by
  rw [actual,D.main t h.launch,(D.main_even _).1]

theorem size (h : Active D t) : (S.prog.env t).cluSize = 1024 := by
  have count : (S.prog.env t).cluSize = PTX.vol (job t).ℓ.cluster * (job t).ℓ.nthreads := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [count,h.threads,D.main t h.launch,D.inv.main.shape.2.2.1]
  rfl

theorem home (h : Active D t) {r y} (he : H.X.ev a = .own t r i y) :
    H.X.cluOf a = (t.1.val,block t - block t%2) := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := H.graph
  rw [cluOf,ctaOf_own he,hc,hl]
  change (t.1.val,(S.launches[t.1.val]?).elim (block t)
    (fun g => g.ℓ.clusters.clu (block t))) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  change (t.1.val,(job t).ℓ.clusters.clu (block t)) = _
  rw [D.main t h.launch,(D.main_even _).1]

private theorem identifies (h : Active D t) (w : (S.prog.env u).round k = word t k) :
    Same t u := by
  rw [actual,word] at w
  obtain ⟨launch,name⟩ := Prod.mk.inj w
  have launch := Option.some.inj launch
  rw [D.main u (launch.trans h.launch),(D.main_even _).1] at name
  exact ⟨launch,(Loc.cround.inj name).1⟩

/-- Record indices in one thread's script for one round. -/
structure Site where
  arrive : Nat
  wait : Nat
  order : Wr

/-- Agreement at the warp meeting. Presence of the final access
in the graph is separate, in particular at a stall. -/
def Passed (H : History S) (t : S.Thread) (i : Nat) (tail : Told → List (List (Ev Place))) : Prop :=
  ∃ m pc v, (H.runs t)[i]? = some (sync t m pc 0 false v (tail v)) ∧
    (sync t m pc 0 false v (tail v)).fails = false

variable {sites : S.Thread → List Site} {d : Site}

/-- Classification required from the script on the observed prefix.
A missing peer arrival is allowed. The count will force it if a wait
has returned. -/
def Events (H : History S) (sites : S.Thread → List Site) (t : S.Thread) (k : Nat) : Prop :=
  ∀ e, H.X.In e (word t k) → ¬H.X.IsInit e →
    ∃ u : S.Thread, ∃ d, (sites u)[k]? = some d ∧
      ((Passed H u d.arrive (send u k d.order) ∧
        ∃ j y, H.X.ev e = .own u (u,d.arrive) j y) ∨
       (Passed H u d.wait (recv u k) ∧
        ∃ j y, H.X.ev e = .own u (u,d.wait) j y))

private theorem access {x : Lachesis.Access Place Empty .thread}
    (hi : (H.runs u)[i]? = some (sync u m pc 0 false v [[.acc x]]))
    (ok : (sync (S:=S) u m pc 0 false v [[.acc x]]).fails = false) :
    (H.runs u)[i]? = some ⟨syncEvs (S.prog.env u) {pc := pc,meets := m}
      full 0 false v ++ [[.acc x]],[]⟩ := by
  have agree := (sync_pass simple_access).mp ok
  rw [hi]
  simp only [sync,agree,↓reduceIte]

private theorem stage {x : Lachesis.Access Place Empty .thread} {y : Ev Place}
    (hi : (H.runs u)[i]? = some (sync u m pc 0 false v [[.acc x]]))
    (ok : (sync (S:=S) u m pc 0 false v [[.acc x]]).fails = false)
    (he : H.X.ev a = .own u (u,i) j y) (hl : H.X.In a (word t k)) :
    j = 2 ∧ y = .acc x ∧ word t k ∈ x.fp := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word t k) :=
    inferInstance
  rw [In,fp_own he] at hl
  have raw := lone.mem.mp hl
  obtain ⟨i',j',eq,hy⟩ := H.own he
  obtain rfl : i = i' := congrArg Prod.snd eq
  rcases j with _|_|_|j <;> rcases j' with _|_|j' <;>
    simp [ownAt,access hi ok,syncEvs,meetEv] at hy
  all_goals subst y
  all_goals try (simp [Ev.fp,word,shuffle_slot] at raw; done)
  exact ⟨rfl,rfl,raw⟩

theorem send_at (h : Active D t) {o : Wr} (hr : Passed H t i (send t k o)) :
    ∃ v, ownAt H.runs t i 2 0 = some (.acc ⟨[word t k],
      .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v⟩) := by
  obtain ⟨m,pc,v,hi,ok⟩ := hr
  refine ⟨v.own 2,?_⟩
  unfold send at hi ok
  rw [ownAt,access hi ok,round_word h]
  rfl

theorem recv_at (h : Active D t) (hr : Passed H t i (recv t k)) :
    ∃ v, ownAt H.runs t i 2 0 = some (.acc ⟨[word t k],
      .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) := by
  obtain ⟨m,pc,v,hi,ok⟩ := hr
  refine ⟨v.own 2,?_⟩
  unfold recv at hi ok
  rw [ownAt,access hi ok,round_word h,size h]
  rfl

theorem arrival_unique {o : Wr} {v w} (hr : Passed H u i (send u k o))
    (ha : H.X.ev a = .own u (u,i) 2 (.acc ⟨[word t k],
      .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v⟩))
    (hb : H.X.ev b = .own u (u,i) 2 (.acc ⟨[word t k],
      .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none w⟩)) : a = b := by
  obtain ⟨m,pc,z,hi,ok⟩ := hr
  unfold send at hi ok
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have one {e : H.E} {y} (he : H.X.ev e = .own u (u,i) 2 y) :
      name e = .own u i 2 0 := by
    obtain ⟨n,j,eq,hn,hy⟩ := Prog.own_name valid he
    obtain rfl : i = n := congrArg Prod.snd eq
    cases j with
    | zero => exact hn
    | succ j => simp [ownAt,access hi ok,syncEvs] at hy
  exact inj ((one ha).trans (one hb).symm)

def Arrived (H : History S) (t : S.Thread) (k : Nat) (u : S.Thread) (d : Site) (a : H.E) : Prop :=
  ∃ v, H.X.ev a = .own u (u,d.arrive) 2 (.acc ⟨[word t k],
    .rmw (.strong (.relaxed,d.order) .cluster) .rendezvousArrive none v⟩)

def Returned (H : History S) (t : S.Thread) (k : Nat) (u : S.Thread) (d : Site) (b : H.E) : Prop :=
  ∃ v, H.X.ev b = .own u (u,d.wait) 2 (.acc ⟨[word t k],
    .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩)

theorem Arrived.arrival (ha : Arrived H t k u d a) : H.X.Arrival (word t k) a := by
  obtain ⟨_,he⟩ := ha
  exact ⟨_,_,_,_,_,he⟩

theorem sent (h : Active D t) (same : Same t u)
    (posted : Passed H u d.arrive (send u k d.order)) (covered : H.Covered u d.arrive) :
    ∃ a, Arrived H t k u d a := by
  obtain ⟨v,hi⟩ := send_at (same.active h) posted
  rw [same.word_eq k] at hi
  obtain ⟨a,ha⟩ := covered hi
  exact ⟨a,v,ha⟩

theorem returned (h : Active D t)
    (posted : Passed H t d.wait (recv t k)) (covered : H.Covered t d.wait) :
    ∃ b, Returned H t k t d b := by
  obtain ⟨v,hi⟩ := recv_at h posted
  obtain ⟨b,hb⟩ := covered hi
  exact ⟨b,v,hb⟩

namespace Events
variable (ev : Events H sites t k) (h : Active D t)
include ev h

theorem stages (hl : H.X.In a (word t k)) (hi : ¬H.X.IsInit a) :
    ∃ u : S.Thread, ∃ d, Same t u ∧ (sites u)[k]? = some d ∧
      ((Passed H u d.arrive (send u k d.order) ∧ Arrived H t k u d a) ∨
       (Passed H u d.wait (recv u k) ∧ Returned H t k u d a)) := by
  obtain ⟨u,d,hs,⟨pass,j,y,he⟩|⟨pass,j,y,he⟩⟩ := ev a hl hi
  · obtain ⟨m,pc,v,hr,ok⟩ := pass
    unfold send at hr ok
    obtain ⟨rfl,rfl,mem⟩ := stage hr ok he hl
    have eq := (List.mem_singleton.mp mem).symm
    refine ⟨u,d,identifies h eq,hs,.inl ⟨⟨m,pc,v,hr,ok⟩,v.own 2,?_⟩⟩
    rwa [eq] at he
  obtain ⟨m,pc,v,hr,ok⟩ := pass
  unfold recv at hr ok
  obtain ⟨rfl,rfl,mem⟩ := stage hr ok he hl
  have eq := (List.mem_singleton.mp mem).symm
  have here := identifies h eq
  refine ⟨u,d,here,hs,.inr ⟨⟨m,pc,v,hr,ok⟩,v.own 2,?_⟩⟩
  rwa [eq,size (here.active h)] at he

theorem counted : H.X.Counted (word t k) where
  init z hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word t.1 (l := .cround (block t - block t%2) k) nofun
  acc e hl hi := by
    obtain ⟨_,_,_,_,⟨_,ha⟩|⟨_,_,he⟩⟩ := ev.stages h hl hi
    · exact .inl ha.arrival
    exact .inr (.inr ⟨_,_,_,_,_,_,he⟩)

theorem arrival (ha : H.X.Arrival (word t k) a) :
    ∃ u : S.Thread, ∃ d, Same t u ∧ (sites u)[k]? = some d ∧
      Passed H u d.arrive (send u k d.order) ∧ Arrived H t k u d a := by
  obtain ⟨_,_,_,_,_,he⟩ := ha
  have inside : H.X.In a (word t k) := by
    rw [In,fp_own he]
    exact (show (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word t k)
      from inferInstance).mem.mpr (.head _)
  obtain ⟨u,d,hs,site,post|⟨_,_,hb⟩⟩ := ev.stages h inside (not_init_own he)
  · exact ⟨u,d,hs,site,post⟩
  have := he.symm.trans hb
  cases this

end Events

/-! ## A number for each of the 1024 possible senders -/

def index (u : S.Thread) : Nat := block u%2 * 512 + tid u

def sender (H : History S) (a : H.E) := ((H.X.thOf a).map index).getD 0

theorem Arrived.sender_eq (ha : Arrived H t k u d a) : sender H a = index u := by
  obtain ⟨_,he⟩ := ha
  simp [sender,thOf,he]

theorem index_lt (h : Active D t) : index t < 1024 := by
  have := (D.main_bounds t h.launch).1
  unfold index
  omega

theorem index_inj {v : S.Thread} (h : Active D t) (hu : Same t u) (hv : Same t v)
    (eq : index u = index v) : u = v := by
  have hi := (D.main_bounds u (hu.active h).launch).1
  have hj := (D.main_bounds v (hv.active h).launch).1
  unfold index at eq
  have := hu.2.trans hv.2.symm
  exact Setup.thread_ext (hu.1.trans hv.1.symm) (by omega) (by omega)

theorem member (h : Active D t) (hj : j < 1024) :
    ∃ u : S.Thread, Same t u ∧ index u = j := by
  obtain ⟨u,⟨ht,same,rank,tid⟩,_⟩ :=
    D.rank_thread (t:=t) h.launch (r:=j/512) (i:=j%512) (by omega) (by omega)
  rw [D.main t h.launch,(D.main_even _).1,(D.main_even _).1] at same
  rw [D.main t h.launch,D.main_rank] at rank
  refine ⟨u,⟨ht.trans h.launch.symm,same⟩,?_⟩
  unfold index
  omega

namespace Events
variable (ev : Events H sites t k) (h : Active D t)
include ev h

theorem same_sender (ha : H.X.Arrival (word t k) a) (hb : H.X.Arrival (word t k) b)
    (same : sender H a = sender H b) : a = b := by
  obtain ⟨u,d,hu,ud,post,arr⟩ := ev.arrival h ha
  obtain ⟨v,d',hv,vd,_,arr'⟩ := ev.arrival h hb
  rw [arr.sender_eq,arr'.sender_eq] at same
  obtain rfl := index_inj h hu hv same
  obtain rfl := Option.some.inj (ud.symm.trans vd)
  obtain ⟨_,he⟩ := arr
  obtain ⟨_,hf⟩ := arr'
  exact arrival_unique post he hf

open Classical in
theorem senders {A : Finset H.E} (sub : ∀ e ∈ A, H.X.Arrival (word t k) e) :
    A.image (sender H) ⊆ Finset.range 1024 ∧ (A.image (sender H)).card = A.card := by
  constructor
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,d,same,_,_,arr⟩ := ev.arrival h (sub a ha)
    rw [arr.sender_eq]
    exact Finset.mem_range.mpr (index_lt (same.active h))
  exact Finset.card_image_iff.mpr (fun a ha b hb => ev.same_sender h (sub a ha) (sub b hb))

end Events
end Lachesis.Backward.Main.Cluster
