import Kernels.DeepSeekRouter.Sync.RoundEvents
import Proofs.Kit.Round

/-! # What the cluster counter counts

Word membership recovers the issuing record, its owner, the exact
access and its index. This holds even in a restricted execution. -/

namespace Lachesis.Router.History
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} (H : History gate S A B)
    {κ c d : Nat} {e : H.E}

theorem round_events (hl : H.X.In e (some κ,.cround c d)) (hi : ¬H.X.IsInit e) :
    ∃ t : S.Thread, ∃ (i : Nat) (m pc : Nat) (v : Told), t.1.val = κ ∧ S.launches[t.1].ℓ.clusters.clu t.2.1.val = c ∧
      (((H.runs t)[i]? = some (Cluster.arrive (S:=S) t m pc d v) ∧
         H.X.ev e = .own t (t,i) 2 (.acc ⟨[(some κ,.cround c d)],
           .rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none (v.own 2)⟩)) ∨
       ((H.runs t)[i]? = some (Cluster.wait (S:=S) t m pc d v) ∧
         H.X.ev e = .own t (t,i) 2 (.acc ⟨[(some κ,.cround c d)],
           .read (.strong .acquire .cluster) (.wait (.reached (S.prog.env t).cluSize)) (v.own 2)⟩))) := by
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit a b =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,i,f,j,r,x,_,hr,hx,_⟩ := Prog.unit_name hn he
    rw [H.noUnits u i r hr] at hx
    simp at hx
  | own t q k x =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some κ,.cround c d) := inferInstance
    have raw : (some κ,Loc.cround c d) ∈ x.fp := lone.mem.mp (by rwa [In,fp_own he] at hl)
    obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_,hz⟩ := H.issued.1 t
    obtain ⟨s,z,_,step,_⟩ := issues_at hz hr
    rcases ClusterWord.next H step with ⟨quiet,-⟩|phase
    · obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
      exact (quiet st (List.mem_of_getElem? hs) x (List.mem_of_getElem? hj) _ _ _ raw).elim
    obtain ⟨_,m,pc,v,⟨_,rfl⟩|⟨_,rfl⟩⟩ := phase
    all_goals
      rcases k with _|_|_|k <;> rcases j with _|_|j <;>
        simp [Cluster.arrive,Cluster.wait,Dispatch.rendezvous] at hit
    all_goals subst x
    all_goals try (simp [Ev.fp,meet] at raw; done)
    all_goals
      simp only [Ev.fp,List.mem_singleton,round_loc,Prod.mk.injEq,Option.some.injEq,Loc.cround.injEq] at raw
      obtain ⟨rfl,rfl,rfl⟩ := raw
      refine ⟨t,i,m,pc,v,rfl,rfl,?_⟩
      rw [round_loc]
      first | exact .inl ⟨hr,rfl⟩ | exact .inr ⟨hr,rfl⟩

theorem round_counted (κ : Fin S.launches.length) (c d : Nat) :
    H.X.Counted (some κ.val,.cround c d) where
  init z hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word κ (l := .cround c d) nofun
  acc e hl hi := by
    obtain ⟨_,_,_,_,_,_,_,⟨_,he⟩|⟨_,he⟩⟩ := H.round_events hl hi
    · exact .inl ⟨_,_,_,_,_,he⟩
    · exact .inr (.inr ⟨_,_,_,_,_,_,he⟩)

theorem round_safe (κ : Fin S.launches.length) (c d : Nat) :
    ¬H.X.RaceAt (some κ.val,.cround c d) ∧ H.X.FedAt (some κ.val,.cround c d) := by
  have h := H.round_counted κ c d
  constructor
  · rintro ⟨a,b,ha,hb,ia,ib,la,lb,_,ne,_⟩
    exact ne (h.atomic (.inr ha) hb ia ib la lb)
  · intro a b hr ia no la
    exact (Bool.false_ne_true (no.symm.trans (h.reads (.inl hr) ia la).2)).elim

theorem round_arrived (ha : H.X.Arrival (some κ,.cround c d) e) :
    ∃ t : S.Thread, ∃ (i : Nat) (m pc : Nat) (v : Told), t.1.val = κ ∧
      (H.runs t)[i]? = some (Cluster.arrive (S:=S) t m pc d v) ∧
      H.X.ev e = .own t (t,i) 2 (.acc ⟨[(some κ,.cround c d)],
        .rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none (v.own 2)⟩) := by
  obtain ⟨_,_,_,_,_,he⟩ := ha
  obtain ⟨_,_,_,_,_,ht,_,⟨hr,he'⟩|⟨_,he'⟩⟩ := H.round_events (κ:=κ) (c:=c) (d:=d)
    (by simp [In,fp_own he,Ev.fp,Launches.byte_own]) (not_init_own he)
  · exact ⟨_,_,_,_,_,ht,hr,he'⟩
  rw [he] at he'
  simp at he'

theorem same_round_arrival {a b : H.E}
    (ha : H.X.Arrival (some κ,.cround c d) a) (hb : H.X.Arrival (some κ,.cround c d) b)
    (ht : H.X.thOf a = H.X.thOf b) : a = b := by
  obtain ⟨u,i,m,pc,v,_,hr,he⟩ := H.round_arrived ha
  obtain ⟨t,j,_,_,_,_,hr',he'⟩ := H.round_arrived hb
  obtain rfl : u = t := by simpa [thOf,he,he'] using ht
  obtain rfl := ClusterWord.unique H hr hr'
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e x} (hw : H.X.ev e = .own u (u,i) 2 x) : name e = .own u i 2 0 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn hw
    have hni : n = i := congrArg Prod.snd eq.symm
    subst n
    cases j with
    | zero => exact hname
    | succ j => simp [ownAt,hr,Cluster.arrive,Dispatch.rendezvous] at ho
  exact inj ((one he).trans (one he').symm)

end Lachesis.Router.History
