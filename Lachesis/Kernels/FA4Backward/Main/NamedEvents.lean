import Kernels.FA4Backward.Main.NamedIndex
import Kernels.FA4Backward.Main.Uniform
import Kernels.FA4Backward.Embedding

/-! # The cluster words in an arbitrary admitted prefix

An event on a round word must occur at the indexed action. Its own
presence witnesses a successful warp meeting, even when the instruction
or a partner warp has yet to return. -/

namespace Lachesis.Backward.Main.Cluster
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
    {i j k n pc m m' : Nat} {r : Record} {a : Act} {ins : Offers} {v : Told}
    {b z : Lachesis.Access Place Empty .thread}

private theorem marked (sh : shape t a m' r)
    (met : MeetR r ((S.prog.env t).meet full m) ⟨pc,0⟩ ins)
    (h : (r.own[i]?).bind (·[j]?) = some (.acc b)) (hit : word u n ∈ b.fp) :
    point a = some (.check pc 0) := by
  cases a with
  | handle =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  | localStep => exact (sh.2 _ _ _ met).elim
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    rcases Slots.access h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [shuffle_slot,word] at hit
  | check =>
    obtain ⟨rfl,rfl⟩ := Offer.mk.inj (Checks.offer sh.2 met).2
    rfl

private theorem touched
    (h : ((sync t m pc 0 false v [[.acc z]]).own[i]?).bind (·[j]?) = some (.acc b))
    (hit : word u n ∈ b.fp) :
    word u n ∈ z.fp ∧ (sync t m pc 0 false v [[.acc z]]).fails = false := by
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp h
  have mem := List.mem_of_getElem? hs
  have got := List.mem_of_getElem? hb
  unfold sync at mem
  dsimp only at mem
  split at mem
  · next ok =>
    refine ⟨?_,(sync_pass simple_access).mpr ok⟩
    rcases List.mem_append.mp mem with mem|mem
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp [meetEv] at got
      all_goals subst b; simp [word,shuffle_slot] at hit
    obtain rfl := List.mem_singleton.mp mem
    cases Ev.acc.inj (List.mem_singleton.mp got)
    exact hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp [meetEv] at got

private theorem number (h : Active D t) (hit : word u n ∈ [(S.prog.env t).round k]) :
    n = k := by
  rw [round_word h] at hit
  exact (Loc.cround.inj (Prod.mk.inj (List.mem_singleton.mp hit)).2).2

noncomputable def pair (D : Setup S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (k : Nat) : Site :=
  ⟨pos t (actionIndex D t (emit t k)),pos t (actionIndex D t (take t k)),.relaxed⟩

noncomputable def sites (D : Setup S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) : List Site :=
  (List.range 1).map (pair D pos t)

theorem at_pair (D : Setup S) (pos : S.Thread → Nat → Nat) (t : S.Thread) (hk : k < 1) :
    (sites D pos t)[k]? = some (pair D pos t k) := by
  rw [sites,List.getElem?_map,List.getElem?_range hk,Option.map_some]

theorem from_embeddings {pos : S.Thread → Nat → Nat}
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (h : Active D u) (n : Nat) : Events H (sites D pos) u n := by
  intro e hm hi
  obtain ⟨t,ht,i,k,j,b,r,he,hr,atJ,hit,pc,hp,m,ins,met⟩ := early h hm hi
  rcases (emb t ht).observed hr ⟨_,_,_,he⟩ with q|⟨l,a,m',ha,rfl,sh⟩
  · exact (q.noMeet met).elim
  have sc : shape t a m' r := sh.1
  obtain ⟨s,hs,step⟩ := identify hp ha (marked sc met atJ hit)
  rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨⟨v,rfl⟩,_⟩ := sc
    unfold send at atJ
    obtain ⟨mem,ok⟩ := touched atJ hit
    obtain rfl : n = s := number ht mem
    exact ⟨t,_,at_pair D pos t hs,.inl ⟨⟨m',_,v,hr,ok⟩,k,.acc b,he⟩⟩
  obtain ⟨⟨v,rfl⟩,_⟩ := sc
  unfold recv at atJ
  obtain ⟨mem,ok⟩ := touched atJ hit
  obtain rfl : n = s := number ht mem
  exact ⟨t,_,at_pair D pos t hs,.inr ⟨⟨m',_,v,hr,ok⟩,k,.acc b,he⟩⟩

theorem rounds (D : Setup S) (ok : H.Sound) :
    ∃ pos : S.Thread → Nat → Nat,
      (∀ t, Active D t →
        (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t)) ∧
      (∀ u, Active D u → ∀ n, Events H (sites D pos) u n) := by
  have one (t : S.Thread) :
      ∃ p, Active D t →
        (schedule (actions D) (finish D) t).Embedding H t (actions D t) p := by
    by_cases h : Active D t
    · obtain ⟨_,sim⟩ := (paths D).run h
      obtain ⟨p,emb⟩ := (uniform D ok).embedding D h.launch sim
      exact ⟨p,fun _ => emb⟩
    exact ⟨id,fun ht => (h ht).elim⟩
  choose pos emb using one
  exact ⟨pos,emb,fun _ => from_embeddings emb⟩

end Lachesis.Backward.Main.Cluster
#print axioms Lachesis.Backward.Main.Cluster.rounds
