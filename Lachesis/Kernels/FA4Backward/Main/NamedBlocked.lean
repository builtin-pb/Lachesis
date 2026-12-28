import Kernels.FA4Backward.Main.NamedRank
import Kernels.FA4Backward.Main.NamedAnswer

/-! # The two waits of a counted sync in a stalled history

An incomplete CTA instruction has either not finished its warp
rendezvous, or has arrived at its own CTA seat already. In the
second case, another assigned seat must be missing. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : BarId} {i j k m n pc : Nat} {w : Bool}
  {r : Record} {a : Act} {q : σ.E} {y : Ev Place}

/-- Each covered visit supplies an actual arrival in the restriction,
including the later visit to barrier five with no wait. -/
theorem Visited.posted (seen : Visited σ D t i)
    (emb : (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (ht : Active D t) (st : Seat t b) (tag : Tag D t b i w) :
    ∃ e, Arr D σ.H pos (.bar (block t) b) (phase D t b i) (tid t - lo b) e := by
  obtain ⟨pc,ha⟩ := tag.2
  obtain ⟨n,r,hr,cov,sh,_,pass⟩ := seen _ ha
  have pt : point (.barrier t pc b (size b) w) = some (.check pc b.val) := rfl
  obtain ⟨_,_,met⟩ := point_head sh pt
  obtain rfl := position emb ha pt (present hr cov met) hr sh
  have v : Visit D σ.H pos t b i w := ⟨tag,pc,_,r,hr,sh,pass⟩
  obtain ⟨pc',m,u,rec⟩ := v.raw
  simp only [counted,bar_slot,ht.launch,weight ht] at rec
  have atArr : ownAt σ.H.runs t (pos t i) 2 0 = some (arrive (block t) b (u.own 2)) := by
    rw [ownAt,rec]
    cases w <;> rfl
  obtain ⟨e,he⟩ := cov atArr
  exact ⟨e,t,i,w,_,ht,rfl,st,rfl,v,rfl,he⟩

private theorem pending_stage
    (ht : Active D t)
    (sh : shape t (.barrier t pc b (size b) w) m r)
    (ev : σ.X.ev q = .own t (t,n) k y)
    (atJ : (r.own[k]?).bind (·[j]?) = some y) (blocker : σ.X.blocks q = true) :
    (∃ v, σ.X.ev q = .own t (t,n) 1 (.acc ⟨[(S.prog.env t).meet full m],
        .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩)) ∨
    (w = true ∧ r.fails = false ∧ ∃ u v, (r.own[2]?).bind (·[0]?) =
        some (arrive (block t) b u) ∧ σ.X.ev q = .own t (t,n) 3 (waitFor (block t) b u v)) := by
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  have pass := sync_pass (t:=t) (m:=m) (pc:=pc) (x:=b.val) (u:=u) (ord:=false)
      (test:=ArgOk b.val u.ins) (simple_counted (t:=t) (bid:=b) (k:=size b) (w:=w) u)
  unfold sync at atJ
  dsimp only at atJ
  split at atJ
  · next ok =>
    have approved := pass.mpr ok
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;> cases w <;>
      simp [counted,syncEvs,meetEv,barEvs] at atJ
    all_goals subst y
    all_goals try (simp [blocks,acc?,ev,Op.blocks] at blocker; done)
    all_goals
      first
      | exact .inl ⟨_,ev⟩
      | rw [bar_slot,ht.launch] at ev
        exact .inr ⟨rfl,approved,u.own 2,u.own 3,by
          simp only [sync,ok,↓reduceIte,counted,bar_slot,ht.launch,weight ht]
          rfl,ev⟩
  rcases k with _|_|k <;> cases j <;> simp [meetEv] at atJ
  all_goals subst y; simp [blocks,acc?,ev] at blocker

theorem Pending.barrier (pending : Pending σ D t i)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (ht : Active D t) (st : Seat t b) (tag : Tag D t b i w) :
    σ.H.Arrived t (slot D t i) ∧
      (σ.WarpWait t (slot D t i) ∨
        (w = true ∧
          (∃ e, Arr D σ.H pos (.bar (block t) b) (phase D t b i) (tid t - lo b) e) ∧
          ∃ u, Active D u ∧ block u = block t ∧ Seat u b ∧
            ¬ ∃ e, Arr D σ.H pos (.bar (block t) b) (phase D t b i) (tid u - lo b) e)) := by
  obtain ⟨pc,ha⟩ := tag.2
  obtain ⟨a,h',q,wait,blocked,n,k,j,y,r,ev,hr,atJ,sh⟩ := pending
  cases Option.some.inj (h'.symm.trans ha)
  have met := Meeting.current ht wait ev hr atJ (List.mem_of_getElem? ha) sh rfl
  refine ⟨met,?_⟩
  rcases pending_stage ht sh ev atJ wait.1.2.1 with ⟨v,hq⟩ | ⟨rfl,pass,u,v,ar,hq⟩
  · exact .inl ⟨met,q,n,v,blocked,hq⟩
  have on : ownAt σ.runs t n 2 0 = some (arrive (block t) b u) := by
    rw [ownAt,hr,Option.bind_some,ar]
  obtain ⟨a,he⟩ := σ.before_wait wait.1 hq (.inr ⟨rfl,by decide⟩) on
  have pe : σ.H.Present t n := ⟨a,_,_,he⟩
  have pt : point (.barrier t pc b (size b) true) = some (.check pc b.val) := rfl
  obtain rfl := position (emb ht) ha pt pe hr sh
  have here : Arr D σ.H pos (.bar (block t) b) (phase D t b i) (tid t - lo b) a :=
    ⟨t,i,true,u,ht,rfl,st,rfl,⟨tag,pc,_,r,hr,sh,pass⟩,rfl,he⟩
  refine .inr ⟨rfl,⟨_,here⟩,?_⟩
  by_contra! complete
  obtain ⟨P,proto,dom,arr,_⟩ := alone emb σ.sound
  have paid : P.arr (.bar (block t) b) (phase D t b i) (tid t - lo b) a := by
    rw [arr]; exact here
  exact answer proto dom paid he hq
    (full_phase st ht (congrFun arr (.bar (block t) b)) complete) blocked

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.Visited.posted
#print axioms Lachesis.Backward.Main.Named.Pending.barrier
