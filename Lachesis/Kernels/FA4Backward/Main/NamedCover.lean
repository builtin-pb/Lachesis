import Kernels.FA4Backward.Main.NamedThreads
import Kernels.FA4Backward.Main.NamedLabels

/-! # Indexing every named-barrier access in a prefix

Recover a visit from the exact action of the issuing thread. A failed
meeting has no arrival. The wait may be absent even in a record that
contains both stages, so coverage is per event. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script Warp

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : BarId} {c i j k m p : Nat} {w : Bool}
  {e : H.E} {r : Record} {a : Act} {z : Lachesis.Access Place Empty .thread}

/-- A successful recorded barrier at a specified script position. -/
theorem observed (ht : Active D t)
    (ha : (actions D t)[i]? = some a) (hr : (H.runs t)[pos t i]? = some r)
    (sh : shape t a m r) (met : ∃ l o ins, MeetR r l o ins)
    (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z)) (hit : loc c b ∈ z.fp) :
    ∃ pc w, a = .barrier t pc b (size b) w ∧ Seat t b ∧ block t = c ∧
      Visit D H pos t b i w := by
  obtain ⟨l,o,ins,met⟩ := met
  obtain ⟨pc,w,rfl,st,last,hc,pass⟩ :=
    (Site.all D t a (List.mem_of_getElem? ha)).identify ht sh met atJ hit
  exact ⟨pc,w,rfl,st,hc,⟨last,pc,ha⟩,pc,m,r,hr,sh,pass⟩

/-- Classify the actual stage, retaining the source thread and action index. -/
theorem Visit.event (v : Visit D H pos t b i w) (ht : Active D t)
    (hc : block t = c) (st : Seat t b) {y : Ev Place}
    (he : H.X.ev e = .own t (t,pos t i) k y) (hit : loc c b ∈ y.fp) :
    (k = 2 ∧ Arr D H pos (.bar c b) (phase D t b i) (tid t - lo b) e) ∨
    (k = 3 ∧ w = true ∧ Wait D H pos (.bar c b) (phase D t b i + 1) e) := by
  obtain ⟨n,j,eq,hy⟩ := H.own he
  have ni : n = pos t i := congrArg Prod.snd eq.symm
  subst n
  obtain ⟨pc,m,u,hr⟩ := v.raw
  have addr : (S.prog.env t).bar b = loc c b := by rw [bar_slot,ht.launch,hc]; rfl
  rcases k with _|_|_|_|k <;> rcases j with _|_|j <;> cases w <;>
    simp [ownAt,hr,counted,syncEvs,meetEv,barEvs] at hy
  all_goals subst y
  all_goals try (simp [Ev.fp,loc,shuffle_slot] at hit; done)
  all_goals
    rw [addr] at he
    first
    | rw [weight ht] at he
      exact .inl ⟨rfl,t,i,_,u.own 2,ht,hc,st,rfl,v,rfl,he⟩
    | simp only [counted,addr,weight ht] at hr
      exact .inr ⟨rfl,rfl,t,i,u.own 2,u.own 3,ht,hc,st,v,rfl,by rw [ownAt,hr]; rfl,he⟩

theorem classify (ht : Active D t) (ha : (actions D t)[i]? = some a)
    (he : H.X.ev e = .own t (t,pos t i) k (.acc z))
    (hr : (H.runs t)[pos t i]? = some r) (sh : shape t a m r)
    (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z)) (hit : loc c b ∈ z.fp) :
    ∃ pc w, a = .barrier t pc b (size b) w ∧ Seat t b ∧ block t = c ∧
      Visit D H pos t b i w ∧
      ((k = 2 ∧ Arr D H pos (.bar c b) (phase D t b i) (tid t - lo b) e) ∨
       (k = 3 ∧ w = true ∧ Wait D H pos (.bar c b) (phase D t b i + 1) e)) := by
  have mem : H.X.In e (loc c b) := by
    rw [In,fp_own he]
    have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (loc c b) := by
      unfold loc; infer_instance
    exact one.mem.mpr hit
  obtain ⟨u,_,n,k',_,_,_,he',hr',_,_,met⟩ := access D mem (not_init_own he)
  have eq := he'.symm.trans he
  simp only [Event.own.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,⟨_,h⟩,_⟩ := eq
  rw [h,hr] at hr'
  cases hr'
  obtain ⟨pc,w,eq,st,hc,v⟩ := observed ht ha hr sh met atJ hit
  exact ⟨pc,w,eq,st,hc,v,v.event ht hc st he hit⟩

theorem cover (emb : ∀ ⦃t⦄, Active D t →
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (hl : H.X.In e (loc c b)) (hi : ¬H.X.IsInit e) :
    (∃ m p, Arr D H pos (.bar c b) m p e) ∨ ∃ m, Wait D H pos (.bar c b) m e := by
  obtain ⟨t,ht,i,k,j,z,r,he,hr,atJ,hit,met⟩ := access D hl hi
  rcases (emb ht).observed hr ⟨_,_,_,he⟩ with quiet | ⟨l,a,m,ha,rfl,sh⟩
  · obtain ⟨_,_,_,met⟩ := met
    exact (quiet.noMeet met).elim
  obtain ⟨_,_,_,st,hc,v⟩ := observed ht ha hr sh.1 met atJ hit
  rcases v.event ht hc st he hit with ⟨_,ar⟩|⟨_,_,wa⟩
  · exact .inl ⟨_,_,ar⟩
  exact .inr ⟨_,wa⟩

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.classify
#print axioms Lachesis.Backward.Main.Named.cover
