import Kernels.TopkMask.Lane
import Kernels.MegaMoeEightGpus.Crew
import Kernels.MegaMoeEightGpus.Run

/-! # A warp's offers in an admitted prefix

The counted location includes the launch, block, warp and meeting number.
The wait accounts for 32 distinct lanes even on the execution restricted
to a stall's done events. We use the part of MegaMoeEightGpus's count proof that
takes an arbitrary launch in a stream. -/

namespace Lachesis.TopkMask.Lane
open Front Exec MegaMoeEightGpus.Crew
variable {S : Launches}

/-- The full-mask word at the m-th rendezvous has no other uses. -/
theorem full_counted (H : History S) (t : S.Thread) (m : Nat) :
    H.X.Counted ((S.prog.env t).meet full m) := by
  rw [History.meet]
  exact meet_counted (K := ⟨S,t.1⟩) H.issued.1 H.graph _ _ _ _

/-- A returning waiter has a source, whichever of the 32 lanes is read.
Only the meetings themselves are required of the other threads, with
no hypothesis that their waits have returned. -/
theorem instance_full (H : History S) {t : S.Thread} {i k j m : Nat}
    {o : Offer} {ins : Offers} {b : H.E} {r k' sm v}
    (hm : ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full m) o ins))
    (hb : H.X.ev b = .own t r k' (.acc ⟨[(S.prog.env t).meet full m],
      .read sm (.wait (.reached 32)) v⟩)) (q : Fin 32) : (ins q).isSome := by
  classical
  let K : MegaMoeEightGpus.Job := ⟨S,t.1⟩
  let l := K.own (.meet t.2.1.val (t.2.2.val/32) full m)
  have hc := full_counted H t m
  rw [History.meet] at hm hb hc
  have hl : ∀ u, Prog.Later (K.prog.env u) (K.prog.env u).start (H.runs u) := H.issued.1
  have cov : Covered (K := K) H.runs H.X := by
    intro a u i k l s x k' j' sem n y he lt hr
    exact H.earlier he (.inr ⟨rfl,lt⟩) hr
  let A := (Exec.Counted.finite H.graph l).toFinset
  have ha : ∀ a, a ∈ A ↔ H.X.Arrival l a := by simp [A]
  obtain ⟨z,hz,_,hn⟩ := hc.source H.ok ha (by decide) hb
  let P := fun u : MegaMoeEightGpus.Thread K => ∃ a,
    Joined (K := K) H.runs H.X l u a ∧ (a = z ∨ H.X.co a z)
  have h32 : 32 ≤ (Finset.univ.filter P).card := by
    convert wait_lanes (K := K) hl H.graph cov H.ok ha hz hn
      (fun u _ _ => (H.peers (K.th u)).ge)
  let Q := fun j => (ins j).isSome = true
  have hq : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card_of_injOn (fun u => (MegaMoeEightGpus.env K u).lane) ?_ ?_
    · intro u hu
      obtain ⟨_,⟨i',k'',_,_,_,j',o',ins',hm'⟩,_⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr
        ⟨o', (H.issued.2.1 t i k j _ o ins hm _ o').2 ⟨K.th u,i',k'',j',ins',hm',rfl⟩⟩⟩
    · intro u hu u' hu' heq
      obtain ⟨_,⟨_,_,_,_,he,_⟩,_⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨_,⟨_,_,_,_,he',_⟩,_⟩ := (Finset.mem_filter.mp hu').2
      obtain ⟨hc,hw,_⟩ := arrive_meets (K := K) hl H.graph he
      obtain ⟨hc',hw',_⟩ := arrive_meets (K := K) hl H.graph he'
      have leq := congrArg Fin.val heq
      change (S.prog.env (K.th u)).lane.val = (S.prog.env (K.th u')).lane.val at leq
      rw [History.lane, History.lane] at leq
      change u.2.val % 32 = u'.2.val % 32 at leq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact all_arrived (P := Q) (n := 32) (by simp) (by convert h32.trans hq) q

private theorem record_good {L : Type} {e : Env Nat L} {m pc v : Nat}
    {y : Told} {k j : Nat} :
    ((record e m pc v y).own[k]?).bind (·[j]?) ≠ some .fail := by
  rcases k with _ | _ | k <;> rcases j with _ | _ | j <;> simp [record,syncEvs,meetEv]

private theorem after_wait {L : Type} {e : Env Nat L} {m pc v : Nat}
    {y : Told} {k j : Nat}
    (h : ((record e m pc v y).fail.own[k]?).bind (·[j]?) = some .fail) : 1 < k := by
  rcases k with _ | _ | k
  · rcases j with _ | _ | j <;> simp [record,syncEvs,meetEv,StepOut.fail] at h
  · rcases j with _ | j <;> simp [record,syncEvs,StepOut.fail] at h
  · omega

/-- A failure before the arrival contradicts agreement of the offered
sites. A failure after the wait contradicts the actual count. No
completion premise for the other threads is needed in either case. -/
theorem no_fail (H : History S) {t : S.Thread} {r m i pc v d u w k} {a : H.E}
    (hr : (H.runs t)[i]? = some r) (rep : Reply (S.prog.env t) m pc v d r u w)
    (site : ∀ t' i' k' j' o y,
      ownAt H.runs t' i' k' j' = some (.meet ((S.prog.env t).meet full m) o y) → o.site = pc)
    (bad : H.X.ev a = .own t (t,i) k .fail) : False := by
  obtain ⟨i',j,eq,hf⟩ := H.own bad
  have heq : i = i' := congrArg Prod.snd eq
  subst i'
  rw [ownAt,hr,Option.bind_some] at hf
  cases rep with
  | returned => exact record_good hf
  | mismatch ins _ _ ne =>
    have hm : ownAt H.runs t i 0 0 = some
        (.meet ((S.prog.env t).meet full m) ⟨pc,v%2^32⟩ ins) := by rw [ownAt,hr]; rfl
    exact ne (H.issued.2.1.all hm (p := (·.site == pc)) (fun t' i' k' j' o y h => beq_iff_eq.mpr (site _ _ _ _ _ _ h)))
  | missing y _ _ _ hn =>
    have hm : ownAt H.runs t i 0 0 = some
        (.meet ((S.prog.env t).meet full m) ⟨pc,v%2^32⟩ y.ins) := by rw [ownAt,hr]; rfl
    have hw : ownAt H.runs t i 1 0 = some (.acc ⟨[(S.prog.env t).meet full m],
        .read .weak (.wait (.reached ((S.prog.env t).peers full))) (y.own 1)⟩) := by
      rw [ownAt,hr]; rfl
    obtain ⟨b,hb⟩ := H.earlier bad (.inr ⟨rfl, after_wait hf⟩) hw
    rw [H.peers] at hb
    have h := instance_full H hm hb (source (S.prog.env t).lane d)
    simp [hn] at h

section Progress
variable {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
  {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
  {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}

/-- A stalled thread has an answer once all lanes of its warp have
arrived. The other lanes need no returned waits, and no thread outside
this warp is needed. -/
theorem answers (H : History S) (hx : S.prog.Executes H.runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ha : G.Admitted)
    {t : S.Thread} {b : E} {m r k sm v}
    (hb : X.ev b = .own t r k (.acc ⟨[(S.prog.env t).meet full m],
      .read sm (.wait (.reached 32)) v⟩))
    (all : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
      u.2.2.val / 32 = t.2.2.val / 32 →
      ∃ a r' k' s y, D a ∧ X.ev a = .own u r' k' (.acc
        ⟨[(S.prog.env t).meet full m], .rmw s .rendezvousArrive none y⟩)) :
    X.AnswersLast G b := by
  classical
  rw [History.meet] at hb all
  let l : Option Nat × Loc := (some t.1.val, .meet t.2.1.val (t.2.2.val/32) full m)
  have hc : X.Counted l := meet_counted (K := ⟨S,t.1⟩) H.issued.1 hx.upTo _ _ _ _
  let A := (Exec.Counted.finite hx.upTo l).toFinset.filter D
  have hA : ∀ a, a ∈ A ↔ X.Arrival l a ∧ D a := by simp [A]
  have one (q : Fin 32) : ∃ a, ∃ u : S.Thread, ∃ r' k' s y,
      (S.prog.env u).lane = q ∧ D a ∧
      X.ev a = .own u r' k' (.acc ⟨[l],.rmw s .rendezvousArrive none y⟩) := by
    obtain ⟨u,hu,hc,hw,hl⟩ := H.warp_lane t q
    obtain ⟨a,r',k',s,y,hd,he⟩ := all u hu hc hw
    exact ⟨a,u,r',k',s,y,hl,hd,he⟩
  choose a u recd stage sem val h using one
  have hsub : Finset.univ.image a ⊆ A := by
    intro x hmem
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hmem
    exact (hA _).mpr ⟨⟨_,_,_,_,_,(h q).2.2⟩,(h q).2.1⟩
  have inj : Function.Injective a := by
    intro q q' he
    have ev := (h q).2.2
    rw [he,(h q').2.2] at ev
    rw [← (h q).1, ← (h q').1, (Event.own.inj ev).1]
  have le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at le
  obtain ⟨w,hw⟩ := MegaMoeEightGpus.inits_of hx l
  have hi : X.IsInit w := ⟨_,_,hw⟩
  obtain ⟨⟨z,hz,hl,last⟩,hv⟩ :=
    hc.last hp ha hi (by simp [Exec.In,Exec.fp,hw]) (hang.1 _ hi) hA
  refine ⟨.arrived A.card,rfl,
    ⟨z,l,by simp [Exec.In,fp_own hb,Ev.fp,l,MegaMoeEightGpus.lone_meet.byte],hz,hl,last⟩,?_,
    by simp [Exec.acc?,hb,Op.withVal,Op.answers,Cond.eval,le]⟩
  intro z l' hin hz hl hl'
  obtain rfl : l' = l := by simpa [Exec.In,fp_own hb,Ev.fp,l,MegaMoeEightGpus.lone_meet.byte] using hin
  exact hv z hz hl hl'

end Progress
end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.no_fail
#print axioms Lachesis.TopkMask.Lane.answers
