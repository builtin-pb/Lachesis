import Proofs.Kit.Restrict
import Proofs.Kit.Events
import Proofs.Kit.Ordinary
import Tools.Cert

/-!
# Cutting issued records back to ordinary runs

A cut keeps whole records. It must keep every earlier record of the same thread, the
record supplying each byte read and every contribution to the same warp instance.
The unit of a retained issue, its copy operands and its issuer stay together automatically.
A scheduled execution stays scheduled on such prefixes, even with cancelled clusters.

The order between records used here is a condition for keeping prefixes, not a claim
that the compiler or the machine respects every edge.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]

/-- The position of a record, whether the event belongs to the thread or one of its units. -/
def Name.record : Name Th L → Option (Th × Nat)
  | .init .. => none
  | .own t i .. | .unit t i .. => some (t,i)

namespace Prog

variable {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {name : E → Name Th L}

/-- Two records take part in the same meeting instance. -/
def Contributes (rs : Th → List (StepOut L)) (a b : Th × Nat) : Prop :=
  ∃ l k j k' j' x y v v', ownAt rs a.1 a.2 k j = some (.meet l x v) ∧
    ownAt rs b.1 b.2 k' j' = some (.meet l y v')

/-- A record supplies a byte or contributes to a meeting of a distinct record.
A unit belongs to its issuer's record. -/
def Supplies (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L)
    (a b : Th × Nat) : Prop :=
  a ≠ b ∧ ((∃ w l r, G.rf w l r ∧ (name w).record = some a ∧ (name r).record = some b) ∨
    Contributes rs a b)

/-- A retained record `b` requires `a` in the same execution. In addition to sequential
prefixes and reads-from, keep the contributors which `Met` reads from the same meeting. -/
def Needs (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L)
    (a b : Th × Nat) : Prop :=
  a.1 = b.1 ∧ a.2 < b.2 ∨ Supplies rs G name a b

private def kept (cut : Th → Nat) (n : Name Th L) := n.record.elim True (fun p => p.2 < cut p.1)

private theorem own_take {cut : Th → Nat} {t : Th} {i k j} {x : Ev L} :
    ownAt (fun u => (rs u).take (cut u)) t i k j = some x ↔ i < cut t ∧ ownAt rs t i k j = some x := by
  by_cases hi : i < cut t
  · simp [ownAt,List.getElem?_take_of_lt hi,hi]
  simp [ownAt,hi]

private theorem at_take {cut : Th → Nat} {n : Name Th L} (h : kept cut n) :
    P.evAt (fun u => (rs u).take (cut u)) n = P.evAt rs n := by
  cases n with
  | init => rfl
  | own t i k j | unit t i k j =>
    change i < cut t at h
    simp only [evAt,ownAt,List.getElem?_take_of_lt h]

private theorem kept_of {cut : Th → Nat} {n : Name Th L}
    (h : (P.evAt (fun u => (rs u).take (cut u)) n).isSome) : kept cut n := by
  cases n with
  | init => trivial
  | own t i k j | unit t i k j =>
    change i < cut t
    by_contra! hi
    have le : ((rs t).take (cut t)).length ≤ i := (List.length_take_le ..).trans hi
    simp [evAt,ownAt,List.getElem?_eq_none le] at h

private theorem met_take (hm : P.Met rs) {cut : Th → Nat}
    (hc : ∀ a b, Needs rs G name a b → b.2 < cut b.1 → a.2 < cut a.1) :
    P.Met (fun u => (rs u).take (cut u)) := by
  intro t i k j l x ins hh q o
  obtain ⟨hi,hx⟩ := own_take.mp hh
  rw [hm _ _ _ _ _ _ _ hx]
  constructor
  · rintro ⟨u,m,k',j',y,hy,hu⟩
    have hlt : m < cut u := by
      by_cases ne : (u,m) = (t,i)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ne
        exact hi
      exact hc (u,m) (t,i) (.inr ⟨ne,.inr ⟨l,k',j',k,j,o,x,y,ins,hy,hx⟩⟩) hi
    exact ⟨u,m,k',j',y,own_take.mpr ⟨hlt,hy⟩,hu⟩
  · rintro ⟨u,m,k',j',y,hy,hu⟩
    exact ⟨u,m,k',j',y,(own_take.mp hy).2,hu⟩

theorem scheduled_take (hs : P.Scheduled rs) (cut : Th → Nat) :
    P.Scheduled (fun u => (rs u).take (cut u)) := by
  have sub : ∀ t i c, P.Cancels (fun u => (rs u).take (cut u)) t i c → P.Cancels rs t i c := by
    rintro t i c ⟨r,j,h,hc⟩
    exact ⟨r,j,(own_take.mp h).2,hc⟩
  refine ⟨fun t i j r h => hs.1 t i j r (own_take.mp h).2,fun _ _ _ _ => rfl,?_⟩
  intro t i c h
  obtain ⟨huniq,hnever⟩ := hs.2.2 t i c (sub _ _ _ h)
  exact ⟨fun u m h' => huniq u m (sub _ _ _ h'),fun u hc => by simp [hnever u hc]⟩

open Classical in
private theorem same_record (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))
    (cut : Th → Nat) (e : {x // kept cut (name x)}) :
    let D := fun x => kept cut (name x)
    let back := fun x => if h : D x then (⟨x,h⟩ : Subtype D) else e
    ((G.ev e.val).mapE back).mapE Subtype.val = G.ev e.val := by
  dsimp only
  rw [Event.mapE_mapE]
  have hi := e.property
  cases hv : G.ev e.val with
  | init | own => rfl
  | unit i a =>
    obtain ⟨t,n,u,j,r,b,he,_,_,hiss,href⟩ := unit_name hn hv
    rw [he] at hi
    have hk : kept cut (name i) := by rw [hiss]; exact hi
    rcases a with ⟨fp,op⟩
    cases op with
    | copy s =>
      have hs : kept cut (name s) := by
        rcases b with ⟨ls,o⟩
        cases o <;> simp [Op.mapR] at href
        rw [href.2]; exact hi
      simp [Event.mapE,hk,hs]
    | _ => simp [Event.mapE,hk]

/-- Every closed cut of the same named execution is an admitted execution of those
prefixes. `rs` itself need not consist of valid runs. -/
theorem Executes.cut (hx : P.Executes rs G) (ha : G.Admitted) (hm : P.Met rs) (hs : P.Scheduled rs) :
    ∃ name : E → Name Th L, Function.Injective name ∧
      (∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) ∧
      ∀ cut : Th → Nat, (∀ a b, Needs rs G name a b → b.2 < cut b.1 → a.2 < cut a.1) →
        let sub := fun u => (rs u).take (cut u)
        P.Met sub ∧ P.Scheduled sub ∧
          ∃ (F : Type) (H : Exec (ids Th Cta Clu L) F), P.Executes sub H ∧ H.Admitted := by
  classical
  obtain ⟨name,inj,cov,hn,ro,layout⟩ := hx
  refine ⟨name,inj,hn,fun cut hc => ?_⟩
  let D := fun x => kept cut (name x)
  let H := Cert.subOf G D
  have hres : G.RestrictsTo D H := ⟨fun x => same_record hn cut x,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hclosed : G.Closed D H := by
    refine ⟨hres,?_,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    · intro a l b hb hf
      unfold D kept at hb ⊢
      cases ea : (name a).record with
      | none => trivial
      | some p =>
        cases eb : (name b).record with
        | none =>
          have nr := (ha.wf.rf_wf a l b hf).2.1
          have hh := hn b
          cases hnb : name b <;> rw [hnb] at eb <;> try contradiction
          rw [hnb] at hh
          cases he : G.ev b <;> simp [evAt,he,Event.mapE] at hh
          simp [Exec.Reads,Exec.acc?,he] at nr
        | some q =>
          rw [eb] at hb
          by_cases eq : p = q
          · subst p; exact hb
          exact hc p q (.inr ⟨eq,.inl ⟨a,l,b,hf,ea,eb⟩⟩) hb
  refine ⟨met_take hm hc,scheduled_take hs cut,_,H,?_,hclosed.admitted ha⟩
  refine ⟨fun x => name x.val, fun _ _ h => Subtype.ext (inj h),?_,?_,ro,layout⟩
  · intro n hp
    have hk := kept_of hp
    rw [at_take hk] at hp
    obtain ⟨u,hu⟩ := cov _ hp
    exact ⟨⟨u,by unfold D; rwa [hu]⟩,hu⟩
  · intro x
    rw [at_take x.property,hn,← hres.1 x,Event.mapE_mapE]
    rfl

theorem Needs.in_bounds (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))
    {a b : Th × Nat} (h : Needs rs G name a b) (hb : b.2 < (rs b.1).length) :
    a.2 < (rs a.1).length := by
  rcases h with ⟨he,hl⟩ | ⟨_,⟨w,l,r,_,hw,_⟩ | ⟨_,_,_,_,_,_,_,_,_,ha,_⟩⟩
  · rw [he]; exact hl.trans hb
  · have ha := hn w
    cases e : name w <;> rw [e] at hw ha <;> try contradiction
    all_goals
      obtain rfl := Option.some.inj hw
      simp only [evAt,ownAt,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ha
      obtain ⟨v,hv,_⟩ := ha
      try exact (List.getElem?_eq_some_iff.mp hv).choose
    obtain ⟨r,hr,_⟩ := hv
    exact (List.getElem?_eq_some_iff.mp hr).choose
  · obtain ⟨_,hv,_⟩ := Option.bind_eq_some_iff.mp ha
    exact (List.getElem?_eq_some_iff.mp hv).choose

private theorem ancestors (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))
    (lim : Th → Nat) (le : ∀ t, lim t ≤ (rs t).length) (t : Th)
    (no : ∀ u, lim u < (rs u).length → ¬Relation.TransGen (Needs rs G name) (u,lim u) (t,lim t)) :
    ∃ cut : Th → Nat, (∀ u, cut u ≤ lim u) ∧ cut t = lim t ∧
      ∀ a b, Needs rs G name a b → b.2 < cut b.1 → a.2 < cut a.1 := by
  classical
  let dep := Needs rs G name
  let req := fun a => Relation.TransGen dep a (t,lim t)
  have miss (u : Th) : ∃ i, lim u ≤ i ∨ ¬req (u,i) := ⟨lim u,Or.inl le_rfl⟩
  let cut := fun u => Nat.find (miss u)
  have lt (u : Th) (i : Nat) : i < cut u ↔ i < lim u ∧ req (u,i) := by
    constructor
    · intro h
      by_contra! nn
      exact (Nat.not_le.mpr h) (Nat.find_min' (miss u) (by by_cases hl : i < lim u; exacts [.inr (nn hl),.inl (by omega)]))
    · rintro ⟨hl,hr⟩
      by_contra! hc
      have hf : lim u ≤ cut u ∨ ¬req (u,cut u) := Nat.find_spec (miss u)
      apply (hf.resolve_left (by omega))
      rcases hc.eq_or_lt with he|he
      · rwa [he]
      · exact .head (show dep (u,cut u) (u,i) from .inl ⟨rfl,he⟩) hr
  have sub (u : Th) : cut u ≤ lim u := Nat.find_min' (miss u) (.inl le_rfl)
  refine ⟨cut,sub,le_antisymm (sub t) (le_of_not_gt ?_),?_⟩
  · intro hh
    exact (Nat.lt_irrefl _) ((lt t _).mpr ⟨hh,.single (.inl ⟨rfl,hh⟩)⟩)
  · intro a b he hb
    obtain ⟨hl,hr⟩ := (lt _ _).mp hb
    have hreq : req a := .head he hr
    refine (lt _ _).mpr ⟨?_,hreq⟩
    by_contra! ha
    apply no a.1 (lt_of_le_of_lt ha (Needs.in_bounds hn he (hl.trans_le (le b.1))))
    rcases ha.eq_or_lt with he'|he'
    · rw [he']; exact hreq
    · exact .head (show dep (a.1,lim a.1) a from .inl ⟨rfl,he'⟩) hreq

private theorem loop {A : Type} [Finite A] [Nonempty A] (r : A → A → Prop)
    (tr : ∀ a b c, r a b → r b c → r a c) (prev : ∀ b, ∃ a, r a b) : ∃ a, r a a := by
  classical
  let := Fintype.ofFinite A
  let before := fun b => Finset.univ.filter (fun a => r a b)
  obtain ⟨x,_,mn⟩ := Finset.exists_min_image Finset.univ (fun x => (before x).card) Finset.univ_nonempty
  obtain ⟨y,hy⟩ := prev x
  have sub : before y ⊆ before x := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tr _ _ _ (Finset.mem_filter.mp hz).2 hy⟩
  have he := Finset.eq_of_subset_of_card_le sub (mn y (Finset.mem_univ _))
  have hh : y ∈ before y := by rw [he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  exact ⟨y,(Finset.mem_filter.mp hh).2⟩

private theorem later_split {env : Env R L} {s : TState R} {xs : List (StepOut L)} (h : Later env s xs) :
    ∃ pre u tail, Run env s pre u ∧ xs = pre ++ tail ∧ (tail = [] ∨ NoStep env u ∧ Later env u tail) := by
  induction xs generalizing s with
  | nil => exact ⟨[],s,[],rfl,rfl,.inl rfl⟩
  | cons r xs ih =>
    obtain ⟨z,v,hv,hr⟩ := h
    rcases hv with hv | hf
    · obtain ⟨pre,u,tail,hg,he,ha⟩ := ih (s := v) ⟨z,hr⟩
      exact ⟨r::pre,u,tail,⟨v,hv,hg⟩,by rw [he]; rfl,ha⟩
    · exact ⟨[],s,r::xs,rfl,rfl,.inr ⟨hf.1,z,v,.inr hf,hr⟩⟩

/-- A first failed instruction whose position can reach itself in the issued records.
The path uses record order, reads-from (units included) and contributions to meetings.
It need not be a cycle of data or control dependencies. -/
def FaultCycle (P : Prog Th Cta Clu L R) : Prop :=
  ∃ issued, (∀ u, Later (P.env u) (P.env u).start (issued u)) ∧ P.Met issued ∧ P.Scheduled issued ∧
    ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes issued G ∧ G.Admitted ∧
    ∃ name : E → Name Th L, Function.Injective name ∧
      (∀ e, P.evAt issued (name e) = some ((G.ev e).mapE name)) ∧
    ∃ t pre s tail, issued t = pre ++ tail ∧ Run (P.env t) (P.env t).start pre s ∧ NoStep (P.env t) s ∧
      Later (P.env t) s tail ∧ tail ≠ [] ∧
      Relation.TransGen (Needs issued G name) (t,pre.length) (t,pre.length)

theorem FaultCycle.undefined (h : P.FaultCycle) : P.Undefined := by
  classical
  obtain ⟨issued,hl,hm,hs,E,G,hx,ha,_,_,_,t,pre,s,tail,he,hr,hf,hy,_⟩ := h
  choose run how using fun u => later_split (hl u)
  let rs := Function.update run t pre
  have eq : rs t = pre := Function.update_self _ _ _
  refine ⟨rs,⟨t,s,eq.symm ▸ hr,hf⟩,issued,?_,hm,hs,E,G,hx,ha⟩
  intro u
  by_cases hu : u = t
  · subst u
    rw [eq]
    exact ⟨s,tail,hr,he,.inr ⟨hf,hy⟩⟩
  · simp only [rs,Function.update_of_ne hu]
    exact how u

/-- Cut at any predicate on local state. A new occurrence requires a cycle through a crossing.
If the past of one first failure excludes every crossing, it supplies an ordinary failure.
Otherwise follow the earlier crossings backwards inside this finite set of threads. -/
theorem occurrence_or_cycle [Finite Th] {pre issued : Th → List (StepOut L)} (stop : Th → TState R → Prop)
    (stuck : ∃ t s, Run (P.env t) (P.env t).start (pre t) s ∧ stop t s)
    (hb : ∀ u, ∃ s tail, Run (P.env u) (P.env u).start (pre u) s ∧ issued u = pre u ++ tail ∧
      (tail ≠ [] → stop u s))
    (hm : P.Met issued) (hs : P.Scheduled issued) (hx : P.Executes issued G) (ha : G.Admitted) :
    (∃ rs, P.Runs rs ∧ (∃ t s, Run (P.env t) (P.env t).start (rs t) s ∧ stop t s) ∧
      ∃ (F : Type) (H : Exec (ids Th Cta Clu L) F), P.Executes rs H ∧ H.Admitted) ∨ ∃ name, Function.Injective name ∧
      (∀ e, P.evAt issued (name e) = some ((G.ev e).mapE name)) ∧
      ∃ t, (pre t).length < (issued t).length ∧
        Relation.TransGen (Needs issued G name) (t,(pre t).length) (t,(pre t).length) := by
  classical
  refine or_iff_not_imp_left.mpr fun ho => ?_
  let lim := fun u => (pre u).length
  have le (u : Th) : lim u ≤ (issued u).length := by
    obtain ⟨s,tail,_,he,_⟩ := hb u
    simp [lim,he]
  let Cross := fun u => lim u < (issued u).length
  have first (u : Th) (hu : Cross u) :
      ∃ s tail, issued u = pre u ++ tail ∧ Run (P.env u) (P.env u).start (pre u) s ∧ stop u s ∧ tail ≠ [] := by
    obtain ⟨s,tail,hr,he,hh⟩ := hb u
    have ne : tail ≠ [] := fun ht => by simp [Cross,lim,he,ht] at hu
    exact ⟨s,tail,he,hr,hh ne,ne⟩
  have nz : Nonempty (Subtype Cross) := by
    by_contra! nn
    have same : issued = pre := by
      funext u
      have hn : ¬Cross u := fun h => isEmptyElim (α := Subtype Cross) ⟨u,h⟩
      obtain ⟨s,tail,_,he,_⟩ := hb u
      simp [Cross,lim,he] at hn
      simp [he,hn]
    subst issued
    exact ho ⟨pre,⟨fun u => ⟨_,(hb u).choose_spec.choose_spec.1⟩,hm,hs⟩,stuck,E,G,hx,ha⟩
  obtain ⟨name,inj,hn,hcut⟩ := hx.cut ha hm hs
  let path := Relation.TransGen (Needs issued G name)
  let mark := fun u => (u,lim u)
  have prior (t : Subtype Cross) : ∃ u : Subtype Cross, path (mark u.val) (mark t.val) := by
    by_contra! none
    obtain ⟨cut,sub,ht,hc⟩ := ancestors hn lim le t.val (fun u hu => none ⟨u,hu⟩)
    obtain ⟨hm',hs',hex⟩ := hcut cut hc
    have eq (u : Th) : (issued u).take (cut u) = (pre u).take (cut u) := by
      obtain ⟨s,tail,hr,he,_⟩ := hb u
      rw [he,List.take_append_of_le_length (sub u)]
    apply ho
    refine ⟨_,⟨?_,hm',hs'⟩,?_,hex⟩
    · intro u
      rw [eq]
      obtain ⟨s,_,hr,_⟩ := hb u
      exact hr.take _
    · obtain ⟨s,_,_,hr,hf,_⟩ := first _ t.property
      exact ⟨t.val,s,by rw [eq,ht]; simpa [lim] using hr,hf⟩
  obtain ⟨t,cycle⟩ := loop (fun x y : Subtype Cross => path (mark x.val) (mark y.val))
    (fun _ _ _ p q => p.trans q) prior
  exact ⟨name,inj,hn,t.val,t.property,cycle⟩

#print axioms occurrence_or_cycle

theorem Stuck.ordinary_or_cycle [Finite Th] {pre issued : Th → List (StepOut L)} (stuck : P.Stuck pre)
    (hb : ∀ u, ∃ s tail, Run (P.env u) (P.env u).start (pre u) s ∧ issued u = pre u ++ tail ∧
      (tail ≠ [] → NoStep (P.env u) s))
    (hm : P.Met issued) (hs : P.Scheduled issued) (hx : P.Executes issued G) (ha : G.Admitted) :
    P.OrdinaryFailure ∨ ∃ name, Function.Injective name ∧
      (∀ e, P.evAt issued (name e) = some ((G.ev e).mapE name)) ∧
      ∃ t, (pre t).length < (issued t).length ∧
        Relation.TransGen (Needs issued G name) (t,(pre t).length) (t,(pre t).length) := by
  exact occurrence_or_cycle (fun t => NoStep (P.env t)) stuck hb hm hs hx ha

#print axioms Stuck.ordinary_or_cycle

/-- The finite result for empty crossings followed by later effects. -/
theorem Undefined.ordinary_or_cycle [Finite Th] (h : P.Undefined) : P.OrdinaryFailure ∨ P.FaultCycle := by
  obtain ⟨pre,stuck,issued,hb,hm,hs,E,G,hx,ha⟩ := h
  have sub (u : Th) : ∃ s tail, Run (P.env u) (P.env u).start (pre u) s ∧ issued u = pre u ++ tail ∧
      (tail ≠ [] → NoStep (P.env u) s) := by
    obtain ⟨s,tail,hr,he,hh⟩ := hb u
    exact ⟨s,tail,hr,he,fun ne => (hh.resolve_left ne).1⟩
  rcases stuck.ordinary_or_cycle sub hm hs hx ha with old|⟨name,inj,hn,t,cross,cycle⟩
  · exact .inl old
  have replay (u : Th) : Later (P.env u) (P.env u).start (issued u) := by
    obtain ⟨s,tail,hr,he,hh⟩ := hb u
    rw [he]
    apply later_prepend hr
    rcases hh with rfl | hh
    · exact ⟨s,rfl⟩
    · exact hh.2
  obtain ⟨s,tail,hr,he,hh⟩ := hb t
  have ne : tail ≠ [] := fun ht => by simp [he,ht] at cross
  obtain ⟨hf,hy⟩ := hh.resolve_left ne
  exact .inr ⟨issued,replay,hm,hs,E,G,hx,ha,name,inj,hn,t,pre t,s,tail,he,hr,hf,hy,ne,cycle⟩

/-- The additional proof obligation for any finite launch with an existing ordinary safety proof. -/
theorem undefined_iff [Finite Th] : P.Undefined ↔ P.OrdinaryFailure ∨ P.FaultCycle :=
  ⟨Undefined.ordinary_or_cycle,fun h => h.elim OrdinaryFailure.undefined FaultCycle.undefined⟩

#print axioms undefined_iff

theorem Supplies.nonempty {a b : Th × Nat}
    (h : Supplies rs G name a b) (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) :
    (rs a.1)[a.2]? ≠ some ⟨[],[]⟩ := by
  intro h0
  rcases h.2 with ⟨w,l,r,_,hw,_⟩ | ⟨_,_,_,_,_,_,_,_,_,ho,_⟩
  · have hx := hn w
    cases e : name w <;> rw [e] at hw hx <;> try contradiction
    all_goals
      obtain rfl := Option.some.inj hw
      simp [evAt,ownAt,h0] at hx
  · simp [ownAt,h0] at ho

/-- Cut at all first failures simultaneously. Unless an ordinary failure exists, some
record from the omitted suffix has to supply a byte or meeting to a strictly earlier prefix.
This also applies to launches without a finiteness assumption. -/
theorem Stuck.cut {pre : Th → List (StepOut L)} (h : P.Stuck pre)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail)
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted) :
    P.OrdinaryFailure ∨ ∃ name, Function.Injective name ∧
      (∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) ∧
      ∃ a b, Supplies rs G name a b ∧ (pre a.1).length ≤ a.2 ∧ b.2 < (pre b.1).length := by
  classical
  obtain ⟨name,inj,hn,cut⟩ := hx.cut ha hm hs
  by_cases hcross : ∃ a b, Supplies rs G name a b ∧ (pre a.1).length ≤ a.2 ∧ b.2 < (pre b.1).length
  · exact .inr ⟨name,inj,hn,hcross⟩
  left
  let stop := fun t => (pre t).length
  have closed : ∀ a b, Needs rs G name a b → b.2 < stop b.1 → a.2 < stop a.1 := by
    intro a b hab hb'
    rcases hab with ⟨eq,lt⟩|supply
    · rw [eq]; exact lt.trans hb'
    by_contra! miss
    exact hcross ⟨a,b,supply,miss,hb'⟩
  have sub : (fun t => (rs t).take (stop t)) = pre := by
    funext t
    obtain ⟨_,_,_,e⟩ := hb t
    simp [e,stop]
  have hc := cut stop closed
  dsimp only at hc
  rw [sub] at hc
  exact ⟨pre,⟨fun t => ⟨_,(hb t).choose_spec.choose_spec.1⟩,hc.1,hc.2.1⟩,h,hc.2.2⟩

/-- With an empty record at every first failure and no ordinary failure, some
strictly later record has to supply a byte or meeting to a strictly earlier prefix.
This also applies to launches without a finiteness assumption. -/
theorem Stuck.cut_or_supply {pre : Th → List (StepOut L)} (h : P.Stuck pre)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail ∧
      (tail = [] ∨ ∃ more, tail = ⟨[],[]⟩ :: more))
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted) :
    P.OrdinaryFailure ∨ ∃ name, Function.Injective name ∧
      (∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) ∧
      ∃ a b, Supplies rs G name a b ∧ (pre a.1).length < a.2 ∧ b.2 < (pre b.1).length := by
  have sub (t : Th) : ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail := by
    obtain ⟨s,tail,r,e,_⟩ := hb t
    exact ⟨s,tail,r,e⟩
  rcases h.cut sub hm hs hx ha with hf|⟨name,inj,hn,a,b,sup,le,lt⟩
  · exact .inl hf
  refine .inr ⟨name,inj,hn,a,b,sup,?_,lt⟩
  refine le.lt_of_ne fun eq => ?_
  obtain ⟨_,tail,_,e,how⟩ := hb a.1
  have inb := Needs.in_bounds hn (.inr sup) (lt.trans_le (show (pre b.1).length ≤ (rs b.1).length by
    obtain ⟨_,_,_,e⟩ := sub b.1
    simp [e]))
  rcases how with rfl|⟨more,rfl⟩
  · simp [e,← eq] at inb
  apply sup.nonempty hn
  simp [e,← eq]

/-- The projection for the general rule. -/
theorem Stuck.ordinary_or_supply {pre : Th → List (StepOut L)} (h : P.Stuck pre)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail ∧
      (tail = [] ∨ NoStep (P.env t) s ∧ Later (P.env t) s tail))
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted) :
    P.OrdinaryFailure ∨ ∃ name, Function.Injective name ∧
      (∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) ∧
      ∃ a b, Supplies rs G name a b ∧ (pre a.1).length < a.2 ∧ b.2 < (pre b.1).length := by
  refine h.cut_or_supply (fun t => ?_) hm hs hx ha
  obtain ⟨s,tail,r,e,how⟩ := hb t
  refine ⟨s,tail,r,e,?_⟩
  cases tail with
  | nil => exact .inl rfl
  | cons a as =>
    obtain ⟨no,_,u,next,_⟩ := how.resolve_left (by simp)
    obtain ⟨_,rfl,_⟩ := next.resolve_left (no.2 _ u)
    exact .inr ⟨_,rfl⟩

/-- To exclude a path back through one crossing, it suffices to assign nondecreasing
ranks, strictly increasing on edges leaving the crossing. Other cycles are harmless.
Conversely two ranks suffice, by separating just the strict descendants. -/
theorem not_loop_iff_rank {A : Type} (needs : A → A → Prop) (p : A) :
    ¬Relation.TransGen needs p p ↔
      ∃ rank : A → Nat, ∀ a b, needs a b → rank a ≤ rank b ∧ (a = p → rank a < rank b) := by
  classical
  constructor
  · intro h
    let later := Relation.TransGen needs p
    refine ⟨fun a => if later a then 1 else 0,fun a b edge => ⟨?_,?_⟩⟩
    · by_cases ha : later a
      · have hb : later b := .tail ha edge
        simp [ha,hb]
      · simp [ha]
    · rintro rfl
      have hb : later b := .single edge
      simp [hb,show ¬later a from h]
  · rintro ⟨rank,ok⟩ h
    have lt : ∀ b, Relation.TransGen needs p b → rank p < rank b := by
      intro b path
      induction path with
      | single e => exact (ok _ _ e).2 rfl
      | tail _ e ih => exact ih.trans_le (ok _ _ e).1
    exact Nat.lt_irrefl _ (lt _ h)

#print axioms Stuck.cut
#print axioms Stuck.ordinary_or_supply
#print axioms not_loop_iff_rank

end Prog

end Lachesis
