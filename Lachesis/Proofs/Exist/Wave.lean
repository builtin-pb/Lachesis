import Proofs.Exist.Entries
import Proofs.Exist.Stops

/-!
# Appending a single record per participant

A timeline may finish each record or stop partway through it. The
unscheduled suffix is still part of the thread's run. Put all its keys
after the timeline, so a cut through the stages leaves a monotone key.
-/

namespace Lachesis.Exist

open Lachesis.Real
open Realizable (closed)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P}

structure Posted (a : Cut P) (offers : Th → Option Offer) (t : Th)
    (r : StepOut L) (z : TState R) : Prop where
  valid : Valid (P.env t) (a.s t) r z
  named : ∀ o, offers t = some o → a.Named t
  meets : ∀ l o y, Ev.meet l o y ∈ r.own.flatten ↔
    a.slot t = l ∧ offers t = some o ∧ y = a.gather offers l
  failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → P.answer n = some none
  called : Ev.launchDependents false ∉ r.own.flatten

structure Wave (a : Cut P) where
  group : Finset Th
  offers : Th → Option Offer
  recOf : Th → StepOut L
  dest : Th → TState R
  xs : Timeline Th L
  on : ∀ t ∈ group, Posted a offers t (recOf t) (dest t)
  off : ∀ t ∉ group, offers t = none
  frames : ∀ t ∈ group, Timeline.column xs t <+: stages (recOf t)
  quiet : ∀ t ∉ group, Timeline.column xs t = []

namespace Wave

variable (w : Wave a) {t : Th} {i k j : Nat}

def rs (t : Th) := if t ∈ w.group then a.rs t ++ [w.recOf t] else a.rs t

def state (t : Th) := if t ∈ w.group then w.dest t else a.s t

noncomputable def key (t : Th) (i k j : Nat) :=
  if i < (a.rs t).length then a.key t i k j else a.nextKey + Timeline.stamp w.xs t k

theorem old (t i k j) (h : i < (a.rs t).length) : w.key t i k j = a.key t i k j :=
  ite_eq_left h

theorem stamp (t k j) : w.key t (a.rs t).length k j = a.nextKey + Timeline.stamp w.xs t k :=
  ite_eq_right (lt_irrefl _)

theorem prefixes (t) : a.rs t <+: w.rs t := by
  unfold rs
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem prior (h : i < (a.rs t).length) : (w.rs t)[i]? = (a.rs t)[i]? := by
  unfold rs
  split
  · exact List.getElem?_append_left h
  · rfl

theorem next (h : t ∈ w.group) : (w.rs t)[(a.rs t).length]? = some (w.recOf t) := by
  rw [rs,ite_eq_left h,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem last {r : StepOut L} (hr : (w.rs t)[i]? = some r) (h : ¬i < (a.rs t).length) :
    i = (a.rs t).length ∧ t ∈ w.group ∧ r = w.recOf t := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  by_cases ht : t ∈ w.group
  · have he : i = (a.rs t).length := by simp only [rs,ht,ite_true,List.length_append,
      List.length_cons,List.length_nil] at hi; omega
    subst i
    exact ⟨rfl,ht,Option.some.inj (hr.symm.trans (w.next ht))⟩
  · rw [rs,ite_eq_right ht] at hi
    exact (h hi).elim

theorem prior_own (h : i < (a.rs t).length) : ownAt w.rs t i k j = ownAt a.rs t i k j := by
  simp only [ownAt,w.prior h]

theorem prior_unit (h : i < (a.rs t).length) : unitAt w.rs t i k j = unitAt a.rs t i k j := by
  simp only [unitAt,w.prior h]

theorem own_cases {x : Ev L} (hx : ownAt w.rs t i k j = some x) :
    (i < (a.rs t).length ∧ ownAt a.rs t i k j = some x) ∨
      (i = (a.rs t).length ∧ t ∈ w.group ∧ x ∈ (w.recOf t).own.flatten) := by
  by_cases h : i < (a.rs t).length
  · exact .inl ⟨h,(w.prior_own h).symm.trans hx⟩
  simp only [ownAt,Option.bind_eq_some_iff] at hx
  obtain ⟨r,hr,y,hy,hx⟩ := hx
  obtain ⟨he,ht,rfl⟩ := w.last hr h
  exact .inr ⟨he,ht,List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hy,List.mem_of_getElem? hx⟩⟩

theorem run (t) : Run (P.env t) (P.env t).start (w.rs t) (w.state t) := by
  unfold rs state
  split
  · rename_i h
    exact (a.run t).snoc (w.on t h).valid
  · exact a.run t

theorem met : P.Met w.rs := by
  refine a.met_append w.offers (fun t o ho => ?_) ?_
  · exact (w.on t (by by_contra hn; cases (w.off t hn).symm.trans ho)).named o ho
  intro t l o y
  constructor
  · rintro ⟨i,k,j,h⟩
    rcases w.own_cases h with ⟨_,hx⟩ | ⟨_,ht,hm⟩
    · exact .inl ⟨_,_,_,hx⟩
    · exact .inr (((w.on t ht).meets l o y).mp hm)
  · rintro (⟨i,k,j,h⟩ | hm)
    · have hi : i < (a.rs t).length := by
        have hh := h
        simp only [ownAt,Option.bind_eq_some_iff] at hh
        obtain ⟨_,hr,_⟩ := hh
        exact (List.getElem?_eq_some_iff.mp hr).1
      exact ⟨i,k,j,(w.prior_own hi).trans h⟩
    · have ht : t ∈ w.group := by
        by_contra hn
        have := (w.off t hn).symm.trans hm.2.1
        contradiction
      obtain ⟨row,hk,hj⟩ := List.mem_flatten.mp (((w.on t ht).meets _ _ _).mpr hm)
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hk
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hj
      exact ⟨(a.rs t).length,k,j,by simp [ownAt,w.next ht,hk,hj]⟩

theorem mono : Mono w.rs w.key := by
  intro t i k j i' k' j' x y hx hy le
  rcases w.own_cases hx with ⟨hi,hx⟩ | ⟨hi,_,_⟩
  · rw [w.old _ _ _ _ hi]
    rcases w.own_cases hy with ⟨hi',hy⟩ | ⟨rfl,_,_⟩
    · rw [w.old _ _ _ _ hi']
      exact a.mono _ _ _ _ _ _ _ _ _ hx hy le
    · rw [w.stamp]
      exact le_trans (a.key_lt (n := .own t i k j)
        (Option.isSome_iff_exists.mpr ⟨_,hx⟩)).le (Nat.le_add_right _ _)
  · rcases w.own_cases hy with ⟨hi',_⟩ | ⟨hi',_,_⟩
    · omega
    · rw [hi,hi',w.stamp,w.stamp]
      exact Nat.add_le_add_left (Timeline.stamp_mono _ _ (by omega : k ≤ k')) _

noncomputable def extended : Prefix P :=
  ⟨a.fit,w.rs,w.state,w.run,w.met,fun t i j n h => by
    rcases w.own_cases h with ⟨_,hx⟩ | ⟨_,ht,hx⟩
    · exact a.failed _ _ _ _ hx
    · exact (w.on _ ht).failed n hx,fun t r h => by
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp h
    by_cases hi : i < (a.rs t).length
    · exact a.called t r (List.mem_of_getElem? ((w.prior hi).symm.trans h))
    · obtain ⟨_,ht,rfl⟩ := w.last h hi
      exact (w.on t ht).called,
    w.key,w.mono,fun t r h => by
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp h
    by_cases hi : i < (a.rs t).length
    · exact a.placed t r (List.mem_of_getElem? ((w.prior hi).symm.trans h))
    · obtain ⟨_,ht,rfl⟩ := w.last h hi
      exact (a.next t).2 _ _ (w.on t ht).valid⟩

end Wave

/-! ## The ordered access trace at the cut through a wave

The new accesses are exactly the entries in the performed rows. The
names of all earlier events still denote the same events, including the
source and issuer names nested in a unit event. -/

omit [DecidableEq L] [Inhabited L] in
@[simp] theorem stages_length (r : StepOut L) : (stages r).length = r.own.length := by
  unfold stages
  cases r.own <;> simp

omit [DecidableEq L] [Inhabited L] in
theorem stages_flatten {r : StepOut L} (hc : r.Closed) : (stages r).flatten = steps r := by
  have h : ∀ ys : List (List (Ev L)), (ys.map (·.filterMap ownStep)).flatten =
      ys.flatten.filterMap ownStep := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.flatten_cons,List.flatten_cons,ih,List.filterMap_append]
  unfold stages steps
  cases he : r.own with
  | nil =>
    have hu : r.unit = [] := by
      by_contra hn
      obtain ⟨_,_,hx⟩ := hc.1 hn
      rw [he] at hx
      contradiction
    rw [hu]; rfl
  | cons x xs => simp only [List.flatten_cons,h,List.filterMap_append,List.append_assoc]

namespace Wave

variable (w : Wave a)

def stop (t : Th) := ((a.rs t).length,(Timeline.column w.xs t).length)

def Whole := ∀ t ∈ w.group, Timeline.column w.xs t = stages (w.recOf t)

theorem unit_start {t : Th} (h : t ∈ w.group) {u : Nat} {bs : List (Access L Nat .unit)}
    (hu : (w.recOf t).unit[u]? = some bs) : 0 < (w.recOf t).own.length := by
  obtain ⟨_,_,he⟩ := (w.on t h).valid.issueAlone (by intro e; simp [e] at hu)
  rw [he]
  exact Nat.zero_lt_succ _

theorem done_all (whole : w.Whole) (e : Node w.rs) : w.extended.done w.stop e := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init => trivial
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    by_cases hi : i < (a.rs t).length
    · exact .inl hi
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hr,row,hk,_⟩ := hx
    obtain ⟨he,ht,rfl⟩ := w.last hr hi
    exact .inr ⟨he,by rw [stop,whole t ht,stages_length]; exact (List.getElem?_eq_some_iff.mp hk).1⟩
  | unit t i u j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    by_cases hi : i < (a.rs t).length
    · exact .inl hi
    simp only [unitAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hr,bs,hu,_⟩ := hx
    obtain ⟨he,ht,rfl⟩ := w.last hr hi
    exact .inr ⟨he,by rw [stop,whole t ht,stages_length]; exact w.unit_start ht hu⟩

theorem retain {n : Name Th L} (h : Good a.rs n) :
    Good w.rs n ∧ keyOf w.key n = keyOf a.key n ∧
      P.evAt w.rs n = P.evAt a.rs n ∧
      ∀ hg, w.extended.done w.stop ⟨n,hg⟩ := by
  cases n with
  | init => exact ⟨trivial,rfl,rfl,fun _ => trivial⟩
  | own t i k j =>
    have hi : i < (a.rs t).length := by
      obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp h
      simp only [ownAt,Option.bind_eq_some_iff] at hx
      obtain ⟨_,hr,_⟩ := hx
      exact (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨by rwa [Good,w.prior_own hi],w.old _ _ _ _ hi,by rw [Prog.evAt,Prog.evAt,w.prior_own hi],
      fun _ => .inl hi⟩
  | unit t i u j =>
    have hi : i < (a.rs t).length := by
      obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp h
      simp only [unitAt,Option.bind_eq_some_iff] at hx
      obtain ⟨_,hr,_⟩ := hx
      exact (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨by rwa [Good,w.prior_unit hi],w.old _ _ _ _ hi,by rw [Prog.evAt,Prog.evAt,w.prior hi],
      fun _ => .inl hi⟩

def lift (e : Node a.rs) : Node w.rs := ⟨e.val,(w.retain e.property).1⟩

theorem renamed (y : Node a.rs) : (a.full.ev y).mapE w.lift = w.extended.full.ev (w.lift y) := by
  have h₁ := Real.evAt (P := P) (ρ := a.rank) (fun t => closed (a.run t)) y
  have h₂ := Real.evAt (P := P) (ρ := w.extended.rank) (fun t => closed (w.run t)) (w.lift y)
  have : Nonempty (Node w.rs) := ⟨⟨.init default,trivial⟩⟩
  apply map_inj (Subtype.val_injective (p := Good w.rs))
  erw [Event.mapE_mapE]
  exact Option.some.inj (h₁.symm.trans (((w.retain y.property).2.2.1).symm.trans h₂))

theorem same (e : Node a.rs) : Same a.full w.extended.full e (w.lift e) :=
  same_of_rename w.renamed e

def entries (t : Th) (k : Nat) := Entry.row t (a.rs t).length (w.recOf t) k

def Listed (x : Entry Th L) :=
  ∃ t k es, (Timeline.column w.xs t)[k]? = some es ∧ x ∈ w.entries t k

theorem at_column {t : Th} {k : Nat} {es : List (Effect L)}
    (h : (Timeline.column w.xs t)[k]? = some es) :
    t ∈ w.group ∧ (stages (w.recOf t))[k]? = some es := by
  have ht : t ∈ w.group := by
    by_contra hn
    simp [w.quiet t hn] at h
  obtain ⟨zs,hz⟩ := w.frames t ht
  exact ⟨ht,by rw [← hz,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]⟩

theorem row_key (t k j) : w.extended.key t (a.rs t).length k j =
    w.extended.key t (a.rs t).length k 0 :=
  (w.stamp t k j).trans (w.stamp t k 0).symm

theorem occurs {x : Entry Th L} (hx : w.Listed x) :
    ∃ e : Node w.rs, w.extended.done w.stop e ∧ e.val = x.1 ∧ Matches w.extended.full e x.2 := by
  obtain ⟨t,k,es,hk,hm⟩ := hx
  obtain ⟨e,he,hx⟩ := w.extended.entry (w.next (w.at_column hk).1) hm
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨e,?_,he,hx⟩
  rcases Entry.row_mem.mp hm with ⟨rfl,_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;>
    simp only [Prefix.done,he] <;> exact .inr ⟨rfl,lt⟩

theorem cover (e : Node w.rs) (hd : w.extended.done w.stop e) (hm : w.extended.full.IsMemOp e) :
    Good a.rs e.val ∨ ∃ x, w.Listed x ∧ e.val = x.1 := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init => exact .inl trivial
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    rcases hd with hi | ⟨hi,hk⟩
    · left
      rw [Good,← w.prior_own hi]
      exact hg
    · change i = (a.rs t).length at hi
      subst i
      obtain ⟨b,rfl⟩ := w.extended.own_access (e := ⟨_,hg⟩) rfl hx hm
      obtain ⟨es,he⟩ : ∃ es, (Timeline.column w.xs t)[k]? = some es :=
        ⟨_,List.getElem?_eq_getElem (show k < (Timeline.column w.xs t).length from hk)⟩
      have ht := (w.at_column he).1
      simp only [ownAt,w.next ht,Option.bind_some,Option.bind_eq_some_iff] at hx
      obtain ⟨ys,hy,hj⟩ := hx
      exact .inr ⟨(_,effect Empty.elim b),⟨t,k,es,he,
        Entry.row_mem.mpr (.inr ⟨ys,j,b,hy,hj,rfl⟩)⟩,rfl⟩
  | unit t i u j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    rcases hd with hi | ⟨hi,hk⟩
    · left
      rw [Good,← w.prior_unit hi]
      exact hg
    · change i = (a.rs t).length at hi
      subst i
      obtain ⟨es,he⟩ : ∃ es, (Timeline.column w.xs t)[0]? = some es :=
        ⟨_,List.getElem?_eq_getElem (show 0 < (Timeline.column w.xs t).length from hk)⟩
      have ht := (w.at_column he).1
      simp only [unitAt,w.next ht,Option.bind_some,Option.bind_eq_some_iff] at hx
      obtain ⟨bs,hu,hj⟩ := hx
      exact .inr ⟨(_,effect (unitRead bs) x),⟨t,0,es,he,
        Entry.row_mem.mpr (.inl ⟨rfl,u,bs,j,x,hu,hj,rfl⟩)⟩,rfl⟩

theorem past {x : Entry Th L} (hx : w.Listed x) (e : Node a.rs) :
    w.extended.rank (w.lift e) < keyRank w.rs w.key (Fintype.equivFin Th) x.1 := by
  obtain ⟨f,_,he,_⟩ := w.occurs hx
  have hg : Good w.rs x.1 := he ▸ f.property
  obtain ⟨t,k,_,_,hm⟩ := hx
  obtain ⟨eq,hn⟩ := Entry.key hm (w.row_key t k)
  apply keyRank_key (w.lift e).property hg hn
  change keyOf w.key e.val < keyOf w.key x.1
  rw [(w.retain e.property).2.1,show keyOf w.key x.1 = a.nextKey + Timeline.stamp w.xs t k from
    eq.trans (w.stamp _ _ _)]
  exact lt_of_lt_of_le (a.key_lt e.property) (Nat.le_add_right _ _)

theorem ordered :
    ∃ ys : List (Entry Th L), ys.map Prod.snd = Timeline.events w.xs ∧
      (ys.Pairwise fun x y => keyRank w.rs w.key (Fintype.equivFin Th) x.1 < keyRank w.rs w.key (Fintype.equivFin Th) y.1) ∧
      ∀ x, x ∈ ys ↔ w.Listed x := by
  apply Timeline.label w.xs _ w.entries
  · intro t k es h
    exact Entry.row_map (w.at_column h).2
  · intro t k es h
    exact Entry.order (p := w.extended) (w.next (w.at_column h).1) (w.row_key t k)
  · intro t k es u j ys hk hj lt x hx y hy
    obtain ⟨e,_,he,_⟩ := w.occurs ⟨t,k,es,hk,hx⟩
    obtain ⟨f,_,hf,_⟩ := w.occurs ⟨u,j,ys,hj,hy⟩
    have hg : Good w.rs x.1 := he ▸ e.property
    have hh : Good w.rs y.1 := hf ▸ f.property
    obtain ⟨eq,_⟩ := Entry.key hx (w.row_key t k)
    obtain ⟨eq',hn⟩ := Entry.key hy (w.row_key u j)
    apply keyRank_key hg hh hn
    rw [show keyOf w.key x.1 = _ from eq.trans (w.stamp _ _ _),
        show keyOf w.key y.1 = _ from eq'.trans (w.stamp _ _ _)]
    exact Nat.add_lt_add_left lt _

end Wave

end Lachesis.Exist
