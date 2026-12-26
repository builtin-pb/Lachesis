import Proofs.Exist.Parking
import Proofs.Exist.Uniform

/-!
# The active offers at a whole-record cut

Collect the operands independently of the meeting instance and
the memory. An extension of a few warps restricts this map of offers.
No instance of a participating warp changes under that restriction.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P}

structure Frontier (a : Cut P) where
  crew : Finset Th
  instr : Th → Instr R
  arg : Th → Nat
  present : ∀ t ∈ crew, Lane.Present a t (instr t) (arg t)
  ready : ∀ t ∈ crew, ∀ ins (M : Mem L),
    Lane.Prepared P (P.env t) (a.s t) (instr t) (arg t) ins M

namespace Frontier

variable (F : Frontier a) {t u : Th}

noncomputable def lanes (t : Th) := (F.crew.filter fun u => a.slot u = a.slot t).toList

theorem nodup (t) : (F.lanes t).Nodup := Finset.nodup_toList _

theorem mem : u ∈ F.lanes t ↔ u ∈ F.crew ∧ a.slot u = a.slot t := by
  simp [lanes]

theorem self (ht : t ∈ F.crew) : t ∈ F.lanes t := F.mem.mpr ⟨ht,rfl⟩

theorem slot (t u) (hu : u ∈ F.lanes t) : a.slot u = a.slot t := (F.mem.mp hu).2

theorem named (t u) (hu : u ∈ F.lanes t) : a.Named u := (F.present u (F.mem.mp hu).1).named

theorem size (t) : (F.lanes t).length ≤ (P.env t).peers (a.mask t) := by
  rcases warp_lanes (F.nodup t) (F.slot t) (F.named t) with h | ⟨_,h,_⟩
  · exact h.le
  · exact h.ge

/-- Every launched lane that the slot's membermask names is at it. -/
def Full (t : Th) := (P.env t).peers (a.mask t) = (F.lanes t).length

theorem full (ht : F.Full t) :
    (∀ u, Warp P u t → (a.mask t).testBit (P.env u).lane → u ∈ F.lanes t) ∧
    (a.mask t = Lachesis.full → (∃ v ∈ F.lanes t, ∀ u ∈ F.lanes t, (P.env u).leads = true ↔ u = v) ∧
      ((F.lanes t).map fun u => weight (P.env u)).sum = 32) := by
  rcases warp_lanes (F.nodup t) (F.slot t) (F.named t) with h | ⟨h,_,rest⟩
  · exact (h.ne ht.symm).elim
  · exact ⟨h,rest⟩

/-- A lane that a full slot's membermask names is at the slot. -/
theorem whole (h : F.Full t) (u) (hu : u ∈ F.lanes t) (v) (hv : Warp P v u) (hn : (a.mask u).testBit (P.env v).lane) :
    v ∈ F.lanes t ∧ a.slot v = a.slot u := by
  have eq := F.slot _ _ hu
  have warp := a.warp eq
  have mem := (F.full h).1 v ⟨hv.1.trans warp.1,hv.2.trans warp.2⟩ ((a.slot_iff.mp eq).1 ▸ hn)
  exact ⟨mem,(F.slot _ _ mem).trans eq.symm⟩

def offers (t : Th) : Option Offer :=
  if t ∈ F.crew then some ⟨(a.s t).pc,F.arg t⟩ else none

noncomputable def instanceAt (t : Th) := a.gather F.offers (a.slot t)

theorem offered (ht : t ∈ F.crew) :
    F.instanceAt t (P.env t).lane = some ⟨(a.s t).pc,F.arg t⟩ :=
  (a.gather_iff _).mpr ⟨t,rfl,rfl,ite_eq_left ht⟩

noncomputable def Good (t : Th) := Lane.Good a t (F.instr t) (F.arg t) (F.instanceAt t)

def duty (t : Th) := Lane.duty (P.env t) (a.s t) (F.arg t) (F.instr t)

theorem uniform (hc : Counts P) (ht : t ∈ F.crew) (hu : u ∈ F.crew)
    (eq : a.slot t = a.slot u) (yes : F.Good t) :
    F.Good u ∧ Lane.tick (F.instr t) = Lane.tick (F.instr u) ∧ F.duty t = F.duty u := by
  have h : F.instanceAt u = F.instanceAt t := congrArg (a.gather F.offers) eq.symm
  have ho := F.offered hu
  rw [h] at ho
  unfold Good
  rw [h]
  exact Lane.uniform hc eq (F.present _ ht) (F.present _ hu) (F.offered ht) ho yes

theorem posted (ht : t ∈ F.crew) {pre ys r z}
    (h : Lane.Made (P.env t) (a.s t) (F.arg t) (F.instanceAt t) pre ys r z) :
    Posted a F.offers t r z := by
  refine ⟨h.valid,fun _ _ => (F.present _ ht).named,fun l o y => ?_,fun _ he => (h.failed _ he).elim,h.called⟩
  rw [h.meets,offers,ite_eq_left ht,Option.some.injEq]
  change l = a.slot t ∧ _ ↔ _
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

/-- A warp that fails its checks may do so at the meeting itself, even
when other lanes are absent. A returning warp needs every launched lane
that its membermask names. -/
def Result (t : Th) (r : StepOut L) (z : TState R) :=
  r.fails = true ∨
    (F.Good t ∧ z.meets = (a.s t).meets + 1 ∧ z.clu = (a.s t).clu + Lane.tick (F.instr t))

def Served (t : Th) (ys : List (List (Effect L))) :=
  ∃ r z, Posted a F.offers t r z ∧ ys = stages r ∧ F.Result t r z

theorem finish (geo : Basis P) (hc : Counts P) {us : List Th}
    (nonempty : us ≠ []) (active : ∀ t ∈ us, t ∈ F.crew)
    (together : ∀ t ∈ us, ∀ u ∈ F.crew, a.slot t = a.slot u → u ∈ us)
    (whole : ∀ t ∈ us, F.Good t → ∀ u, Warp P u t → (a.mask t).testBit (P.env u).lane → u ∈ us ∧ a.slot u = a.slot t)
    (xs : Timeline Th L) (scan : Scan P.space a.memory (Timeline.events xs))
    (credit : Cut.Credit P ((Timeline.events xs).foldl Effect.advance a.memory))
    (served : ∀ t ∈ us, F.Served t (Timeline.column xs t))
    (out : ∀ t ∉ us, Timeline.column xs t = []) : Grows a ∨ Faults a := by
  let offer (u : Th) : Option Offer := if u ∈ us then F.offers u else none
  have instance_eq (t) (ht : t ∈ us) : a.gather F.offers (a.slot t) = a.gather offer (a.slot t) := by
    funext q
    apply Option.eq_of_eq_some
    intro o
    rw [a.gather_iff,a.gather_iff]
    constructor
    · rintro ⟨u,h,hl,ho⟩
      have hu : u ∈ F.crew := by by_contra hn; simp [offers,hn] at ho
      exact ⟨u,h,hl,(ite_eq_left (together t ht u hu h.symm)).trans ho⟩
    · rintro ⟨u,h,hl,ho⟩
      unfold offer at ho
      split at ho
      · exact ⟨u,h,hl,ho⟩
      · contradiction
  have all (t) : ∃ r z, t ∈ us →
      Posted a offer t r z ∧ Timeline.column xs t = stages r ∧ F.Result t r z := by
    by_cases ht : t ∈ us
    · obtain ⟨r,z,hp,he,hr⟩ := served t ht
      refine ⟨r,z,fun _ => ⟨⟨hp.valid,fun o ho => hp.named o ((ite_eq_left ht).symm.trans ho),?_,hp.failed,hp.called⟩,he,hr⟩⟩
      intro l o y
      rw [hp.meets]
      refine and_congr_right (fun eq => ?_)
      subst l
      rw [instance_eq t ht,show offer t = F.offers t from ite_eq_left ht]
    · exact ⟨⟨[],[]⟩,a.s t,fun h => (ht h).elim⟩
  choose r z h using all
  let w : Wave a := {
    group := us.toFinset
    recOf := r
    dest := z
    offers := offer
    xs := xs
    on := fun t ht => (h t (List.mem_toFinset.mp ht)).1
    off := fun t ht => ite_eq_right (mt List.mem_toFinset.mpr ht)
    frames := fun t ht => by rw [(h t (List.mem_toFinset.mp ht)).2.1]
    quiet := fun t ht => out t (mt List.mem_toFinset.mpr ht) }
  have ends : w.Whole := fun t ht => (h t (List.mem_toFinset.mp ht)).2.1
  have taken (t) (ht : t ∈ us) : w.state t = z t := ite_eq_left (List.mem_toFinset.mpr ht)
  have idle (t) (ht : t ∉ us) : w.state t = a.s t := ite_eq_right (mt List.mem_toFinset.mp ht)
  by_cases fault : ∃ t ∈ us, (r t).fails = true
  · obtain ⟨t,ht,hf⟩ := fault
    exact .inr ⟨w,(w.whole_answers scan ends).1,t,r t,
      List.mem_of_getElem? (w.next (List.mem_toFinset.mpr ht)),hf⟩
  have good (t) (ht : t ∈ us) := ((h t ht).2.2).resolve_left fun hh => fault ⟨t,ht,hh⟩
  have cl : w.Clocks := by
    constructor
    · intro t u warp
      -- A cluster arrival or wait takes the whole warp.
      have turn (v x) (hv : v ∈ us) (busy : Lane.tick (F.instr v) ≠ 0) (hx : Warp P x v) :
          x ∈ us ∧ Lane.tick (F.instr x) = Lane.tick (F.instr v) := by
        have all := (F.present _ (active _ hv)).whole (.inr busy)
        obtain ⟨hx,slot⟩ := whole _ hv (good _ hv).1 x hx (all ▸ full_names _)
        exact ⟨hx,(F.uniform hc (active _ hv) (active _ hx) slot.symm (good _ hv).1).2.1.symm⟩
      have clu (v) : (w.state v).clu = (a.s v).clu + if v ∈ us then Lane.tick (F.instr v) else 0 := by
        by_cases hv : v ∈ us
        · rw [taken _ hv,(good _ hv).2.2,ite_eq_left hv]
        · rw [idle _ hv,ite_eq_right hv]; rfl
      rw [clu,clu,a.clocks _ _ warp]
      congr 1
      by_cases ht : t ∈ us ∧ Lane.tick (F.instr t) ≠ 0
      · obtain ⟨hu,eq⟩ := turn t u ht.1 ht.2 ⟨warp.1.symm,warp.2.symm⟩
        rw [ite_eq_left ht.1,ite_eq_left hu,eq]
      by_cases hu : u ∈ us ∧ Lane.tick (F.instr u) ≠ 0
      · obtain ⟨ht',eq⟩ := turn u t hu.1 hu.2 warp
        exact (ht ⟨ht',eq ▸ hu.2⟩).elim
      split <;> split <;> simp_all
    · intro t
      by_cases ht : t ∈ us
      · rw [taken _ ht,(good _ ht).2.1]; exact Nat.le_succ _
      · rw [idle _ ht]
    · intro t ht _ _ _ _ _ _ v warp named
      have ht' := List.mem_toFinset.mp ht
      obtain ⟨hv,slot⟩ := whole _ ht' (good _ ht').1 v warp named
      rw [taken _ hv,(good _ hv).2.1,(a.sync slot).1]
      exact Nat.lt_succ_self _
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil us nonempty
  exact .inl ⟨w,⟨t,List.mem_toFinset.mpr ht⟩,w.advance geo scan ends cl (fun _ => credit)⟩

end Frontier

/-! ## A warp past its internal waits

Describe a lane by the tails it can still accept. The performed column
and the number of original stages to drop identify the same boundary,
whether the lane issued work before it met or not. -/

namespace Frontier

variable {F : Frontier a} {t : Th} {pre : List (List (Effect L))} {ys : List (List (Ev L))}

/-- The remaining tail can be appended to the stages already scanned. -/
def After (F : Frontier a) (t : Th) (pre : List (List (Effect L))) (ys : List (List (Ev L))) :=
  ∃ r z, Posted a F.offers t r z ∧ stages r = pre ++ Lane.rows ys ∧
    (∃ xs, xs.length = pre.length ∧ r.own = xs ++ ys) ∧ F.Result t r z

theorem After.served (h : F.After t pre ys) : F.Served t (pre ++ Lane.rows ys) := by
  obtain ⟨r,z,hp,he,_,hr⟩ := h
  exact ⟨r,z,hp,he.symm,hr⟩

theorem After.park {k : Nat} {N : Mem L} {zone : Set L}
    (h : F.After t pre ys)
    (stall : ∀ Z : Mem L, Retains P zone N Z → Stalled P.space Z ⟨ys,[]⟩ k) :
    let col := pre ++ (Lane.rows ys).take k
    ∃ r z, Posted a F.offers t r z ∧ col <+: stages r ∧
      ∀ Z : Mem L, Retains P zone N Z → Stalled P.space Z r col.length := by
  obtain ⟨r,z,hp,he,hd,_⟩ := h
  refine ⟨r,z,hp,?_,?_⟩
  · rw [he]
    exact ⟨(Lane.rows ys).drop k,by simp [List.append_assoc]⟩
  · intro Z ret
    obtain ⟨xs,len,cut⟩ := hd
    have st := stall Z ret
    have lt : k < ys.length := st.lt
    rw [List.length_append,List.length_take,Lane.rows,List.length_map,Nat.min_eq_left lt.le,← len]
    exact st.prefix cut

def Synced (F : Frontier a) (us : List Th) (M : Mem L) :=
  ∃ xs : Timeline Th L,
    let N := (Timeline.events xs).foldl Effect.advance M
    Scan P.space M (Timeline.events xs) ∧
    (∀ l, ¬Cell P l → (∀ u ∈ us, l ≠ a.slot u) → N l = M l) ∧
    (∀ u ∈ us, (N (a.slot u)).2 = .arrived ((P.env u).peers (a.mask u)) ∧
      Lane.Tail P (P.env u) (a.s u) (F.After u (Timeline.column xs u)) (F.duty u)) ∧
    (∀ u ∉ us, Timeline.column xs u = [])

end Frontier

end Lachesis.Exist
