import Proofs.Snapshot.Fp4Gemm.Told
import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Fp8Gemm.Defined.Runs

/-! # How far a view reaches

`live t` records of each thread are whole in the view: all of them where the view is of an execution, those before the thread
stops where it is of a stall. Up to a place of the head, or to the end where the loads of Tensor Memory's address are known,
every such record is its slot's. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- What it says of the records below: they are whole, and a returned meeting counted every lane. -/
structure Heard (v : View ℓ runs G) (live : Thread ℓ → Nat) : Prop where
  le : ∀ t, live t ≤ (runs t).length
  /-- Their events are in the view. -/
  whole : ∀ t m, m < live t → ∀ k j ev, ownAt runs t m k j = some ev → ∃ e, v.name e = .own t m k j
  /-- A lane that offered to one of their meetings had come that far. -/
  came : ∀ t m, m < live t → ∀ r l o ins, (runs t)[m]? = some r → MeetR r l o ins →
    ∀ t' i r' o' ins', (runs t')[i]? = some r' → MeetR r' l o' ins' → i ≤ live t'
  source : ∀ t m, m < live t → ∀ l o ins, ownAt runs t m 0 0 = some (.meet l o ins) →
    (∃ w, ownAt runs t m 1 0 = some (.acc ⟨[l],.read .weak (.wait (.reached ((ℓ.prog program).env t).peers)) w⟩)) →
    (ins 0 = none → ((v.run t).st (m+1)).fault = true) → (ins 0).isSome

structure Reach (v : View ℓ runs G) (live : Thread ℓ → Nat) : Prop extends Heard v live where
  /-- The view goes no further than the record a thread stops at, plain accesses aside. -/
  near : ∀ e t m, (v.name e).record = some (t,m) → m ≤ live t ∨ G.IsThread e ∧ ¬G.obj e
  /-- A store issued past that record is of the epilogue's stages. -/
  stray : ∀ e t m l, (v.name e).record = some (t,m) → live t < m → G.Writes e → G.In e l → ∃ o, 1024 ≤ o ∧ o < 33792 ∧ l = octet t.1.val o

/-- The place where a thread loads Tensor Memory's address; a loader has none. -/
def loads (t : Thread ℓ) : Spot := ⟨0,0,0,0,if kind t = 4 then 379 else 645⟩

variable {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}

/-- Lanes of a warp hold a place alike. -/
def Alike (p : Thread ℓ → Spot) (wins : Thread ℓ → Bool) : Prop := ∀ t t' : Thread ℓ, t.1.val = t'.1.val → t.2.val / 32 = t'.2.val / 32 →
  p t = p t' ∧ ((∃ a ∈ tape t (wins t), a.spot = p t) ↔ ∃ a ∈ tape t' (wins t'), a.spot = p t')

/-- Up to a place that a warp's lanes hold alike, the records are known. -/
theorem Heard.known (R : Heard v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) {p : Thread ℓ → Spot} (alike : Alike p wins)
    (handle : Handled v (fun t => min (live t) (upTo (p t) (tape t (wins t)))) wins) :
    Known v wins fun t => min (live t) (upTo (p t) (tape t (wins t))) where
  won := won
  live t := (Nat.min_le_left _ _).trans (R.le t)
  inside t := (Nat.min_le_right _ _).trans upTo_le
  whole t m hm j ev at' := R.whole t m (by omega) 0 j ev at'
  handle := handle
  source t m hm := R.source t m (by omega)
  reach := by
    intro t m c hm hc meets t' cta warp i r o ins row cnt theirs r₀ o₀ ins₀ row₀ mine
    have same : ((ℓ.prog program).env t').meet ((v.run t').st i).meets = ((ℓ.prog program).env t).meet (tally (tape t (wins t)) m) := by
      rw [cnt,Warp.env_meet,Warp.env_meet,cta,warp]
    rw [same] at theirs
    have far := R.came t m (by omega) r₀ _ o₀ ins₀ row₀ mine t' i r o ins row theirs
    obtain ⟨c',hc',spot,_⟩ := same_beats (win' := wins t') n h cta warp _ _ (tally_at hc meets)
    obtain ⟨m',hm',tal,meets'⟩ := tally_find hc'
    obtain ⟨eq,has⟩ := alike t t' cta warp
    rw [eq] at has
    have here : m < upTo (p t') (tape t (wins t)) := by rw [← eq]; omega
    have lt := upTo_alike (tape_sorted t (wins t)) (tape_sorted t' (wins t')) has hc hm' spot here
    by_cases le : i ≤ upTo (p t') (tape t' (wins t'))
    · exact .inl (by omega)
    · exact .inr ⟨m',by omega,c',hm',meets',tal⟩

/-- In an execution of all the records nothing is cut off. -/
theorem Reach.full (v : View ℓ runs G) (h : Host ℓ) (events : (ℓ.prog program).Executes runs G) (all : Total (ℓ.prog program) runs v.name) :
    Reach v fun t => (runs t).length where
  le _ := le_rfl
  whole t m _ k j ev at' := all (.own t m k j) (by simp [Prog.evAt,at'])
  came _ _ _ _ _ _ _ _ _ t' i r' _ _ row _ := (List.getElem?_eq_some_iff.mp row).1.le
  near e t m pos := .inl (v.index.record pos).le
  stray e t m _ pos lt := (Nat.lt_irrefl _ (lt.trans (v.index.record pos))).elim
  source := by
    intro t m _ l o ins meet ⟨w,wait⟩ _
    obtain ⟨r,row,at'⟩ := Option.bind_eq_some_iff.mp meet
    have valid := offer_valid (x := v.run t) row ⟨0,0,at'⟩
    obtain ⟨_,_,_,_,facts⟩ := stepFacts valid
    obtain ⟨_,_,loc,_⟩ := facts.meet _ _ _ ⟨0,0,at'⟩
    rw [Warp.env_meet] at loc
    subst loc
    have whole : ℓ.nthreads % 32 = 0 := by rw [h.threads]
    rw [Warp.peers whole] at wait
    obtain ⟨_,hb⟩ := events.own_event wait
    exact instance_full whole v.issued v.met events.upTo (covered events) v.admitted meet hb 0

/-- The elections pick one lane of each warp. -/
structure Picks (wins : Thread ℓ → Bool) : Prop where
  one : ∀ t t' : Thread ℓ, t.1.val = t'.1.val → t.2.val / 32 = t'.2.val / 32 → wins t → wins t' → t = t'
  some' : ∀ t : Thread ℓ, ∃ t' : Thread ℓ, t'.1.val = t.1.val ∧ t'.2.val / 32 = t.2.val / 32 ∧ wins t'

theorem picks (h : Host ℓ) (win : Nat → Nat → Fin 32) : Picks (ℓ := ℓ) fun t => t.2.val % 32 == (win t.1 (t.2.val / 32)).val where
  one t t' cta warp a b := by
    simp only [beq_iff_eq] at a b
    rw [← cta,← warp] at b
    exact Prod.ext (Fin.ext cta) (Fin.ext (by omega))
  some' t := by
    have := t.2.isLt; have hn := h.threads; have lt := (win t.1 (t.2.val / 32)).isLt
    have eq : (32 * (t.2.val / 32) + (win t.1 (t.2.val / 32)).val) / 32 = t.2.val / 32 := by omega
    refine ⟨(t.1,⟨32 * (t.2.val / 32) + (win t.1 (t.2.val / 32)).val,by omega⟩),rfl,eq,?_⟩
    simp only [beq_iff_eq]
    rw [eq]; omega

/-- A view of an execution, with the lanes its elections pick. -/
theorem View.of (h : Host ℓ) (events : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (met : (ℓ.prog program).Met runs)
    (issued : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t))
    (w : ∀ t, Trace ((ℓ.prog program).env t) (runs t)) (s : ∀ t, (w t).st 0 = ((ℓ.prog program).env t).start) :
    ∃ v : View ℓ runs G, Total (ℓ.prog program) runs v.name ∧ v.run = w ∧ ∃ wins, Elections ℓ program runs wins ∧ Picks wins := by
  obtain ⟨name,index,all⟩ := Index.full events
  obtain ⟨win,won⟩ := Warp.issued_winners issued met
  exact ⟨⟨name,index,all.units,w,s,met,issued,ad⟩,all,rfl,_,won,picks h win⟩

/-- No place lies in a fourth part. -/
theorem nowhere (t : Thread ℓ) (win : Bool) : ¬∃ a ∈ tape t win, a.spot = ⟨3,0,0,0,0⟩ := by
  rintro ⟨a,ha,e⟩
  obtain ⟨_,_,S,_,_,_,_,_,rfl⟩ := tape_slot ha
  cases S <;> cases e

/-- The kernel's records are all on their tapes, once the loads of the address are known. -/
theorem Heard.good (R : Heard v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v)
    (handle : Handled v live wins) :
    ∀ t m (c : Slot), m < live t → (tape t (wins t))[m]? = some c → c.Good (v.run t) m := by
  have K := R.known n h won (p := fun _ => ⟨3,0,0,0,0⟩)
    (fun t t' _ _ => ⟨rfl,iff_of_false (nowhere _ _) (nowhere _ _)⟩) fun t m c hm => handle t m c (hm.trans_le (Nat.min_le_left ..))
  intro t m c hm hc
  refine K.good n h steps fetch t m c (lt_min hm ?_) hc
  rw [upTo_none (nowhere t (wins t))]
  exact (List.getElem?_eq_some_iff.mp hc).1

section
set_option maxRecDepth 100000
theorem Role.Ok.loads {r : Role} (ok : r.Ok) : (r.w == 5 ||
    r.legs.head.log.any fun a => a.pc == if r.w = 4 then 379 else 645) = true := by
  by_roles ok
theorem Role.Ok.none {r : Role} (ok : r.Ok) : (r.w != 5 || r.legs.head.log.all fun a => a.pc != 645) = true := by
  by_roles ok
/-- The address is loaded in the head, once. -/
theorem Role.Ok.once {r : Role} (ok : r.Ok) : (r.legs.logs.tail.all fun l => l.log.all fun a => !handles.contains a.pc) = true ∧
    (r.legs.head.log.all fun a => !handles.contains a.pc || a.pc == if r.w = 4 then 379 else 645) = true := by
  constructor
  · by_roles ok
  by_roles ok
end

theorem handle_spot {t : Thread ℓ} {win : Bool} {c : Slot} (hc : c ∈ tape t win) (line : c.spot.pc ∈ handles) : c.spot = loads t := by
  obtain ⟨rest,first⟩ := (Host.kind_role t win).once
  obtain ⟨_,_,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  simp only [Entry.slot,(S.one a.pc).1] at line ⊢
  cases S with
  | head =>
    have := List.all_eq_true.mp first a ha
    simp only [List.contains_iff_mem.mpr line,Bool.not_true,Bool.false_or,beq_iff_eq] at this
    rw [this]; rfl
  | _ =>
    have := List.all_eq_true.mp (List.all_eq_true.mp rest _ (by simp [Legs.logs])) a ha
    simp only [List.contains_iff_mem.mpr line,Bool.not_true,Bool.false_eq_true] at this

theorem loads_at (t : Thread ℓ) (win : Bool) : (∃ a ∈ tape t win, a.spot = loads t) ↔ kind t ≠ 5 := by
  have ok := Host.kind_role t win
  constructor
  · rintro ⟨a,ha,e⟩ five
    obtain ⟨_,_,S,b,hb,_,_,_,rfl⟩ := tape_slot ha
    have none' := ok.none
    rw [show (role t win).w = 5 from five] at none'
    simp only [bne_self_eq_false,Bool.false_or,List.all_eq_true] at none'
    cases S with
    | head =>
      have line : b.pc = 645 := by simpa [loads,five,Entry.slot] using congrArg Spot.pc e
      simpa [line] using none' b hb
    | _ => cases e
  · intro ne
    have := ok.loads
    simp only [role,Bool.or_eq_true,beq_iff_eq,ne,false_or,List.any_eq_true] at this
    obtain ⟨b,hb,line⟩ := this
    refine ⟨_,Nest.mem_tape.mpr (.inl (List.mem_map.mpr ⟨b,hb,rfl⟩)),?_⟩
    simp only [Entry.slot,loads,line]; rfl

theorem loads_alike (wins : Thread ℓ → Bool) : Alike loads wins := fun t t' cta warp => by
  obtain ⟨_,ek,_⟩ := role_eq cta warp
  exact ⟨by rw [loads,loads,ek],by rw [loads_at,loads_at,ek]⟩

/-- Before a thread loads the address, nothing needs to be known of it. -/
theorem Heard.early (R : Heard v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v) :
    ∀ t m (c : Slot), m < live t → c.spot < loads t ∨ kind t = 5 → (tape t (wins t))[m]? = some c → c.Good (v.run t) m := by
  have K := R.known n h won (loads_alike wins) (by
    intro t m c lt hc _ line
    replace lt := lt.trans_le (Nat.min_le_right ..)
    have mem := List.mem_of_getElem? hc
    have spot := handle_spot mem line
    exact (Spot.irrefl _ (spot ▸ (upTo_lt (tape_sorted t (wins t)) hc ⟨c,mem,spot⟩).mp lt)).elim)
  intro t m c hm lt hc
  refine K.good n h steps fetch t m c (lt_min hm ?_) hc
  by_cases five : kind t = 5
  · rw [upTo_none fun e => (loads_at t (wins t)).mp e five]; exact (List.getElem?_eq_some_iff.mp hc).1
  · exact (upTo_lt (tape_sorted t (wins t)) hc ((loads_at t (wins t)).mpr five)).mpr (lt.resolve_right five)

end Lachesis.Fp4
