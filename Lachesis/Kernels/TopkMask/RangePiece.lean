import Kernels.TopkMask.Schedule
import Kernels.TopkMask.RangeLinks
import Kernels.TopkMask.RangePivot

/-! # The output segment of each turn

The copy path starts with its output pass. On the selection path this
pass is the last part of the turn, after an actual read of the pivot
in the block. Its length depends only on the thread's visits. -/

namespace Lachesis.TopkMask
open Front Exec VectorPass

variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
    {n m r pc i j k o : Nat} {x : Ev (Option Nat × Loc)} {z : Record}

namespace History.Word

theorem first (h : H.Word E t 3 o) : H.X.In E (none,.heap (memory t.1.val 3) o) :=
  (h.mem _).mpr ⟨0,by decide,rfl⟩

theorem output_disjoint (h : H.Word E t 3 o) (hs : H.StateWrite E t) : False := by
  obtain ⟨_,_,_,w⟩ := hs
  obtain ⟨_,_,eq⟩ := (w.mem _).mp h.first
  have e := (Loc.heap.inj (Prod.mk.inj eq).2).1
  exact (by decide : (0:Nat) ≠ 3) ((memory_eq (by decide) (by decide)).mp e).1

theorem output_eq {o' : Nat} (h : H.Word E t 3 o) (h' : H.Word E t 3 o') : o = o' := by
  obtain ⟨_,_,a⟩ := (h.mem _).mp h'.first
  obtain ⟨_,_,b⟩ := (h'.mem _).mp h.first
  have := (Loc.heap.inj (Prod.mk.inj a).2).2
  have := (Loc.heap.inj (Prod.mk.inj b).2).2
  omega

end History.Word

namespace Turn

/-- A physical read of the block-local pivot at the head of the
masking pass returned the selected key. -/
def Pivot (t : S.Thread) (r p : Nat) (a : Turn) : Prop :=
  ∀ pre last y, a.actions = pre ++ last → Lane.Mask t r (a.meets+104) last →
    last[0]? = some (585,Action.reads [Lane.sharedWord t 2048] y) → y.own 0 = .num (key p)

theorem pivot_of {a : Turn} {pre last : Actions} {y : Told} {p : Nat}
    (shape : a.actions = pre ++ last) (hm : Lane.Mask t r (a.meets+104) last)
    (hit : last[0]? = some (585,Action.reads [Lane.sharedWord t 2048] y))
    (value : y.own 0 = .num (key p)) : a.Pivot t r p := by
  intro pre' last' y' shape' hm' hit'
  exact (hm'.pivot_reply hm (shape'.symm.trans shape) hit' hit).trans value

def outputStart (t : S.Thread) (a : Turn) :=
  if a.ordinary t then a.actions.length - 2 * count t else 0

/-- No subevent of a record in this part of a turn can be a write
to the output allocation. -/
def Outside (t : S.Thread) (xs : Actions) : Prop :=
  ∀ {H : History S} {E : H.E} {o n k j pc : Nat} {x} {z : Record}, H.Word E t 3 o →
    H.X.ev E = .own t (t,n) k x → (pc,z) ∈ xs → (z.own[k]?).bind (·[j]?) = some x → False

private theorem before_mask {a : Turn} {u : Replies} {first rest : Actions}
    {passes : Nat → Actions}
    (hr : r < rows S.launches[t.1].ℓ) (hf : Setup.Start t a.value a.phase a.meets first)
    (hp : ∀ d < 4, Radix.Pass t i a.phase d (a.meets+4+25*d) (passes d))
    (localOnly : Outside t rest) :
    Outside t (Stage.script t r Script.finish a.meets u ++ first ++
      (List.range 4).flatMap passes ++ rest) := by
  intro H E o n k j pc x z hw he hit own
  have hg := H.heap_global (memory t.1.val 3) o
  simp only [List.mem_append] at hit
  rcases hit with ((h|h)|h)|h
  · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp h
    exact (History.Allowed.of_stage hw.first hg he hr hi own).no_write hw.writes
  · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp h
    exact hw.output_disjoint ((History.Allowed.of_start (.inr hw.writes) hw.first hg he hf hi own).write hw.writes)
  · obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
    exact hw.output_disjoint ((History.Allowed.of_pass (.inr hw.writes) hw.first hg he
      (hp d (List.mem_range.mp hd)) h own).write hw.writes)
  · exact localOnly hw he h own

theorem segment {a : Turn} (hr : r < rows S.launches[t.1].ℓ) (shape : a.Correct t i r) :
    ∃ pre out post f ld st u, a.actions = pre ++ out ++ post ∧
      pre.length = a.outputStart t ∧ Outside t pre ∧ Outside t post ∧
      Outputs t r f ld st u out ∧ (∀ x < 2^32, f x < 2^32) ∧
      ∀ p, (a.ordinary t → p < 2^32 ∧ a.Pivot t r p) →
        ∀ x, f x = if a.ordinary t then mask x p else x := by
  unfold Correct at shape
  split at shape
  next h =>
    obtain ⟨v,first,passes,last,hf,hp,hm,eq⟩ := shape
    obtain ⟨y,b,u,rest,get,tail,localOnly⟩ := hm.contents
    let q := Radix.unkey ((y.own 0).loaded 4 (b.num 0) % 2^32)
    let before := Stage.script t r Script.finish a.meets v ++ first ++ (List.range 4).flatMap passes
    have out := Lane.outputs t r q (a.meets+104+7) u
    have dec : a.actions = before ++ rest ++
        Lane.masked t r q Script.finish 0 (a.meets+104+7) u := by
      rw [eq,tail,← List.append_assoc]
    refine ⟨before ++ rest,_,[],_,_,_,u,by rw [List.append_nil]; exact dec,?_,
      before_mask hr hf hp ?_,?_,out,mask_bound q,?_⟩
    · simp only [outputStart,ite_eq_left h,dec,List.length_append,out.size,Nat.add_sub_cancel]
    · intro H E _ _ _ _ _ _ _ hw he hit own
      exact localOnly hw.first (H.heap_global _ _) he hit own
    · intro _ _ _ _ _ _ _ _ _ _ _ hit
      cases hit
    · intro p pivot x
      obtain ⟨hp,actual⟩ := pivot h
      have load : last[0]? = some (585,Action.reads [Lane.sharedWord t 2048] y) := by
        rw [tail,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get]
      have keyEq := actual before last y eq hm load
      have back : q = p := by
        unfold q
        rw [keyEq,Val.loaded,Nat.mod_eq_of_lt (Radix.key_lt _),Nat.mod_eq_of_lt (Radix.key_lt _),
          Radix.unkey_key hp]
      rw [ite_eq_left h,back]
  next h =>
    obtain ⟨u,last,hh,eq⟩ := shape
    refine ⟨[],_,last,_,_,_,u,by rw [List.nil_append]; exact eq,
      by rw [outputStart,ite_eq_right h]; rfl,?_,?_,Copy.outputs t r a.meets u,
      fun _ hx => hx,?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ hit
      cases hit
    · intro H E o _ _ _ _ _ _ hw he hit own
      obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp hit
      exact hw.output_disjoint ((History.Allowed.of_handoff (.inr hw.writes) hw.first
        (H.heap_global _ _) he hh hi own).write hw.writes)
    · intro p _ x
      rw [ite_eq_right h]
      rfl

end Turn
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Turn.segment
