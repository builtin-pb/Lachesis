import Kernels.DeepSeekRouter.Reply

/-! # Offers at the cut are fixed before the answer

Include the two halves of a reduction key. Unlike a shuffle source,
the reduction's operand need not be checked by the other lanes. -/

namespace Lachesis.Router.Meet
open Front Warp

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
  {s z : Flow.State} {l : Location} {r : Record} {o : Offer} {ins : Offers}

private theorem contribution {e : Env Reg Location} {i : Instr Reg} {x : Nat}
    {ord ok : Bool} {y : Told} {p : Pick} {tail : List (List (Ev Location))}
    {post : Option Flow.State}
    (h : meetStep e s i x ord y p tail post ok = some (r,z))
    (quiet : ∀ st ∈ tail, ∀ l o ins, Ev.meet l o ins ∉ st)
    (hit : MeetR r l o ins) : x = o.arg := by
  obtain ⟨_,h,_⟩ := meetStep_read h
  obtain ⟨st,hs,hx⟩ := hit.mem
  have shapes : st = [meetEv e s (i.maskAt e s) x y.ins] ∨
      st ∈ syncEvs e s (i.maskAt e s) x ord y ∨ st ∈ tail ∨ st = [.fail] := by
    rw [← h] at hs
    cases post <;> cases hk : MeetOk s y.ins && ok <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some,
        StepOut.fail,List.mem_append,List.mem_singleton] at hs <;> tauto
  rcases shapes with rfl|hs'|ht|rfl
  · obtain ⟨_,rfl,_⟩ := Ev.meet.inj (List.mem_singleton.mp hx)
    rfl
  · simp [syncEvs] at hs'
    rcases hs' with rfl|rfl <;> simp [meetEv] at hx
    obtain ⟨_,rfl,_⟩ := hx
    rfl
  · exact (quiet st ht _ _ _ hx).elim
  · simp at hx

private def operand (e : Env Reg Location) (s : Flow.State) (i : Instr Reg) :=
  if checkedI i then argOf e s i else
    match i with
    | .redux _ _ _ a _ => (s.val e a).map (· % 2^32)
    | .vote _ _ a neg _ => (s.val e a).map fun v => if (v != 0) != neg then 1 else 0
    | _ => some 0

set_option maxHeartbeats 1200000 in
theorem fixed (H : History g S A B) {b i}
    (lineAt : (S.prog.env t).code[s.pc]? = some (b,i))
    (v : Valid (S.prog.env t) s r z) (hit : MeetR r l o ins) :
    operand (S.prog.env t) s i = some o.arg := by
  obtain ⟨b',i',hl,facts⟩ := stepFacts v
  rw [lineAt] at hl
  cases hl
  obtain ⟨hm,hg,_,_,arg,_⟩ := facts.meet l o ins hit
  unfold operand
  split
  · exact arg ‹_›
  rename_i notChecked
  rw [Valid,lineAt] at v
  obtain ⟨u,c,h⟩ := v
  simp only [step,hg,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at h
  rcases line H lineAt with hi|hi|hi
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    exact (notChecked rfl).elim
  all_goals cases i <;> cases hi <;> try contradiction
  all_goals simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  all_goals repeat' obtain ⟨_,_,h⟩ := h
  all_goals
    have c := contribution h (by simp) hit
    rw [← c]
  all_goals simp_all only [Option.map_some]

end Lachesis.Router.Meet
