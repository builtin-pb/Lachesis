import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Realizable.Front.LayoutBody
import Proofs.Kit.Realizable.Front.LayoutSlots

/-!
# Decoding places the declared variables

The declarations, numbers and slots come from the same decode.
-/

namespace Lachesis.Realizable.Layout

open Front

private theorem of_slots {xs : Array String} {l : PTX.MemLayout} {V : Vars}
    (hn : (l.slots.toList.map (·.varId)).Nodup)
    (hs : ∀ q ∈ l.slots, SlotOK xs q)
    (e : Vars.of (apart xs) l = .ok V) : Placed V := by
  dsimp only [Vars.of] at e
  split at e
  · cases e
  have e := skip_if e (fun z => by cases z)
  split at e
  · cases e
  have e := skip_if e (fun z => by cases z)
  obtain rfl := pure_ok.mp e
  have good (q) (hq : q ∈ l.slots.toList) := hs q (Array.mem_toList_iff.mp hq)
  constructor
  · intro v hv u hu he hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    dsimp only [varOfSlot] at he hw ⊢
    by_cases h : q.space = .shared
    · have gq := good q hq
      have gr := good r hr
      have h' := apart_inj gq.bound gr.bound (gq.unique h) (gr.unique (hw.symm.trans h)) he
      obtain rfl := List.inj_on_of_nodup_map hn hq hr h'
      rfl
    · rw [← hw,← he]
      cases hx : q.space <;> first | rfl | exact (h hx).elim
  · intro v hv k hk ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have ho := (good q hq).aligned k hk ha
    dsimp only [varOfSlot]
    cases q.space <;> dsimp only [slotSize,sharedBase] <;> rcases hk with rfl|rfl <;> omega

theorem source_placed {text : String} {V : Vars} (h : Source text V) : Placed V := by
  obtain ⟨ver,ts,rest,xs,n,ps,dirs,body,ds,texts,decls,named,others,items,j,l,
    _,_,htops,he,hd,hv,hn,hl,hV⟩ := h
  have all := tops htops
  have hp : (∀ p ∈ ps, Legal p) ∧ LegalBody body := all _ he
  have hh : ∀ d ∈ ds ++ ps ++ bodyVars body, Legal d := by
    intro d hm
    rcases List.mem_append.mp hm with hm|hm
    · rcases List.mem_append.mp hm with hm|hm
      · exact all _ (hd _ hm)
      · exact hp.1 d hm
    · obtain ⟨it,hi,hf⟩ := List.mem_filterMap.mp hm
      cases it <;> try cases hf
      dsimp only at hf
      split at hf <;> cases hf
      exact hp.2 _ hi
  have ha := numbered hh hv
  have ⟨hu,hq⟩ := slots ha hn hl
  exact of_slots hu hq hV

end Lachesis.Realizable.Layout
