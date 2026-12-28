import Kernels.FA4Backward.Pre.Program
import Kernels.FA4Backward.Closed

/-! # The preprocess in an admitted execution

No control premise remains on a completed instruction. For all started
producer threads, identify the source lines of the offers in the program,
before reasoning about their floating-point values. -/

namespace Lachesis.Backward

open Front Exec Setup Warp Script
open AllReduce (readVec writeVec)
variable {S : Launches} {H : History S} {t : S.Thread} {r : Record}
  {l : Place} {o : Offer} {ins : Offers} {m k n : Nat} {D : Setup S}

theorem read_no_meet {ls sem u} (h : MeetR (readVec ls sem u) l o ins) : False := by
  obtain ⟨st,hs,he⟩ := h.mem
  cases List.mem_singleton.mp hs
  obtain ⟨_,_,a⟩ := List.mem_map.mp he
  cases a

theorem write_no_meet {ls sem w xs} (h : MeetR (writeVec ls sem w xs) l o ins) : False := by
  obtain ⟨st,hs,he⟩ := h.mem
  cases List.mem_singleton.mp hs
  obtain ⟨_,_,a⟩ := List.mem_map.mp he
  cases a

namespace Pre

def table (t : S.Thread) (m : Nat) (r : Record) : Prop :=
  ∃ x u, r = shuffleRecord t m (site m) x (partner t (distance m)) u

theorem seen {a : Act} (h : Shape D t a k r)
    (hm : MeetR r ((S.prog.env t).meet full m) o ins) : table t m r := by
  cases a <;> simp only [Shape] at h
  · subst r; obtain ⟨st,hs,he⟩ := hm.mem
    cases List.mem_singleton.mp hs
    simp at he
  · obtain ⟨_,rfl⟩ := h; exact (read_no_meet hm).elim
  · obtain ⟨_,_,_,rfl⟩ := h; exact (read_no_meet hm).elim
  · obtain ⟨b,rfl⟩ := h; obtain ⟨st,hs,he⟩ := hm.mem
    cases List.mem_singleton.mp hs
    simp at he
  · obtain ⟨rfl,x,u,rfl⟩ := h
    have e := (Slots.offer hm).1
    simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at e
    subst m
    exact ⟨x,u,rfl⟩
  · obtain ⟨_,rfl⟩ := h; exact (write_no_meet hm).elim
  · subst r; exact (write_no_meet hm).elim
  · obtain ⟨_,rfl⟩ := h; exact (write_no_meet hm).elim
  · subst r; obtain ⟨st,hs,he⟩ := hm.mem
    cases List.mem_singleton.mp hs
    simp at he

theorem align (h : Slots.Form H t m table) :
    Slots.Aligned H t.1 (block t) (warp t) m (site m) := by
  intro v i r o ins hr he hm
  rw [← shuffle_slot] at hm
  obtain ⟨x,u,rfl⟩ := h hr he hm
  exact ⟨_,_,_,rfl⟩

theorem uniform (D : Setup S) (ok : H.Sound) : Slots.Uniform (script D) table H 0 where
  walk t h := ⟨_,_,simulate (D:=D) (t:=t) ⟨h⟩⟩
  seen := fun _ _ _ _ _ _ _ _ h hm => seen h hm
  bad := by
    intro t ht a k r hs no i hr hc
    cases a <;> try exact (no trivial).elim
    obtain ⟨rfl,x,u,rfl⟩ := hs
    refine ⟨k,_,_,⟨0,0,shuffle_head⟩,?_⟩
    intro h
    have hw : (job t).ℓ.nthreads % 32 = 0 := by
      rw [D.pre t ht,KLaunch.nthreads,D.inv.pre.shape.2.1]; rfl
    exact no (Slots.answered D ok hw (align h) hr hc)

theorem prefix_run (all : S.prog.Executes H.runs H.X) (h : Active D t) :
    ∃ z, (script D t).Traced t (H.runs t) (program D t) 573 z :=
  (uniform D (.inl all)).prefix D h.launch (simulate h) all

def Computed (D : Setup S) (H : History S) (t : S.Thread) (c : Calculation) : Prop :=
  c.Good D t ∧ ∃ pos, (script D t).Positions t 0 (H.runs t) (program D t) (c.records D t).reverse pos

theorem compute (fin : (script D t).Finished t (H.runs t) (program D t)) :
    ∃ c, Computed D H t c := by
  obtain ⟨rs,pos,⟨c,good,rfl⟩,acts⟩ := fin
  exact ⟨c,good,pos,acts⟩

theorem complete (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs) (h : Active D t) :
    ∃ c, Computed D H t c :=
  compute ((uniform D (.inl all)).complete D h.launch (simulate h) all hc)

theorem departed (ok : H.Sound) (h : Active D t) {e : H.E} {rr k}
    (he : H.X.ev e = .own t rr k .exit) :
    ∃ c, Computed D H t c :=
  compute ((uniform D ok).exit D h.launch (simulate h) he)

end Pre
end Lachesis.Backward
#print axioms Lachesis.Backward.Pre.complete
#print axioms Lachesis.Backward.Pre.departed
