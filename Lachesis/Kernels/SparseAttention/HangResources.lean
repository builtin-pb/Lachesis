import Kernels.SparseAttention.HangRegion
import Kernels.SparseAttention.HangProtect
import Kernels.SparseAttention.NamedProtect

/-! # Resource words of the sparse launch

A non-initial event outside byte storage and Tensor Memory can only
touch the CTA allocator, a named barrier of this kernel, or a warp
meeting. None of these can be an mbarrier update. -/

namespace Lachesis.SparseAttention.History
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i p j c : Nat} {b : Fin 16} {e : H.E} {l : Loc} {r : Rec}

theorem used (hi : ¬H.X.IsInit e) (hl : H.X.In e l) :
    Shield.Channel l ∧ ∀ c b, l = .bar c b → ∃ z : Bar, b = z.id := by
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit a x =>
    obtain ⟨t,i,r,y,u,j,z,hy,hr,hz,hn⟩ := CLC.unit_at he
    obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hz
    have mem : l ∈ z.fp := by simpa [In,fp,he,hn.fp.1] using hl
    refine ⟨(Shield.resources H.setup ((H.st_tape t).next hr)).unit
      st (List.mem_of_getElem? hs) z (List.mem_of_getElem? hz) _ mem,?_⟩
    rintro c b rfl
    rcases Named.classify (H.past_of hy) hr with no|⟨_,_,_,_,_,rfl⟩
    · exact (no.unit st (List.mem_of_getElem? hs) z (List.mem_of_getElem? hz) c b mem).elim
    · simp [Named.record] at hs
  | own t q p y =>
    obtain ⟨i,j,rfl,hy⟩ := H.own he
    obtain ⟨r,hr,ht⟩ := Option.bind_eq_some_iff.mp hy
    cases y <;> simp [In,fp,he,Ev.fp] at hl
    case meet l' o ins =>
      obtain ⟨_,eq⟩ := H.count hr (show Warp.MeetR r l' o ins from ⟨p,j,ht⟩)
      rw [hl,eq]
      exact ⟨True.intro,by simp⟩
    rename_i a
    obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp ht
    refine ⟨(Shield.resources H.setup ((H.st_tape t).next hr)).own
      st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hz) _ hl,?_⟩
    rintro c b rfl
    rcases Named.classify (H.past_of he) hr with no|⟨z,m,pc,u,_,rfl⟩
    · exact (no.own st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hz) c b hl).elim
    refine ⟨z,?_⟩
    rcases p with _|_|_|_|p <;> rcases j with _|_|j <;>
      simp [Named.record,Tree.met,Named.arrival,Named.passage] at ht
    all_goals subst a; simp at hl <;> exact hl.2

theorem resources (hr : (k.prog d).Runs H.runs) (he : (k.prog d).Executes H.runs H.X)
    (paths : (k.prog d).Complete H.runs → H.Paths)
    (hi : ¬H.X.IsInit e) (hl : H.X.In e l)
    (hb : ∀ v p n, l ≠ .byte v p n) (hh : ∀ g n, l ≠ .heap g n)
    (hc : ∀ c r a, l ≠ .cell c r a) :
    Secure H l ((k.prog d).Complete H.runs) ∧ ¬H.X.mbUpdate e := by
  obtain ⟨channel,bar⟩ := used hi hl
  cases l with
  | byte => exact (hb _ _ _ rfl).elim
  | heap => exact (hh _ _ rfl).elim
  | cell => exact (hc _ _ _ rfl).elim
  | wg | cround | hand => exact (show False from channel).elim
  | alloc c n =>
    obtain rfl : n = 1 := channel
    exact ⟨protect_alloc he paths c,alloc_no_update hi hl⟩
  | meet c w mask m =>
    have meet := meet_word hr he c w mask m
    exact ⟨meet.1,meet.2 hi hl⟩
  | bar c b =>
    obtain ⟨z,rfl⟩ := bar c b rfl
    exact ⟨Named.protect_bar H c z,Named.no_update hi hl⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.resources
