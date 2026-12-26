import Kernels.TopkMask.MeetingSites
import Kernels.TopkMask.LaneClean

/-! # A warp cannot disagree about the instruction

To locate one meeting in the admitted graph, use only the k reads
strictly before it. The ordering argument applies even when the graph
contains just the completed part of a stall. To exclude a failure we
use the full graph, so that all the offers it reads are covered. -/

namespace Lachesis.TopkMask.History
open Front Lane

variable {S : Launches} {t : S.Thread} {H : History S}

private theorem ordinary_read {z : Record} {l : List (Option Nat × Loc)} {v : Val}
    (eq : z = ⟨[[.acc ⟨l,.read .weak .ret v⟩]],[]⟩) : Quiet z := by
  subst z
  intro k j x h
  have hx := Lane.mem_flat h
  simp at hx
  subst x
  simp [Special]

theorem Trace.meeting (T : H.Trace t) {e : H.E} {i s : Nat} {x}
    (he : H.X.ev e = .own t (t,i) s x) (hs : Special x) :
    ∃ m r, (H.runs t)[i]? = some r ∧ Meeting t m (Sites.sites t m) r := by
  obtain ⟨n,hn,pc,z,j,hz,hp,ho⟩ := T.cover he
  subst i
  have locate {xs : Actions} (h : Tagged t (Sites.sites t) xs) (mem : (pc,z) ∈ xs) :
      ∃ m r, (H.runs t)[T.path.pos n]? = some r ∧ Meeting t m (Sites.sites t m) r := by
    obtain ⟨m,eq,hm⟩ := h mem ho hs
    exact ⟨m,z,T.get hn hz,eq ▸ hm⟩
  rcases T.seq.position hz with start|⟨i,_,_,load⟩|⟨i,hi,a,eq,hit⟩|⟨a,eq,hit⟩
  · rcases Entry.first_mem t start with ⟨_,_,rfl⟩|⟨_,_,_,eq⟩
    · have mem := Lane.mem_flat ho
      simp at mem
      subst x
      simp [Special] at hs
    · exact (ordinary_read eq ho hs).elim
  · rcases load with load|eq
    · obtain ⟨_,_,_,eq⟩ := Entry.argument_mem t load
      exact (ordinary_read eq ho hs).elim
    · exact (ordinary_read (Prod.mk.inj eq).2 ho hs).elim
  · refine locate (T.tagged_turn hi ?_) (List.mem_of_getElem? hit)
    intro b hb
    have lt := T.seq.increasing.monotone hb
    exact T.earlier_limit he hn (by omega) (by omega)
  · refine locate (T.tagged_exit ?_) (List.mem_of_getElem? hit)
    intro b hb
    have lt : T.seq.kPos b < T.seq.endPos := T.seq.k_lt hb
    exact T.earlier_limit he hn hb (by omega)

theorem no_failure (H : History S) (he : S.prog.Executes H.runs H.X) : ¬H.X.Failed := by
  rintro ⟨e,t,q,k,hf⟩
  obtain ⟨_,_,rfl,_⟩ := H.own hf
  refine Lane.clean H he Sites.sites Sites.uniform ?_ hf
  intro a u i k x ha hx
  obtain ⟨T⟩ := H.trace u
  exact T.meeting ha hx

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.no_failure
