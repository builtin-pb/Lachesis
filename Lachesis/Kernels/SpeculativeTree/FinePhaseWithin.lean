import Kernels.SpeculativeTree.FinePhaseContact
import Kernels.SpeculativeTree.FinePhaseCovered
import Kernels.SpeculativeTree.FinePhaseAligned

/-! # Strict alignment of stores, exits and barrier arrivals -/

namespace Lachesis.SpeculativeTree.Fine.Follow
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E}
  {i k : Nat} {y : Ev Location} (Q : Follow H t) (ht : t.1.val%3 = 2)

include ht in
theorem within (le : i ≤ Q.lane.cut) (he : H.X.ev e = .own t (t,i) k y)
    (rel : H.barAt t i ∨ y = .exit ∨ ∃ a : Access Location Empty .thread,
      y = .acc a ∧ a.op.writes ∧ (Chunk.LocalByte a ∨ ∃ l ∈ a.fp, ¬Chunk.Raw.internal t l)) :
    i < Q.lane.cut := by
  apply le.eq_or_lt.resolve_left
  intro eq
  subst i
  rcases rel with bar|exit|⟨a,rfl,wr,ok⟩
  · exact Q.not_bar ht bar
  · subst y
    obtain ⟨_,tag,hr,_⟩ := H.exit_pos he
    cases tag
    rcases Q.first hr with ⟨_,_,_,h⟩|⟨_,_,h⟩ <;> cases h
  obtain ⟨m,j,id,own⟩ := H.own he
  obtain rfl : m = Q.lane.cut := (Prod.mk.inj id.symm).2
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
  have mem : Ev.acc a ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩
  rcases Q.first hr with ⟨l,o,ins,h⟩|⟨fp,v,h⟩
  · obtain ⟨_,_,⟨_,val⟩,_⟩ := Meet.boundary
      (Q.lane.scheduled Q.walk (Q.regular ht) (fun _ => True)) trivial hr
      (l:=l) (o:=o) (ins:=ins) ⟨0,0,h⟩
    rcases contact H val (l:=l) (o:=o) (ins:=ins) ⟨0,0,h⟩ mem with eq|⟨_,_,eq⟩
    all_goals
      rcases ok with loc|⟨b,hb,hn⟩
      · simp [Chunk.LocalByte,eq,History.bar,History.meet] at loc
      rw [eq] at hb
      obtain rfl := List.mem_singleton.mp hb
      first | rw [History.bar] at hn | rw [History.meet] at hn
      exact hn ⟨_,rfl,by intro e; cases e⟩
  have sup : Dispatch.Supplied (S:=S) t.1 r := by
    rintro _ _ _ _ _ _ _ rfl
    cases List.mem_singleton.mp mem
    exact (Bool.false_ne_true wr).elim
  obtain ⟨_,_,_,rfl,_⟩ := Q.replies ht hr h sup
  exact noWriteVec hit wr

end Lachesis.SpeculativeTree.Fine.Follow
