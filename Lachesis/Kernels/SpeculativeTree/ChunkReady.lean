import Kernels.SpeculativeTree.ChunkReached
import Kernels.SpeculativeTree.Pending

/-! # An issued chunk prefix at a possible stall

A vector load can be partly represented. Every record strictly before
a represented event, in contrast, has all its positions. A partially
represented meeting has neither a shared access nor a global store. -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E}
  {x : Batch} {r : Record} {i j k s : Nat} {a : Access Location Empty .thread}

open private metadata_local four from Kernels.SpeculativeTree.ChunkStorage in
private theorem same_cut
    (P : Plan H t) (hr : (H.runs t)[P.lane.cut]? = some r)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc a))
    (ok : LocalByte a ∨ a.op.writes ∧ ∃ l ∈ a.fp, ¬Raw.internal t l) : False := by
  have bar (l o ins) (ho : (r.own[0]?).bind (·[0]?) = some (.meet l o ins)) :
      r.fails = false := by
    by_contra h
    have fail : r.fails = true := by cases e : r.fails; exact (h e).elim; rfl
    obtain ⟨hl,_,_,post,_⟩ := Meet.boundary (P:=Meet.Gate.ofPrefix P.lane)
      (sites:=fun _ _ => site) (cap:=fun _ => True) P.scheduled trivial hr
      (l:=l) (o:=o) (ins:=ins) ⟨0,0,ho⟩
    have eq := (post l o ins ⟨0,0,ho⟩).2.2.2 fail k j a hit
    rw [hl,History.meet] at eq
    rcases ok with ⟨_,_,_,_,h⟩|⟨_,b,hb,hn⟩
    · simp [eq] at h
    rw [eq] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact hn ⟨_,rfl,by intro h; cases h⟩
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
  have disjoint (d : Record) (clean : ¬Touch d)
      (nw : ∀ st ∈ d.own, ∀ a : Access Location Empty .thread, .acc a ∈ st → ¬a.op.writes)
      (eq : r = d) : False := by
    subst d
    have hm := List.mem_of_getElem? hs
    have he := List.mem_of_getElem? hx
    rcases ok with h|h
    · exact clean ⟨_,hm,_,he,h⟩
    exact nw _ hm _ he h.1
  apply P.lane.short _ hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d p o m v _ _ eq
    exact (disjoint _ (by simp [Touch,argumentRead,paramBytes,LocalByte])
      (by simp [argumentRead,Op.writes]) eq).elim
  · intro l o ins eq
    have := bar l o ins (by rw [eq]; rfl)
    rw [eq] at this; cases this
  · intro l o ins _ _ eq
    exact bar l o ins (by rw [eq]; rfl)
  · intro _ _ i _ v eq
    exact (disjoint _ metadata_local (by simp [metaRead,Op.writes]) eq).elim
  · intro _ _ _ _ v _ y eq
    apply (disjoint _ four _ eq).elim
    intro st h b he
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨⟨_,_⟩,_,k⟩ := List.mem_map.mp he
    cases k
    exact Bool.false_ne_true

private theorem within {y : Ev Location} (P : Plan H t)
    (he : H.X.ev e = .own t (t,i) k y) (rel : Relevant H t i y)
    (le : i ≤ P.lane.cut) : i < P.lane.cut := by
  apply le.eq_or_lt.resolve_left
  intro eq
  subst i
  obtain ⟨i,j,tag,own⟩ := H.own he
  obtain rfl : i = P.lane.cut := (Prod.mk.inj tag.symm).2
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp own
  rcases rel with ⟨_,_,_,hb⟩|rfl|⟨a,rfl,ok⟩
  · apply P.lane.short _ hb
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro _ _ _ _ _ _ _ eq; cases eq
    · intro _ _ _ eq; cases eq
    · intro _ _ _ _ _ eq; rfl
    · intro _ _ _ _ _ eq; cases eq
    · intro _ _ _ _ _ _ _ eq; cases eq
  · obtain ⟨_,tag,hx,_⟩ := H.exit_pos he
    cases tag
    apply P.lane.short _ hx
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro _ _ _ _ _ _ _ eq; cases eq
    · intro _ _ _ eq; cases eq
    · intro _ _ _ _ _ eq; cases eq
    · intro _ _ _ _ _ eq; cases eq
    · intro _ _ _ _ _ _ _ eq; cases eq
  · exact same_cut P hr hit ok

theorem Plan.checked (P : Plan H t) (G : Transfers H) (h : H.Ready)
    (seen : Covered H t P.lane.cut) (cut : P.lane.cut < (H.runs t).length) : False := by
  rcases h with full|nr
  · exact cut.ne (P.issued G (fun u _ => full u))
  obtain ⟨r,l,o,a,hr,hit,bad⟩ := G.fail P.grid P.lane seen cut
  obtain ⟨hl,_,_,post,_⟩ := Meet.boundary (P:=Meet.Gate.ofPrefix P.lane)
    (sites:=fun _ _ => site) (cap:=fun _ => True) P.scheduled trivial hr
    (l:=l) (o:=o) (ins:=a) ⟨0,0,hit⟩
  have no : r ≠ refused l o a := by
    intro eq
    apply nr t _ l o a (hr.trans (congrArg _ eq))
    exact seen (k:=0) (j:=0) (by rw [ownAt,hr]; exact hit)
  exact Bool.false_ne_true ((post.covered (H:=H) seen hr hit hl no).1.symm.trans bad)

theorem Plan.before (P : Plan H t) (G : Transfers H) (h : H.Ready)
    {y} (he : H.X.ev e = .own t (t,i) k y) : i ≤ P.lane.cut := by
  by_contra! lt
  obtain ⟨m,_,eq,hx⟩ := H.own he
  obtain rfl : m = i := (Prod.mk.inj eq.symm).2
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hx
  have cut := lt.trans (List.getElem?_eq_some_iff.mp hi).1
  have seen : Covered H t P.lane.cut := fun _ _ _ h => H.earlier he (.inl lt) h
  exact P.checked G h seen cut

theorem Plan.full (P : Plan H t) (G : Transfers H) (h : H.Ready)
    (present : H.Present t) : P.lane.cut = (H.runs t).length :=
  P.lane.le.eq_or_lt.resolve_right (P.checked G h (fun _ _ _ hit => present hit))

theorem ready (G : Transfers H) (h : H.Ready) (κ : Nat) : Through H κ :=
  fun _ P _ _ _ _ he rel => within P he rel (P.before G h he)

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.ready
