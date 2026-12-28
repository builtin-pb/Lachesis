import Kernels.SpeculativeTree.ChunkRaw
import Kernels.MoeDispatch.Meet.Early

/-! # All arguments to an issued chunk store have been supplied

An early cut would have to be a refused meeting, but the continuation
has no meeting in the prologue. -/

namespace Lachesis.SpeculativeTree.Chunk.Raw
open Front Lachesis.Flow Warp

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {r : Record} {i j k : Nat}

theorem head_clear (h : r = ⟨[],[]⟩ ∨ (i,r) ∈ headEvents t) :
    Local t r ∧ ∀ l o a, ¬MeetR r l o a := by
  have clean : (∀ a : Access Location Empty .thread, .acc a ∈ r.own.flatten → ¬ a.op.writes) ∧
      ∀ st ∈ r.own, ∀ l o a, .meet l o a ∉ st := by
    rcases h with rfl|h
    · simp
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · cases h
        cases List.mem_singleton.mp h
        simp [startWait]
      obtain ⟨_,_,e⟩ := List.mem_map.mp h
      cases e
      simp [argumentRead,Op.writes]
    · cases List.mem_singleton.mp h
      simp
  refine ⟨fun a ha hw => (clean.1 a ha hw).elim,?_⟩
  intro l o a hm
  obtain ⟨st,hs,hx⟩ := hm.mem
  exact clean.2 st hs _ _ _ hx

theorem at_cut {permit : Record → Prop} (P : H.Prefix t permit)
    (hr : (H.runs t)[P.cut]? = some r) {l o a} (hit : MeetR r l o a) :
    ∃ l o a, MeetR (P.recd P.cut) l o a := by
  rcases P.boundary _ hr with eq|⟨w,v⟩
  · rw [eq]; exact ⟨_,_,_,hit⟩
  obtain ⟨g,i,line,st⟩ := stepFacts v
  obtain ⟨mask,on_,_⟩ := st.meet _ _ _ hit
  obtain ⟨g',i',line',st'⟩ := stepFacts (P.toTrack.valid (i:=P.cut) ⟨_,_,v⟩)
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans line))
  subst g i
  obtain ⟨o',ins',mv⟩ := st'.fires on_ mask
  exact ⟨_,_,_,mv⟩

theorem supplied_before {e : H.E} {x} (he : H.X.ev e = .own t (t,i) k x)
    (hj : j ≤ i) (hr : (H.runs t)[j]? = some r) :
    Supplied (S:=S) t.1 r := by
  intro a p o m v hp _ h
  rw [h] at hr
  have hm : ownAt H.runs t j 0 0 =
      some (.acc ⟨paramBytes (S:=S) t.1 p o m,.read .weak .ret v⟩) := by
    rw [ownAt,hr]; rfl
  rcases hj.lt_or_eq with hj|rfl
  · obtain ⟨b,hb⟩ := H.earlier he (.inl hj) hm
    exact H.param_load hp hb
  obtain ⟨_,a,eq,ha⟩ := H.own he
  cases eq
  rw [ownAt,hr] at ha
  cases k <;> cases a <;> simp [argumentRead] at ha
  subst x
  exact H.param_load hp he

theorem first (ht : t.1.val%3 = 1) (P : H.Prefix t (fun _ => True))
    {e : H.E} {x} (he : H.X.ev e = .own t (t,i) k x) (hi : i < (H.runs t).length) :
    i < P.cut ∨ 28 ≤ P.cut := by
  by_contra! bad
  have hr := List.getElem?_eq_getElem (bad.1.trans_lt hi)
  have hp := supplied_before he bad.1 hr
  have p := vector_start H ht (T:=P.toTrack) P.start (fun _ _ => trivial)
  have no := (head_clear (p.path.at_step (Nat.zero_le _) bad.2).2).2
  apply P.short _ hr
  refine ⟨hp,?_,trivial⟩
  intro l o a eq
  obtain ⟨l',o',a',hit⟩ := at_cut P (hr.trans (congrArg some eq))
    (l:=l) (o:=o) (a:=a) ⟨0,0,rfl⟩
  exact no _ _ _ hit

theorem issues_at_cut {permit : Record → Prop} (P : H.Prefix t permit)
    (hi : i ≤ P.cut) :
    ∃ z, Issues (S.prog.env t) (P.state i) ((H.runs t).drop i) z := by
  induction hi using Nat.decreasingInduction with
  | self => exact P.suffix
  | of_succ j hj ih =>
    obtain ⟨z,hz⟩ := ih
    have h := hj.trans_le P.le
    have eq := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (P.agree j hj))
    rw [List.drop_eq_getElem_cons h,eq]
    exact ⟨z,_,P.toTrack.next j (P.running j hj),hz⟩

end Lachesis.SpeculativeTree.Chunk.Raw
