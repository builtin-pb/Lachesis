import Proofs.Snapshot.Shared.Protocol.Match

/-!
## What a stopped wait is missing

A cut in the model is another admitted execution. Reconstruct its
last object value from the payments that are done there. For a parity
wait the caller identifies one payment that could not already be done
in the *following* batch. This prevents a second wrap from hiding an
answer. A named wait needs no such premise.
-/

namespace Lachesis.Protocol

variable {I : Ids} [I.One] {E W R : Type} {G : Exec I E} {z x : E}

namespace Object

variable {edit : E → Prop} (O : Object G z edit) (ad : G.Admitted)
  (act : ∀ {e}, edit e → G.Reads e ∧ G.Writes e ∧ G.obj e)
  (fin : Set.Finite {e | edit e})

include O ad act fin in
private theorem latest_edit (a : E) (ha : edit a) : ∃ x, edit x ∧ ∀ y, edit y → ¬G.co x y := by
  let rev := fun x y => G.Before y x
  let _ : IsStrictOrder E rev :=
    { irrefl := time_irrefl ad, trans := fun _ _ _ u v => Relation.TransGen.trans v u }
  have wf : Set.WellFoundedOn {e | edit e} rev := fin.wellFoundedOn
  refine wf.induction (P := fun _ => ∃ x, edit x ∧ ∀ y, edit y → ¬G.co x y) ha ?_
  intro e he ih
  by_cases last : ∀ y, edit y → ¬G.co e y
  · exact ⟨e,he,last⟩
  push Not at last
  obtain ⟨y,hy,co⟩ := last
  exact ih y hy (O.earlier ad act he hy co fin).before

include O ad act fin in
theorem latest : ∃ x, (x = z ∨ edit x) ∧ G.Writes x ∧ G.SameFp x z ∧
    ∀ y, G.Writes y → G.Overlap y z → y = x ∨ G.co y x := by
  have existsLast : ∃ x, (x = z ∨ edit x) ∧ ∀ y, edit y → ¬G.co x y := by
    by_cases h : ∃ y, edit y
    · obtain ⟨a,ha⟩ := h
      obtain ⟨x,hx,top⟩ := O.latest_edit ad act fin a ha
      exact ⟨x,.inr hx,top⟩
    · exact ⟨z,.inl rfl,fun y he => (h ⟨y,he⟩).elim⟩
  obtain ⟨x,hx,top⟩ := existsLast
  have props : G.Writes x ∧ G.SameFp x z := by
    rcases hx with rfl | ex
    · exact ⟨O.writes,fun _ => Iff.rfl⟩
    · exact ⟨(act ex).2.1,O.exactBytes _ ex⟩
  refine ⟨x,hx,props.1,props.2,?_⟩
  intro y wy ov
  by_cases eq : y = x
  · exact .inl eq
  obtain ⟨l,yl,zl⟩ := ov
  have ov' : G.Overlap y x := ⟨l,yl,(props.2 l).mpr zl⟩
  right
  rcases O.cover y wy ⟨l,yl,zl⟩ with ⟨init,_⟩ | rfl | he
  · exact ad.wf.co_init _ _ init props.1 ov' eq
  · exact O.first ad act (hx.resolve_left (Ne.symm eq))
  · exact (ad.wf.co_total _ _ wy props.1 ov' eq).resolve_right (top _ he)

include O ad in
theorem returns_latest {v : Val} {fp : List I.Loc}
    (wx : G.Writes x) (bx : G.SameFp x z)
    (last : ∀ y, G.Writes y → G.Overlap y z → y = x ∨ G.co y x)
    (obj : (G.wv x).obj) (bytes : ∀ l, l ∈ fp ↔ G.In z l)
    (ret : G.Returns (fun a l => l ∈ fp ∧ G.Writes a ∧ G.In a l ∧
      ∀ y, G.Writes y → G.In y l → ¬G.co a y) fp v) : v = G.wv x := by
  rcases ret with ⟨_,a,l,⟨bl,wa,al,final⟩,rfl⟩ | ⟨_,slices⟩
  · have zl := (bytes l).mp bl
    exact congrArg G.wv ((last a wa ⟨l,al,zl⟩).resolve_right (final x wx ((bx l).mpr zl)))
  obtain ⟨l,zl⟩ := O.location
  have final : ∀ y, G.Writes y → G.In y l → ¬G.co x y := by
    intro y wy yl co
    rcases last _ wy ⟨l,yl,zl⟩ with rfl | g
    · exact ad.wf.co_irrefl _ co
    · exact ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ g co ⟨l,yl,yl⟩)
  exact Bool.noConfusion (obj.symm.trans (slices x l ⟨(bytes l).mpr zl,wx,(bx l).mpr zl,final⟩).1)

end Object

namespace Trace

variable {D : E → Prop} {H : Exec I {e // D e}} {T : Trace W R {e // D e}}
  {w : W} {n : Nat} {b : E} {z : {e // D e}}

/-- A missing payment on the actual trace, at a specified batch. -/
def Missing (T : Trace W R E) (w : W) (n : Nat) : Prop :=
  ∃ i ∈ (T.batch w n).due, ¬∃ a, T.Post w n i a

/-- If the exact observer has not returned, a forced payment is absent.
The same dependency used as a guard, with its endpoint remembered, can
supply this implication at a stalled cut. -/
theorem Matched.reserve {T : Trace W R E} {Q : E → Prop} {i : R}
    (h : T.Matched G) (hi : i ∈ (T.batch w n).due)
    (need : ∀ a, T.Post w n i a → T.Pull G Q a)
    (no : ¬∃ q, Q q) : T.Missing w n := by
  refine ⟨i,hi,?_⟩
  rintro ⟨a,p⟩
  obtain ⟨q,hq,_⟩ := (need a p).release fun ask _ k lt =>
    (h.acquired ask).2 k (lt.trans_le (h.acquired ask).1)
  exact no ⟨q,hq⟩

namespace Projects

variable (p : T.Projects H) (ad : H.Admitted)
  (O : Object H z (T.Edit w)) (start : H.wv z = (T.batch w 0).state (T.kind w) 0 ∅)
  (bytes : ∀ l, G.In b l ↔ H.In z l)

include p ad O start bytes in
private theorem stopped {v : Val}
    (ret : H.Returns (fun a l => G.In b l ∧ H.Writes a ∧ H.In a l ∧
      ∀ y, H.Writes y → H.In y l → ¬H.co a y) (G.fp b) v) :
    ∃ m paid, v = (T.batch w m).state (T.kind w) m paid ∧
      T.Missing w m ∧ ∀ k < m, ¬T.Missing w k := by
  obtain ⟨x,hx,wx,bx,latest⟩ := O.latest ad p.edits (p.finite_edits w)
  have snap : ∃ m s, T.Prefix H w x m s := by
    rcases hx with rfl | he
    · exact ⟨_,_,p.seed ad O start⟩
    · exact (p.matched ad).history he
  obtain ⟨m,s,h⟩ := snap
  refine ⟨m,s,(O.returns_latest ad wx bx latest h.obj (fp := G.fp b) bytes ret).trans h.value,?_,?_⟩
  · by_contra full
    apply h.proper.2
    intro i hi
    have done : ∃ a, T.Post w m i a := by
      by_contra no
      exact full ⟨i,hi,no⟩
    obtain ⟨a,ha⟩ := done
    have le := latest a (p.edits ha.edit).2.1
      (O.overlap (O.exactBytes _ ha.edit) (fun _ => Iff.rfl))
    exact (((h.receipt m i hi).mp ⟨a,ha,le⟩).resolve_left (Nat.lt_irrefl _)).2
  · rintro k hk ⟨i,hi,absent⟩
    obtain ⟨a,ha,_⟩ := (h.receipt k i hi).mpr (.inl hk)
    exact absent ⟨a,ha⟩

include p ad O start bytes in
/-- Some batch requested by the waiter still lacks a payment.
The argument for the previous credit works at zero trips as well. -/
theorem missing {c : Cond} {strength v}
    (wait : G.acc? b = some ⟨.thread, .read strength (.wait c) v⟩)
    (query : (∃ cnt, T.kind w = .mbar cnt ∧ c = .parity (n % 2 == 0) ∧ T.Missing w n) ∨
      ∃ form k, T.kind w = .named form ∧ n = k+1 ∧ c = .past k)
    (blocked : G.Blocked D H b) : ∃ k < n, T.Missing w k := by
  have grant : G.grant? b = none := by
    unfold Exec.grant?
    split
    next h => simp [Exec.acc?,h,Op.mapR] at wait
    rfl
  unfold Exec.Blocked at blocked
  rw [grant] at blocked
  obtain ⟨_,u,ret,ans⟩ := blocked
  obtain ⟨m,s,rfl,unpaid,full⟩ := p.stopped ad O start bytes ret
  refine ⟨m,?_,unpaid⟩
  rw [wait] at ans
  rcases query with ⟨cnt,kind,rfl,miss⟩ | ⟨form,k,kind,rfl,rfl⟩
  · have le : m ≤ n := le_of_not_gt fun gt => full n gt miss
    refine lt_of_le_of_ne le ?_
    rintro rfl
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with e | e <;>
      simp [Op.withVal,Op.answers,Batch.state,kind,Cond.eval,e] at ans
  · simp [Op.withVal,Op.answers,Batch.state,kind,Cond.eval,BarState.phase] at ans
    omega

end Projects
end Trace
end Lachesis.Protocol
