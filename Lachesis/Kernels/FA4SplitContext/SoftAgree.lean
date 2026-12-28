import Kernels.FA4SplitContext.SoftRule

/-! # A refusal cannot be followed by a visible record

For a later observed offer the induction needs strictly earlier
meeting ordinals only. This includes a Tensor Memory instruction
whose offer follows its issue in the same instruction record. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : W15.Table} {n m j i x w : Nat} {z : State}
  {xs : List (Entry Location)}
  {P : Combine.Path H t xs z n}

def Guided (H : History c S p f a) (x w : Nat) (K : W15.Table) :=
  ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = x → u.2.2.val/32 = w →
    ∃ es z n, ∃ P : Combine.Path H u es z n, Guide P K 0 0 es

private theorem Guide.lookup (A : Guide P K 0 0 xs)
    {y} (get : xs[j]? = some y) :
    Rule P K (meetings (xs.take j)) j y := by
  simpa only [Nat.zero_add] using A get

theorem Guide.resolve (A : Guide P K 0 0 xs)
    (F : Frame H) (R : Replies H) (ht : t.1.val = 1)
    (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r)
    (sel : ∀ k ins, ownAt H.runs t P.pre.length k 0 = some
      (.meet ((S.prog.env t).meet full (meetings P.done))
        ⟨K.site (meetings P.done),K.value (meetings P.done) (S.prog.env t).lane⟩ ins) →
        Combine.Selected H t (meetings P.done) (K.site (meetings P.done)) (K.value (meetings P.done))) :
    False := by
  obtain ⟨y,r,hy,hr,shape,bad⟩ := P.cut post
  have use := A.lookup hy
  have count : meetings (xs.take P.done.length) = meetings P.done := by
    simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length]
  rw [count] at use
  rw [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] at shape
  apply bad
  exact use.answer F R ht rfl hy r hr shape (vis r hr) fun k ins sent =>
    sel k ins (by rw [ownAt,hr]; exact sent)

theorem Guided.selected (G : Guided H x w K) (F : Frame H) (R : Replies H) :
    ∀ t : S.Thread, t.1.val = 1 → t.2.1.val = x → t.2.2.val/32 = w →
      Combine.Selected H t m (K.site m) (K.value m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro t ht tx tw u same block warp i k d o ins offer ⟨e,stage,y,ev⟩
    have hu := same.trans ht
    have ux := block.trans tx
    have uw := warp.trans tw
    have meet : (S.prog.env t).meet full m = (S.prog.env u).meet full m := by
      rw [History.meet,History.meet,same,block,warp]
    rw [meet] at offer
    obtain ⟨xs,z,n,P,A⟩ := G u hu ux uw
    obtain ⟨r,hr,sent⟩ := Option.bind_eq_some_iff.mp (id offer)
    rcases le_or_gt i P.pre.length with le|lt
    · have mem : Ev.meet ((S.prog.env u).meet full m) o ins ∈ r.own.flatten := by
        obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp sent
        exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
      obtain ⟨j,x,_,get,shape⟩ := Combine.at_point P le hr (by rintro rfl; simp at mem)
      obtain ⟨eq,h⟩ := (A.lookup get).predict _ shape _ _ _ mem
      rw [eq]
      exact h
    have post : P.post ≠ [] := by
      intro eq
      have len := (List.getElem?_eq_some_iff.mp hr).1
      rw [P.steps_eq,eq,List.append_nil] at len
      omega
    exfalso
    refine A.resolve F R hu post (fun _ at_ => H.visible_before ev lt at_) ?_
    intro b input earlier
    exact ih _ (Combine.ordered H earlier offer lt) u hu ux uw

theorem Guide.checked (A : Guide P K 0 0 xs)
    (G : Guided H t.2.1.val (t.2.2.val/32) K)
    (F : Frame H) (R : Replies H) (ht : t.1.val = 1) :
    Combine.Checked P xs.length := by
  intro r hr vis
  have post : P.post ≠ [] := by
    intro eq
    simp [P.steps_eq,eq] at hr
  exfalso
  apply A.resolve F R ht post
  · intro q hq
    cases Option.some.inj (hq.symm.trans hr)
    exact vis
  exact fun _ _ _ => G.selected F R t ht rfl rfl

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.Guide.checked
