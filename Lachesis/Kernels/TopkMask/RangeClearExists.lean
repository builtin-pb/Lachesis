import Kernels.TopkMask.Participation
import Kernels.TopkMask.RadixTimeline
import Kernels.TopkMask.RadixContribution

/-! # An acquired bin has been cleared

The prospective digit is numbered n. Its predecessor clears this
slot in the first CTA. In the copy case n must start the following
row and the clear is the final action of the copy. -/

namespace Lachesis.TopkMask.Radix.Clear
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {t : S.Thread}
    {κ : Fin S.launches.length} {g u s N i d n b : Nat}

private theorem copied (r : Copy.Row (T t) i) (clean : ¬H.X.Failed)
    (leader : t.2.1.val%3 = 0) (lane : t.2.2.val < 256)
    (next : i+1 < (T t).seq.count) (a : (T t).Reached b)
    (time : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) (i+1) ≤ b) :
    ∃ e, Nonempty (r.HandoffAt 194 e
      (.acc ⟨stateWord t (4*t.2.2.val+1024*((4*i+4)%3)),.write .weak 0⟩)) := by
  have limit := ((T t).counters next.le (fun p hp => a.limits clean (hp.trans next)
    ((Sites.start_strict _ _ hp).le.trans time))).2
  have past : (T t).seq.kPos (i+1) + 1 + 0 ≤ a.j := by
    apply a.past clean
    rw [(T t).work_weight next (Nat.zero_le _),limit,List.take_zero,weight.nil,Nat.add_zero]
    exact time
  obtain ⟨v,x,y,z,w,shape⟩ := r.handoff
  let pre := Signal.actions t 174 181 (3*(((T t).seq.atRow i).phase+1)) v x y ++
    Bar.item t Site.copyWait ((T t).seq.atRow i).meets z ++
    Bar.item t Site.copyClear (((T t).seq.atRow i).meets+1) w
  let addr := stateWord t (4*t.2.2.val+1024*((4*i+4)%3))
  have hit : r.last[pre.length]? = some (194,Action.writes .weak [addr] [0]) := by
    rw [shape,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      Copy.erased,ite_eq_left ⟨leader,lane⟩]
    rfl
  have before : r.index pre.length < a.j := by
    have step := (T t).seq.step i
    have lr : ((T t).seq.atRow i).actions.length = r.first.length+r.last.length := by
      rw [r.eq,List.length_append]; rfl
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [Sequence.kPos] at past
    unfold Copy.Row.index
    omega
  obtain ⟨e,ev,_⟩ := (T t).prior a.seen a.event (.inl before) (r.last_get hit)
    (l := 0) (k' := 0) (x' := .acc ⟨addr,.write .weak 0⟩) rfl
  exact ⟨e,⟨⟨_,0,0,_,hit,rfl,before.trans a.seen,ev⟩⟩⟩

theorem exists_of (clean : ¬H.X.Failed) (valid : g < groups S.launches[κ].ℓ)
    (total : ∀ t : S.Thread, t.1 = κ → t.2.1.val/3 = g → (T t).seq.count = N)
    (hu : u < 256) {n : Nat} (pos : 0 < n) (lt : n/4 < N)
    (ord : Sites.ordinary S.launches[κ].ℓ g (n/4)) (hs : s = n%3)
    (reached : ∀ t : S.Thread, t.1 = κ → t.2.1.val/3 = g →
      Nonempty ((T t).Reached (Sites.start S.launches[κ].ℓ g (n/4) + (6+25*(n%4))))) :
    ∃ e, Clear T κ g u s n e := by
  obtain ⟨t,ht,hg,leader,lane⟩ := H.group_thread κ valid
    (by decide : 0 < 3) (by omega : u < 1024)
  obtain ⟨a⟩ := reached t ht hg
  have count := total t ht hg
  subst κ g u s
  let i := (n-1)/4
  let d := (n-1)%4
  have idn : n = 4*i+d+1 := by unfold i d; omega
  have hd : d < 4 := Nat.mod_lt _ (by decide)
  have hi : i < (T t).seq.count := by omega
  have less : i ≤ n/4 := by omega
  have lim := a.limits clean hi
    (((Sites.start_strict _ _).monotone less).trans (Nat.le_add_right _ _))
  have sel := ((T t).value hi lim).2
  by_cases ordinary : ((T t).seq.atRow i).ordinary t
  · obtain ⟨r⟩ := Row.exists_of (T t) hi ordinary
    have time : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + (4+25*d+2) ≤
        Sites.start S.launches[t.1].ℓ (t.2.1.val/3) (n/4) + (6+25*(n%4)) := by
      rcases less.eq_or_lt with h|h
      · rw [←h]
        omega
      · rw [show n/4 = i+1 by omega,Sites.start_next,r.width lim]
        unfold Sites.elapsed
        omega
    have hit := (r.data d).clear_get i ((T t).seq.atRow i).phase d leader hu
    obtain ⟨e,⟨step⟩⟩ := r.segment_prior clean a hd (by decide : 2 < 25) time hit
      (k := 0) (l := 0) (x := .acc ⟨stateWord t (4*t.2.2.val+1024*((4*i+d+1)%3)),.write .weak 0⟩) rfl
    rw [idn]
    exact ⟨e,.digit ⟨rfl,rfl,rfl⟩ leader rfl step⟩
  · have ne : i ≠ n/4 := by
      intro h
      rw [sel,h] at ordinary
      exact ordinary ord
    have after : i+1 = n/4 := by omega
    obtain ⟨r⟩ := Copy.Row.exists_of (T t) hi ordinary
    obtain ⟨e,⟨step⟩⟩ := copied r clean leader hu (by omega) a (by rw [after]; omega)
    rw [show n = 4*i+4 by omega]
    exact ⟨e,.copy ⟨rfl,rfl,rfl⟩ leader rfl step⟩

end Lachesis.TopkMask.Radix.Clear
#print axioms Lachesis.TopkMask.Radix.Clear.exists_of
