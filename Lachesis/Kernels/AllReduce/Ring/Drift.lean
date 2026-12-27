import Kernels.AllReduce.Ring.Complete
import Kernels.AllReduce.Ring.Waiting

/-!
# How far a sender can advance

Take word zero of the preceding norm's row numbered by the owner.
That row exists at every supported size. Its unique sender is the
owner, so a lower bound on the source call implies that the owner
has already passed the earlier calls. The argument also works when
the very read whose progress interests us is absent from the prefix.
-/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (B : H.Slots)
  {r b i j : Nat} {p : H.E}

private theorem sample (hr : r < 8) (hp : B.send j r b p) (pos : 0 < j) :
    ∃ q c x, (B.word q c).Good H.X ∧ B.read (j-1) q c x ∧ H.X.rv x ≠ .num (2^31) ∧
      H.X.Before x p ∧ ∀ k y, B.send k q c y → ∃ base, Place H q c (push k r) base y := by
  obtain ⟨q,_,_,send,post⟩ := B.post hr hp
  have hq := send.source
  have := (List.getElem?_eq_some_iff.mp send.active).1
  have lt : j-1 < C.rows.length := by omega
  have n : C.rows[j-1]? = some (C.rows.getD (j-1) 0) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    rfl
  let c := C.sumSlot (j-1) r 0 + 4*0
  have probe : Route C (j-1) q c (r%8) (14+q) (norm (j-1) q) :=
    .sum (H.contract.sample_row n hr) (show 0 < 896 by decide) (show 0 < 4 by decide) rfl
  obtain ⟨x,hx,full⟩ := B.test hq probe (fun t ht => post.done B.released
    (by unfold norm at ht; unfold push; omega) (by unfold norm at ht; unfold push; omega))
  obtain ⟨_,_,l,recv,poll⟩ := B.poll hq hx
  have loc := recv.receiver
  unfold push norm at loc
  have bounds := H.contract.slot_in (j := j-1) (p := 1) (row := r) (lane := 0)
    (by decide) (by omega) (by decide)
  change C.sumSlot (j-1) r 0 + 16 ≤ _ ∧ 16 ∣ C.sumSlot (j-1) r 0 at bounds
  refine ⟨q,c,x,B.good hq (by unfold c; omega) (by unfold c; omega),hx,full,
    poll.before post (by unfold push; omega) (by unfold push; omega)
      (by unfold push; omega) (B.send_op hp).1, ?_⟩
  intro k y hy
  obtain ⟨s,a,l',u,py⟩ := B.post hq hy
  have src : s = r := (u.unique H.contract probe).1.trans (Nat.mod_eq_of_lt hr)
  rw [src] at py
  exact ⟨_,py⟩

theorem drift (hr : r < 8) : (B.word r b).Drift H.X := by
  refine Word.drift H.ok ?_
  intro i j e p he hp ij
  obtain ⟨q,c,x,g,hx,full,after,source⟩ := B.sample hr hp (by omega)
  refine ⟨B.word q c,x,g,hx,full,after,?_⟩
  intro k y lt hy
  obtain ⟨_,target⟩ := source k y hy
  have loc : ∃ l, (l = push i r ∨ l = norm i r) ∧ Place H r b l (C.buffer r r) e := by
    rcases he with rd | cl
    · obtain ⟨_,_,l,u,poll⟩ := B.poll hr rd
      exact ⟨l,u.receiver,poll⟩
    · exact ⟨_,.inl rfl,B.erase hr cl⟩
  obtain ⟨l,h,past⟩ := loc
  unfold push norm at h
  exact past.before target (by unfold push; omega) (by unfold push; omega)
    (by unfold push; omega) (B.send_op hy).1

/-- An owner thread that has not exited excludes both a later clear
by this owner and a later payload by any sender. -/
theorem latest (hr : r < 8) (hb : b < 3*C.size) (al : b%4 = 0)
    (hp : B.send i r b p) {t : S.Thread} (rank : t.1.val%8 = r) (call : t.1.val/16 = i)
    (absent : ∀ q k e, H.X.ev e ≠ .own t q k .exit) :
    ∀ j w, (B.word r b).Store j w → j ≤ i := by
  refine (B.good hr hb al).latest H.ok hp ?_ ?_
  · intro j c ij hc
    obtain ⟨q,k,e,he⟩ := (B.erase hr hc).done B.released (t := t)
      (by unfold push; omega) (by unfold push; omega)
    exact absent q k e he
  · intro j w hw ij
    obtain ⟨q,c,x,g,hx,full,-,source⟩ := B.sample hr hw (by omega)
    refine ⟨B.word q c,x,g,hx,full,?_⟩
    intro k y ik hy
    obtain ⟨_,target⟩ := source k y hy
    obtain ⟨a,u,e,he⟩ := target.done B.released (t := t)
      (by unfold push; omega) (by unfold push; omega)
    exact absent a u e he

end Lachesis.AllReduce.History.Slots
