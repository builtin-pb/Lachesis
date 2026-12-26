import Kernels.TopkMask.LaneWinners
import Kernels.TopkMask.LaneOne

/-! # The release that returns the counter to zero

The unique winning leader executes the release. All marks precede it.
A second non-mark writer would be the same leader at the same single
event, hence the same write.
-/

namespace Lachesis.TopkMask.History.Exits
open Front Exec
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N g : Nat} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {t u : S.Thread} {a : H.E}
    (X : H.Exits κ g T F A phase cta N) (P : H.Group κ raw word A phase cta N)

include X

theorem get {j pc : Nat} {r : Record} (ht : t.1 = κ)
    (hit : (T t).seq.done[j]? = some (pc,r)) :
    (H.runs t)[(T t).path.pos ((T t).seq.endPos+j)]? = some r := by
  have get := (T t).reset_get hit
  exact (T t).get (by rw [X.whole t ht]; exact (List.getElem?_eq_some_iff.mp get).1) get

theorem transfer (ht : t.1 = κ) (hu : u.1 = κ) (same : t.2.1.val = u.2.1.val)
    (clear : Reset.clears (F t).reply) : Reset.clears (F u).reply := by
  obtain ⟨_,hr⟩ := X.performed ht (F t).read_get
    (x := .acc ⟨Reset.flag t,.read .weak .ret ((F t).reply.1.own 0)⟩) rfl
  obtain ⟨_,hs⟩ := X.performed hu (F u).read_get
    (x := .acc ⟨Reset.flag u,.read .weak .ret ((F u).reply.1.own 0)⟩) rfl
  exact X.uniform (ht.trans hu.symm) same hr hs
    (X.get ht (F t).read_get) (X.get hu (F u).read_get) clear

include P

theorem release (address : word = (List.range 4).map fun b => (none,.heap 0 (3104*g+3080+b)))
    (classify : H.Releases κ g T F A) :
    ∃ t : S.Thread, t.1 = κ ∧ ∃ z, H.Word z t 0 (3104*g+3080) ∧ H.X.wv z = .num 0 ∧
      ∀ (u : S.Thread) w, u.1 = κ → H.Word w u 0 (3104*g+3080) → w = z ∨ H.X.co w z := by
  obtain ⟨t,ht,hg,lead,clear⟩ := X.winner P
  have hit := (F t).release_get lead clear
  obtain ⟨z,hz⟩ := X.performed ht hit
    (x := .acc ⟨stateWord t 3080,.write (.strong .release .gpu) 0⟩) rfl
  obtain ⟨wr,zero⟩ := H.word_of_write (a := 0) (o := 3104*(t.2.1.val/3)+3080) hz
  rw [hg] at wr
  have nz : z ∉ A := by
    intro az
    obtain ⟨_,_,_,_,_,_,_,mark⟩ := P.mark z az
    rw [hz] at mark
    cases mark
  refine ⟨t,ht,z,wr,zero,?_⟩
  intro u w hu ww
  by_cases hw : w ∈ A
  · have hl : (none,Loc.heap 0 (3104*g+3080+0)) ∈ word := by
      rw [address]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩
    exact .inr (P.after z _ (wr.store ht (by decide : 0 < 4)) hl nz w hw)
  obtain ⟨gu,lu,cu,he⟩ := classify u w hu ww hw
  have same := X.unique P ht hg lead clear hu gu lu cu
  subst u
  exact .inl (H.one_event (X.get ht hit) rfl he hz)

end Lachesis.TopkMask.History.Exits
#print axioms Lachesis.TopkMask.History.Exits.release
