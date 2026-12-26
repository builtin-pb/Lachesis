import Kernels.TopkMask.EdgeClock
import Kernels.TopkMask.RangeOverlap
import Kernels.TopkMask.RadixSame

/-! # Reuse of word 1024 after the last scan

Only the zeroing leader and an optional atomic add by each warp
use the scratch array in the tail, apart from the pivot and keys.
The five shuffles between the two operations add no CTA barriers. -/

namespace Lachesis.TopkMask.Radix.Row
open Front Exec Lane
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
  {i pc o : Nat} {e : H.E} {op : Op Empty .thread} {r : Row T i}

def warpAdd (n : Nat) (v : Val) : Op Empty .thread :=
  .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v

theorem MaskAt.scratch (h : r.MaskAt pc e (.acc ⟨sharedWord t o,op⟩))
    (ho : o < 2080) (ne : pc ≠ 585) :
    o = 1024 ∧ Quiet h.z ∧
      ((pc = 588 ∧ t.2.2.val = 0 ∧ op = .write .weak 0 ∧ h.j = 1 ∧
          weight (r.last.take h.j) = 0) ∨
        (pc = 644 ∧ (∃ n v, op = warpAdd n v) ∧ weight (r.last.take h.j) = 6)) := by
  obtain ⟨y,p,u,q,steps,extra,w,a,len,rep,ex,eq⟩ := r.mask
  let head := opening t y ++ Bar.item t Site.pivot ((T.seq.atRow i).meets+104) u ++
    loads t q ++ steps
  let tail := Bar.item t Site.totals ((T.seq.atRow i).meets+104+6) w
  let key := unkey ((y.own 0).loaded 4 (p.num 0) % 2^32)
  let out := Lane.masked t (assigned t i) key Script.finish 0 ((T.seq.atRow i).meets+104+7) a
  have dec : r.last = head ++ extra ++ tail ++ out := eq
  have hit := h.hit
  have own := h.own
  have impossible {m : Nat} (hm : Meeting t m pc h.z) : False := by
    let l : Option Nat × Loc := (some t.1.val, .byte smem (some (t.2.1.val,none)) (o+0))
    have hl : H.X.In e l := by rw [In,History.shared_fp h.event]; exact List.mem_cons_self
    have bad := hm.space H h.event h.own hl
    unfold l at bad
    rw [H.shared_space] at bad
    cases bad
  rw [dec] at hit
  by_cases pre : h.j < (head ++ extra ++ tail).length
  case neg =>
    rw [List.getElem?_append_right (by omega)] at hit
    obtain ⟨_,_,_,_,h|h⟩ := (Lane.outputs t (assigned t i) key
      ((T.seq.atRow i).meets+104+7) a).classify hit own
    all_goals
      have he := (Lachesis.Access.mk.inj (Ev.acc.inj h.2.2)).1
      have bad := congrArg (fun ls => ls[0]?) he
      simp [sharedWord,VectorPass.heapWord] at bad
  rw [List.getElem?_append_left pre] at hit
  by_cases rest : h.j < (head ++ extra).length
  case neg =>
    rw [List.getElem?_append_right (by omega)] at hit
    have mem := List.mem_of_getElem? hit
    obtain ⟨ep,_⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    subst pc
    exact (impossible (Meeting.of_item (pc := Site.totals) rfl mem)).elim
  rw [List.getElem?_append_left rest] at hit
  by_cases early : h.j < head.length
  case neg =>
    rw [List.getElem?_append_right (by omega)] at hit
    have w6 : weight head + weight extra = 6 := by
      have sum := weight.mask r.mask
      have no : weight out = 0 := weight.none t (fun _ => masked_tagged key a)
      rw [dec,weight.append,weight.append,weight.append,no] at sum
      unfold tail at sum
      rw [weight.bar] at sum
      omega
    rcases ex with rfl|⟨v,b,_,_,_,rfl⟩
    · simp at hit
    have size := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.length_singleton] at size
    have hj : h.j = head.length := by omega
    rw [hj,Nat.sub_self,List.getElem?_cons_zero] at hit
    obtain ⟨rfl, hz⟩ := Prod.mk.inj (Option.some.inj hit.symm)
    rw [hz] at own
    have data : Ev.acc ⟨sharedWord t o,op⟩ =
        .acc ⟨sharedWord t 1024,warpAdd (v%2^32) b⟩ := List.mem_singleton.mp (mem_flat own)
    obtain ⟨eq,hop⟩ := Lachesis.Access.mk.inj (Ev.acc.inj data)
    refine ⟨Access.word_inj eq,?_,.inr ⟨rfl,⟨_,_,hop⟩,?_⟩⟩
    · rw [hz]; intro _ _ _; exact Quiet.add
    · rw [Lane.atom,weight.quiet Quiet.add] at w6
      rw [dec,hj,List.append_assoc,List.append_assoc,List.take_left]
      omega
  rw [List.getElem?_append_left early] at hit
  by_cases opn : h.j < (opening t y).length
  · unfold head at hit
    rw [List.append_assoc,List.append_assoc,List.getElem?_append_left opn] at hit
    have g0 : h.j ≠ 0 := by
      intro hh
      rw [hh] at hit
      exact ne (Prod.mk.inj (Option.some.inj hit)).1.symm
    unfold opening at opn
    split at opn
    case isFalse => simp only [List.length_cons,List.length_nil] at opn; omega
    rename_i lead
    have hj : h.j = 1 := by simp only [List.length_cons,List.length_nil] at opn; omega
    rw [hj,opening,ite_eq_left lead] at hit
    have hz : h.z = Action.writes .weak [sharedWord t 1024] [0] := (Prod.mk.inj (Option.some.inj hit)).2.symm
    have hp : pc = 588 := (Prod.mk.inj (Option.some.inj hit)).1.symm
    rw [hz] at own
    have data : Ev.acc ⟨sharedWord t o,op⟩ =
        .acc ⟨sharedWord t 1024,.write .weak 0⟩ := List.mem_singleton.mp (mem_flat own)
    obtain ⟨off,hop⟩ := Lachesis.Access.mk.inj (Ev.acc.inj data)
    refine ⟨Access.word_inj off,?_,.inl ⟨hp,lead,hop,hj,?_⟩⟩
    · rw [hz]; intro _ _ _; exact Quiet.writes
    · rw [hj,eq]
      exact weight.quiet Quiet.reads 585
  unfold head at hit
  rw [List.append_assoc,List.append_assoc,List.getElem?_append_right (by omega)] at hit
  have mem := List.mem_of_getElem? hit
  simp only [List.mem_append] at mem
  rcases mem with hbar|hload|hstep
  · obtain ⟨ep,_⟩ := Prod.mk.inj (List.mem_singleton.mp hbar)
    subst pc
    exact (impossible (Meeting.of_item (pc := Site.pivot) rfl hbar)).elim
  · obtain ⟨j,_,he⟩ := List.mem_map.mp hload
    rw [←(Prod.mk.inj he).2] at own
    have data : Ev.acc ⟨sharedWord t o,op⟩ =
        .acc ⟨sharedWord t (2080+4*cursor 1 t.2.2.val j),.read .weak .ret ((q j).1.own 0)⟩ :=
      List.mem_singleton.mp (mem_flat own)
    have := Access.word_inj (Lachesis.Access.mk.inj (Ev.acc.inj data)).1
    omega
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hstep
    have hj' : j < 5 := by rw [←len]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨_,_,_,_,hx,rp⟩ := rep j hj'
    obtain ⟨eqp,eqz⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans hx))
    exact (impossible (eqp.symm ▸ eqz.symm ▸ Meeting.of_reply hj' rp)).elim

end Lachesis.TopkMask.Radix.Row
#print axioms Lachesis.TopkMask.Radix.Row.MaskAt.scratch
