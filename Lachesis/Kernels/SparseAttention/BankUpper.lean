import Kernels.SparseAttention.BankProgram
import Kernels.SparseAttention.MemoryActual

/-! # All uses of the high shared words

Only the allocation prologue may touch the handle. All mask and
exchange reads are direct loads by a softmax lane, including in a
prefix of a failed or stalled CTA. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {o c i p n : Nat} {a : MbOp} {tick : Option MbOp} {r : Rec} {e : H.E} {boot : Prop}

def Used (boot : Prop) (o : Nat) :=
  o < 229640 ∨ boot ∧ 229648 ≤ o ∧ o < 229652 ∨ 229664 ≤ o ∧ o < 230704

theorem Safe.used {wr : Bool} (h : Safe (sm c o) wr boot) : Used boot o := by
  have := (h _ _ rfl).2.2
  unfold Used
  rcases this with h|h|⟨b,h⟩|h
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (.inl ⟨b,h⟩)
  · exact .inr (.inr (by omega))

theorem Clean.low {fp : List Loc} (h : Clean fp) (hl : sm c o ∈ fp) : o < 229376 := by
  have hs := (h _ hl _ _ rfl).2.2
  rcases hs with h|h|⟨no,_⟩|⟨no,_⟩ <;> first | omega | contradiction


theorem Tag.used (tag : Tag n a r) (ht : Touch r (sm c o)) : Used boot o := by
  have key {s : Nat} (w : Word s) (hl : sm c o ∈ mb n s) : Used boot o :=
    .inl ((CLC.mem_word.mp hl).2.2.trans_le w.2.1)
  cases tag with
  | wait h | arrive h _ | commit h _ | complete h _ _ =>
    simp [Touch,Shield.waitRec,Shield.arriveRec,Access.signal] at ht
    exact key h ht
  | rotary =>
    simp [Touch,Access.signal] at ht
    exact key (by unfold Word; decide) ht
  | request =>
    simp [Touch,Shield.askRec,Access.signal,mb,CLC.mem_word] at ht
    unfold Used
    omega
  | tile h _ _ read write zero =>
    unfold tileRec at ht
    split at ht <;> simp [Touch,Access.signal] at ht
    all_goals
      repeat' first | exact key h ht | exact .inl ((read.low ht).trans (by decide)) |
        exact .inl ((write.low ht).trans (by decide)) | exact .inl ((zero.low ht).trans (by decide)) |
        rcases ht with ht|ht

private theorem slot_used (slot : Slot o) : Used boot o := by
  unfold Slot Soft.PeerByte Mask at slot
  unfold Used
  omega


theorem Packet.used (pkt : Packet boot t tick r) (ht : Touch r (sm c o)) : Used boot o := by
  cases pkt with
  | idle h =>
    rcases ht with ⟨st,hs,a,ha,hl⟩|⟨st,hs,a,ha,hl⟩
    · exact (h.own _ hs _ ha _ hl).used
    · exact .inl ((Clean.low (h.unit _ hs _ ha) hl).trans (by decide))
  | fresh range =>
    simp [Touch,History.fresh,mb,CLC.mem_word] at ht
    exact .inl (ht.2.2.trans_le range.2.1)
  | tick tag => exact tag.used ht
  | soft hw away =>
    simp [Touch] at ht
    exact slot_used (.inl (away _ ht _ _ rfl))
  | mask hw hl hs =>
    simp [Touch,sm] at ht
    exact .inl (by omega)
  | fetch hw slots =>
    rcases ht with ⟨st,hs,a,ha,hl⟩|⟨st,hs,_⟩
    · obtain rfl := List.mem_singleton.mp hs
      obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp ha
      cases eq
      obtain ⟨p,hp,h⟩ := slots _ (List.fst_mem_of_mem_zipIdx hj) _ hl
      unfold sm at hp
      cases hp
      exact slot_used h
    · cases hs

theorem Packet.no_handle (pkt : Packet False t tick r) (ho : 229648 ≤ o ∧ o < 229652) :
    ¬ Touch r (sm c o) := by
  intro ht
  rcases pkt.used ht with h|⟨h,_⟩|h <;> first | contradiction | omega


theorem accessible (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (hl : H.X.In e (sm c o)) :
    ∃ t i r tick, (H.runs t)[i]? = some r ∧ Packet True t tick r ∧
      Memory.Occurs H e t i r ∧ Touch r (sm c o) := by
  obtain ⟨t,i,r,hr,at_⟩ := Memory.locate hm hi
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,x,path,node⟩ := script.locate at_.past hr at_.nonempty
  have pkt := (packet (H := H) H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node).1
  refine ⟨t,i,r,_,hr,pkt,at_,?_⟩
  cases at_ with
  | own he hs =>
    obtain ⟨_,hs,hx⟩ := Option.bind_eq_some_iff.mp hs
    exact .inl ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? hx,
      by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl⟩
  | unit he _ hs eq =>
    obtain ⟨_,hs,hx⟩ := Option.bind_eq_some_iff.mp hs
    exact .inr ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? hx,
      by rw [← eq.fp.1]; simpa [Exec.In,Exec.fp,he] using hl⟩


theorem slotReader (slot : Slot o) (rd : H.X.Reads e) (hl : H.X.In e (sm c o)) :
    ∃ (t : Thread k) (i : Nat) (fp : List Loc) (v : Val),
      wp t < 4 ∧ t.1.val = c ∧ H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩) := by
  obtain ⟨t,i,r,tick,_,pkt,at_,touch⟩ := accessible rd.not_init (.inl rd) hl
  cases pkt with
  | idle h =>
    have no {wr boot} (s : Safe (sm c o) wr boot) : False := by
      have := (s _ _ rfl).2.2
      unfold Slot Soft.PeerByte Mask at slot
      omega
    rcases touch with ⟨st,hs,a,ha,mem⟩|⟨st,hs,a,ha,mem⟩
    · exact (no (h.own _ hs _ ha _ mem)).elim
    · exact (no (h.unit _ hs _ ha _ mem)).elim
  | fresh w =>
    simp [Touch,History.fresh] at touch
    exact (w.away touch slot).elim
  | tick tag => exact (tag.at_word touch slot).elim
  | soft | mask =>
    cases at_ with
    | @own p j a he hr =>
      rcases p with _|p <;> rcases j with _|j <;> simp at hr
      subst a
      simp [Reads,Exec.acc?,he,Op.reads] at rd
    | unit _ _ hr _ => simp at hr

  | fetch hw slots =>
    cases at_ with
    | @own p j a he hr =>
      rcases p with _|p <;> simp only [List.getElem?_cons_zero,Option.bind_some,
        List.getElem?_cons_succ,List.getElem?_nil,Option.bind_none] at hr
      · obtain ⟨⟨fp,n⟩,hn,eq⟩ := List.mem_map.mp (List.mem_of_getElem? hr)
        cases eq
        have mem : sm c o ∈ fp := by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl
        obtain ⟨p,hp,_⟩ := slots _ (List.fst_mem_of_mem_zipIdx hn) _ mem
        unfold sm at hp
        cases hp
        exact ⟨_,_,_,_,hw,rfl,he⟩
      · contradiction
    | unit _ _ hr _ => simp at hr

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.slotReader

