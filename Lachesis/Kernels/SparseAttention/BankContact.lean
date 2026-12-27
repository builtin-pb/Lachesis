import Kernels.SparseAttention.BankSeed
import Kernels.SparseAttention.BankValue

/-! # All performed accesses at a pipeline word -/

namespace Lachesis.SparseAttention.Bank
open Front CLC Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i j l p o : Nat} {w : Address} {c : Fin k.nctas} {r : Rec} {e a : H.E}

inductive Contact (H : History k d) (t : Thread k) (i o : Nat) (e : H.E) : Prop
  | init {n} (h : Fresh H t i o e n)
  | test {n v} (site : H.AtTick t i (.wait o n))
      (he : H.X.ev e = .own t (t,i) 0 (tested t.1 o n v))
  | wait {n v} (site : H.AtTick t i (.wait o n))
      (he : H.X.ev e = .own t (t,i) 1 (waited t.1 o n v))
  | seat {m s p} (h : Seat H t i o m p e s)

theorem at_byte (w : Address) (h : w.val ≤ p ∧ p < w.val+8) : Cell p := by
  have e := w.2
  unfold Cell at *
  omega

theorem Clock.record (C : Clock H) (past : H.Past t i) (hr : (H.runs t)[i]? = some r)
    (hit : Touch r (sm c p)) (hp : w.val ≤ p ∧ p < w.val+8) :
    t.1 = c ∧ ((∃ n, i < H.start t ∧ r = History.fresh t.1 (w.val,n)) ∨
      ∃ a, H.AtTick t i a ∧ Tag t.1 a r ∧ a.offset = w.val) := by
  have cell := at_byte w hp
  have al := w.2.2
  rcases C.hit past hr cell hit with ⟨⟨o,n⟩,rfl⟩|⟨op,h,tag⟩
  · have early : i < H.start t := Nat.lt_of_not_ge (fun le => History.notFresh past le hr)
    have mem := List.mem_of_getElem? (History.seed_at past early hr (touched cell hit))
    have hl : sm c p ∈ mb t.1 o := by simpa [Touch,History.fresh] using hit
    obtain ⟨hc,lo,hi⟩ := mem_word.mp hl
    have : o%8 = 0 := (countAt mem (lt_of_le_of_lt lo cell.2)).1.2.2
    obtain e : o = w.val := by omega
    subst o
    exact ⟨Fin.ext hc.symm,.inl ⟨n,early,rfl⟩⟩
  obtain ⟨hc,lo,hi⟩ := mem_word.mp (tag.hit cell hit)
  have := tag.word.2.2
  exact ⟨Fin.ext hc.symm,.inr ⟨op,h,tag,by omega⟩⟩

theorem Clock.own_contact (C : Clock H) {z : Access Loc Empty .thread}
    (he : H.X.ev e = .own t (t,i) j (.acc z))
    (hp : w.val ≤ p ∧ p < w.val+8) (hl : sm c p ∈ z.fp) :
    t.1 = c ∧ Contact H t i w.val e := by
  obtain ⟨_,l,eq,ho⟩ := H.own he
  cases eq
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
  have touch : Touch r (sm c p) := by
    obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hm
    exact .inl ⟨st,List.mem_of_getElem? hs,z,List.mem_of_getElem? hz,hl⟩
  obtain ⟨hc,h⟩ := C.record (H.past_of he) hr touch hp
  refine ⟨hc,?_⟩
  rcases h with ⟨n,pre,rfl⟩ | ⟨op,site,tag,eq⟩
  · rcases j with _|j <;> rcases l with _|l <;> simp [History.fresh] at hm
    subst z; exact .init ⟨pre,hr,he⟩
  have cell : Cell op.offset := eq.symm ▸ w.2.1
  rw [← eq]
  obtain ⟨_,hr',_,origin⟩ := C.tag site
  cases hr.symm.trans hr'
  cases tag with
  | @wait o n u v =>
    rcases j with _|_|j <;> rcases l with _|l <;> simp [Shield.waitRec] at hm
    · subst z; exact .test (v := u) site he
    · subst z; exact .wait (v := v) site he
  | @arrive o n s v _ hs =>
    rcases j with _|j <;> rcases l with _|l <;> simp [Shield.arriveRec] at hm
    subst z
    obtain ⟨p,hp⟩ := C.label site cell
    refine .seat ⟨site,hp,?_⟩
    simp only [MbOp.offset]
    rw [hp.announced (C.pledged site cell hs)]
    exact .own he trivial
  | complete _ box hs =>
    rcases j with _|j <;> rcases l with _|l <;> simp at hm
    subst z
    obtain ⟨p,hp⟩ := C.label site cell
    refine .seat ⟨site,hp,?_⟩
    simp only [MbOp.offset]
    rw [Index.skipped (H := H) (t := t) hp hs box (origin.skip (H := H) (t := t) box hs)]
    exact .own he trivial
  | _ => rcases j with _|j <;> rcases l with _|l <;> simp [tileRec,Shield.askRec] at hm

end Lachesis.SparseAttention.Bank
