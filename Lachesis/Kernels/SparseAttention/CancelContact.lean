import Kernels.SparseAttention.CancelPlan

/-! # All instruction accesses and unit writes on the protected bytes -/

namespace Lachesis.SparseAttention.CLC
open Front Shield Exec

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {start : Thread k → Nat} {i j n p m c l : Nat} {a e : H.E} {b : Bool}

theorem mem_word {o : Nat} : sm c p ∈ smBytesAt l o n ↔ c = l ∧ o ≤ p ∧ p < o+n := by
  rw [smBytesAt,List.mem_map]
  constructor
  · rintro ⟨j,hj,he⟩
    rw [List.mem_range] at hj
    unfold sm at he
    cases he
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,h⟩
    exact ⟨p-o,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le h.1]⟩

def tested (c o n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨mb c o,.read (.strong .relaxed .cta) (.test (.parity (n%2 == 0))) v⟩

def loaded (c : Nat) (v : Val) : Ev Loc :=
  .acc ⟨smBytesAt c 230688 16,.read .weak .ret v⟩

def asked (c : Nat) (x : Nat) : Access Loc H.E .unit :=
  ⟨smBytesAt c 230688 16,.write .weak x⟩

namespace Clock
variable {C : Clock H start}

structure Fresh (C : Clock H start) (t : Thread k) (i : Nat) (e : H.E) (b : Bool) : Prop where
  pre : i < start t
  rec_ : (H.runs t)[i]? = some (initRec t.1 b)
  ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨mb t.1 (offset b),.fresh (count b)⟩)

inductive Contact (C : Clock H start) (t : Thread k) (i : Nat) (e : H.E) : Prop
  | init {b : Bool} (h : C.Fresh t i e b)
  | look {b : Bool} {n : Nat} {v : Val} (hd : C.Due t i b n)
      (he : H.X.ev e = .own t (t,i) 0 (tested t.1 (offset b) n v))
  | wait {b : Bool} {n : Nat} {v : Val} (hd : C.Due t i b n)
      (he : H.X.ev e = .own t (t,i) 1 (waited t.1 (offset b) n v))
  | seat {b : Bool} {n p : Nat} (h : C.Seat t i n e b p)
  | tell {n : Nat} {v : Val} (h : C.Hit t i n 5) (ht : Reader t)
      (he : H.X.ev e = .own t (t,i) 0 (loaded t.1 v))
  | put {n x : Nat} {s : H.E} (h : C.Hit t i n 2) (hw : t.2.val = 296)
      (hs : H.X.ev s = .own t (t,i) 0 (.issue (.tryCancel x)))
      (he : H.X.ev e = .unit s (asked (H := H) t.1 x))

private theorem own_mark {z : Access Loc Empty .thread} {r : Rec}
    (he : H.X.ev e = .own t (t,i) j (.acc z))
    (hm : (r.own[j]?).bind (·[l]?) = some (.acc z))
    (h : C.Hit t i n m) (hr : Mark t n m r) : C.Contact t i e := by
  have query {o u v n b} (hd : C.Due t i b n) (ho : offset b = o)
      (hm : ((waitRec t.1 o n u v).own[j]?).bind (·[l]?) = some (.acc z)) :
      C.Contact t i e := by
    subst o
    rcases j with _ | _ | j <;> rcases l with _ | l <;> simp [waitRec] at hm
    · subst z; exact .look (v := u) hd he
    · subst z; exact .wait (v := v) hd he
  cases hr with
  | ready hw => exact query (.ready hw h) rfl hm
  | wait => exact query (.wait h) rfl hm
  | fence => rcases j with _|j <;> rcases l with _|l <;> simp [fenceRec] at hm
  | ask => rcases j with _|j <;> rcases l with _|l <;> simp [askRec] at hm
  | @pledge v hw =>
    rcases j with _|j <;> rcases l with _|l <;> simp [arriveRec] at hm
    subst z; exact .seat (.pledge (v := v) hw h he)
  | @note v ht =>
    rcases j with _|j <;> rcases l with _|l <;> simp [arriveRec] at hm
    subst z; exact .seat (.note (v := v) ht h he)
  | @told v ht =>
    rcases j with _|j <;> rcases l with _|l <;> simp [toldRec] at hm
    subst z; exact .tell (v := v) h ht he

theorem own_contact (C : Clock H start) {z : Access Loc Empty .thread}
    (he : H.X.ev e = .own t (t,i) j (.acc z))
    (hp : Protected p) (hl : sm c p ∈ z.fp) : C.Contact t i e := by
  obtain ⟨_,l,eq,ho⟩ := H.own he
  cases eq
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
  have hmem : ∃ st ∈ r.own, Ev.acc z ∈ st := by
    obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hm
    exact ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hz⟩
  obtain ⟨st,hs,hz⟩ := hmem
  have past := H.past_of he
  rcases lt_or_ge i (start t) with hi|hi
  · rcases (C.pre past hi hr).2 with h | ⟨b,rfl⟩
    · exact (h.1 st hs z hz c p hl hp).elim
    rcases j with _|j <;> rcases l with _|l <;> simp [initRec] at hm
    subst z; exact .init ⟨hi,hr,he⟩
  have site : C.Site t i := ⟨past,hi,(List.getElem?_eq_some_iff.mp hr).1⟩
  rcases site.classified hr with ⟨h,_,_⟩ | ⟨_,_,_,h,hm',_⟩
  · exact ((h.own st hs z hz _ hl).1 c p rfl).1 hp |>.elim
  exact own_mark he hm h hm'

theorem unit_contact (C : Clock H start) {z : Access Loc H.E .unit}
    (he : H.X.ev e = .unit a z) (hw : z.op.writes = true)
    (hp : Protected p) (hl : sm c p ∈ z.fp) : ∃ t i, C.Contact t i e := by
  obtain ⟨t,i,r,y,u,j,z',ha,hr,hm,hz⟩ := unit_at he
  have past := H.past_of ha
  have hmem : ∃ st ∈ r.unit, z' ∈ st := by
    obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hm
    exact ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hz⟩
  obtain ⟨st,hs,hz'⟩ := hmem
  rw [hz.fp.1] at hl
  rw [hz.fp.2.1] at hw
  rcases lt_or_ge i (start t) with hi|hi
  · rcases (C.pre past hi hr).2 with h | ⟨b,rfl⟩
    · exact (h.2 st hs z' hz' c p hl hp).elim
    simp [initRec] at hs
  have site : C.Site t i := ⟨past,hi,(List.getElem?_eq_some_iff.mp hr).1⟩
  rcases site.classified hr with ⟨h,_,_⟩ | ⟨n,m,_,h,hm',_⟩
  · exact ((h.unit st hs z' hz' _ hl).2 hw c p rfl).1 hp |>.elim
  cases hm' <;> try (solve | cases hs)
  have ht : t.2.val = 296 := by assumption
  obtain ⟨_,j',eq,hj⟩ := H.own ha
  cases eq
  rw [own_at hr] at hj
  rcases j' with _|j' <;> simp [askRec] at hj
  subst y
  refine ⟨t,i,?_⟩
  rcases u with _|u <;> rcases j with _|_|j <;> simp [askRec] at hm
  · subst z'
    rw [hz.write] at he
    exact .put h ht ha he
  · subst z'
    rw [hz.signal] at he
    exact .seat (.signal ht h ha he)

theorem contact (C : Clock H start) (hn : ¬H.X.IsInit e)
    (hh : H.X.Writes e ∨ H.X.obj e ∨ H.X.blocks e) (hp : Protected p)
    (hl : H.X.In e (sm c p)) : ∃ t i, C.Contact t i e := by
  cases he : H.X.ev e with
  | init => exact (hn ⟨_,_,he⟩).elim
  | own t pair j y =>
    obtain ⟨i,_,rfl,_⟩ := H.own he
    cases y <;> simp [Writes,Exec.acc?,obj,blocks,he] at hh
    exact ⟨_,_,C.own_contact he hp (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl)⟩
  | unit a z =>
    have hw : z.op.writes = true := by
      simp only [Writes,Exec.acc?,obj,blocks,he,Option.any_some] at hh
      cases h : z.op with
      | read _ u _ => cases u; rw [h] at hh; cases hh with
        | inl h => cases h
        | inr h => rcases h with h|h <;> cases h
      | _ => rfl
    exact C.unit_contact he hw hp (by simpa [Exec.In,Exec.fp,he] using hl)

end Clock
end Lachesis.SparseAttention.CLC
