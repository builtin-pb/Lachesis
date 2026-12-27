import Kernels.SparseAttention.BankContact

/-! # Which unit events can be arrivals -/

namespace Lachesis.SparseAttention.Bank
open Front CLC Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i j u p o : Nat} {w : Address} {c : Fin k.nctas} {r : Rec} {e a : H.E}

private theorem tile_hit {src dst pad : List Loc} {x y : Val} {b : Access Loc Nat .unit}
    (read : Clean src) (write : Clean dst) (zero : Clean pad) (cell : Cell p)
    (hm : ((tileRec src dst (mb t.1 o) pad (payment o) x y).unit[u]?).bind
      (·[j]?) = some b) (hl : sm c p ∈ b.fp) :
    b = .signal (mb t.1 o) (.mb 0 (-(payment o : Int))) y := by
  have no {ls : List Loc} (h : Clean ls) : sm c p ∉ ls :=
    fun e => (h _ e c p rfl).1 cell
  unfold tileRec at hm
  split at hm <;> rcases u with _|u <;> rcases j with _|_|_|_|j <;> simp at hm
  all_goals subst b; first | rfl | exact (no read hl).elim | exact (no write hl).elim | exact (no zero hl).elim

theorem Clock.unit_contact (C : Clock H) {z : Access Loc H.E .unit}
    (he : H.X.ev e = .unit a z)
    (hp : w.val ≤ p ∧ p < w.val+8) (hl : sm c p ∈ z.fp) :
    ∃ t : Thread k, ∃ i, t.1 = c ∧ Contact H t i w.val e := by
  obtain ⟨t,i,r,y,u,j,b,ha,hr,hm,hz⟩ := unit_at he
  rw [hz.fp.1] at hl
  have hit : Touch r (sm c p) := by
    obtain ⟨st,hs,h⟩ := Option.bind_eq_some_iff.mp hm
    exact .inr ⟨st,List.mem_of_getElem? hs,b,List.mem_of_getElem? h,hl⟩
  obtain ⟨hc,h⟩ := C.record (H.past_of ha) hr hit hp
  refine ⟨t,i,hc,?_⟩
  rcases h with ⟨_,_,rfl⟩|⟨op,site,tag,eq⟩
  · simp [History.fresh] at hm
  have cell : Cell op.offset := eq.symm ▸ w.2.1
  rw [← eq]
  obtain ⟨_,hr',_,origin⟩ := C.tag site
  cases hr.symm.trans hr'
  obtain ⟨_,l,ok,ho⟩ := H.own ha
  cases ok
  rw [own_at hr] at ho
  cases tag with
  | wait | arrive | complete => simp [Shield.waitRec,Shield.arriveRec] at hm
  | request => exact (Nat.lt_irrefl _ cell.2).elim
  | tile _ box hs read write zero =>
    rcases l with _|l <;> simp [tileRec] at ho
    subst y
    obtain rfl := tile_hit read write zero (at_byte _ hp) hm hl
    obtain rfl := hz.signal
    obtain ⟨p,hp⟩ := C.label site cell
    refine .seat ⟨site,hp,?_⟩
    simp only [MbOp.offset]
    rw [Index.copy (H := H) (t := t) hp hs box (fun hg =>
      origin.skip (H := H) (t := t) hg hs)]
    exact .signal ha he
  | commit _ box =>
    rcases l with _|l <;> simp at ho
    subst y
    rcases u with _|u <;> rcases j with _|j <;> simp at hm
    subst b
    obtain rfl := hz.signal
    obtain ⟨p,hp⟩ := C.label site cell
    refine .seat ⟨site,hp,?_⟩
    simp only [MbOp.offset]
    rw [Index.committed (H := H) (t := t) hp box]
    exact .signal ha he
  | rotary =>
    rcases l with _|l <;> simp at ho
    subst y
    rcases u with _|u <;> rcases j with _|j <;> simp at hm
    subst b
    obtain rfl := hz.signal
    obtain ⟨p,hp⟩ := C.label site cell
    refine .seat ⟨site,hp,?_⟩
    simp only [MbOp.offset]
    rw [hp.announced (C.pledged site cell (fun h => (h rfl).elim))]
    exact .signal ha he

theorem Clock.contact (C : Clock H) (hi : ¬H.X.IsInit e) (hp : w.val ≤ p ∧ p < w.val+8)
    (hl : H.X.In e (sm c p)) : ∃ t : Thread k, ∃ i, t.1 = c ∧ Contact H t i w.val e := by
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | own t pair j y =>
    obtain ⟨i,f,rfl,hy⟩ := H.own he
    cases y <;> simp [Exec.In,Exec.fp,he,Ev.fp] at hl
    case meet l o ins =>
      obtain ⟨r,hr,ht⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨_,eq⟩ := H.count hr (l := l) (o := o) (ins := ins) ⟨j,f,ht⟩
      rw [eq] at hl
      cases hl
    exact ⟨_,_,C.own_contact he hp hl⟩
  | unit a z => exact C.unit_contact he hp (by simpa [Exec.In,Exec.fp,he] using hl)

end Lachesis.SparseAttention.Bank
