import Kernels.TopkMask.LaneSite

/-! # What a warp or block meeting can touch

A successful warp exchange has exactly an arrival and a wait on its
own word. A successful block barrier continues with a second arrival
and wait on barrier zero. Failed records add no accesses. In particular
all accesses in either case read one object at a resource location.
-/

namespace Lachesis.TopkMask.Lane.Meeting
open Front Exec
variable {S : Launches} {t : S.Thread} {m pc i k j : Nat} {r : Record}
  {x : Ev (Option Nat × Loc)} {l : Option Nat × Loc}

theorem of_reply {v d u w : Nat} (hi : i < 5)
    (hr : Reply (S.prog.env t) m (Site.shuffle i) v d r u w) : Meeting t m (Site.shuffle i) r := by
  refine .shuffle ?_ hr
  unfold IsBar
  rw [(lines i hi).1]
  intro he
  cases he

theorem of_item {y : Told} {p : Nat} (line : IsBar pc)
    (hr : (p,r) ∈ Bar.item t pc m y) : Meeting t m pc r := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hr)
  exact .bar line y

theorem access {a : Access (Option Nat × Loc) Empty .thread} (hm : Meeting t m pc r)
    (hr : (r.own[k]?).bind (·[j]?) = some (.acc a)) :
    ∃ y : Told,
      a = ⟨[(S.prog.env t).meet full m], .rmw .weak .rendezvousArrive none (y.own 0)⟩ ∨
      a = ⟨[(S.prog.env t).meet full m],
        .read .weak (.wait (.reached ((S.prog.env t).peers full))) (y.own 1)⟩ ∨
      a = ⟨[(S.prog.env t).bar 0], .rmw (.strong (.relaxed,.release) .cta)
        (.bar (0,none) 0 1024 1) none (y.own 2)⟩ ∨
      a = ⟨[(S.prog.env t).bar 0],
        .read (.strong .acquire .cta) (.wait (.past (y.own 2).phase)) (y.own 3)⟩ := by
  have h := mem_flat hr
  cases hm with
  | bar _ y =>
    refine ⟨y,?_⟩
    split at h <;> simp [Bar.arrival,Bar.failed,barEvs,syncEvs,meetEv] at h
    exact h
  | shuffle _ rep =>
    cases rep with
    | mismatch => simp at h
    | returned y | missing y =>
      refine ⟨y,?_⟩
      simp [record,StepOut.fail,syncEvs,meetEv] at h
      exact h.imp_right Or.inl

theorem place (hm : Meeting t m pc r) (hr : (r.own[k]?).bind (·[j]?) = some x)
    (hl : l ∈ x.fp) : l = (S.prog.env t).meet full m ∨ l = (S.prog.env t).bar 0 := by
  cases x with
  | acc a =>
    obtain ⟨_,rfl|rfl|rfl|rfl⟩ := hm.access hr
    all_goals simp [Ev.fp] at hl; simp [hl]
  | meet z o y => exact .inl ((List.mem_singleton.mp hl).trans (hm.offer hr).1)
  | _ => cases hl

theorem space (hm : Meeting t m pc r) (H : History S) {e : H.E} {q}
    (he : H.X.ev e = .own t q k x) (hr : (r.own[k]?).bind (·[j]?) = some x)
    (hl : H.X.In e l) : H.X.space l = .res := by
  rw [In,fp_own he] at hl
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  rw [H.graph.space]
  rcases hm.place hr hz with rfl|rfl
  · rw [History.meet]
    exact Launches.space_byte t.1 (.meet t.2.1.val (t.2.2.val/32) full m)
  · rw [History.bar]
    exact Launches.space_byte t.1 (.bar t.2.1.val 0)

variable {H : History S} {e : H.E}

theorem word (hm : Meeting t m pc r) {q}
    (he : H.X.ev e = .own t q k x) (hr : (r.own[k]?).bind (·[j]?) = some x)
    (mem : H.X.IsMemOp e) (hl : H.X.In e l) :
    H.X.fp e = [l] ∧ H.X.Reads e ∧ H.X.obj e ∧ ¬ H.X.mbUpdate e := by
  have ha : ∃ a, x = .acc a := by
    cases x with
    | acc a => exact ⟨a,rfl⟩
    | _ => simp [IsMemOp,Reads,Writes,acc?,he] at mem
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨_,rfl|rfl|rfl|rfl⟩ := hm.access hr
  all_goals
    simp only [In,fp_own he,Ev.fp,List.map_cons,List.map_nil,List.mem_singleton] at hl
    rw [fp_own he,hl]
    exact ⟨rfl,by simp [Reads,acc?,he,Op.reads],
      by simp [obj,acc?,he,Op.obj,Cond.obj,Upd.obj],by simp [mbUpdate,upd?,acc?,he]⟩

theorem atomic {u : S.Thread} {m' pc' k' j' : Nat} {r' : Record} {b : H.E} {q q' y}
    (hm : Meeting t m pc r) (hm' : Meeting u m' pc' r')
    (he : H.X.ev e = .own t q k x) (hb : H.X.ev b = .own u q' k' y)
    (hr : (r.own[k]?).bind (·[j]?) = some x)
    (hr' : (r'.own[k']?).bind (·[j']?) = some y)
    (me : H.X.IsMemOp e) (mb : H.X.IsMemOp b) (he' : H.X.In e l) (hb' : H.X.In b l) :
    H.X.AtomicWith e b := by
  obtain ⟨fe,_,oe,_⟩ := hm.word he hr me he'
  obtain ⟨fb,_,ob,_⟩ := hm'.word hb hr' mb hb'
  exact .inr ⟨oe,ob,fun l' => by rw [In,In,fe,fb]⟩

end Lachesis.TopkMask.Lane.Meeting
#print axioms Lachesis.TopkMask.Lane.Meeting.space
#print axioms Lachesis.TopkMask.Lane.Meeting.atomic
