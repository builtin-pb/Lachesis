import Kernels.DeepSeekRouter.History
import Kernels.MoeDispatch.Prefix

/-! # Cut a thread at a reply requiring justification

A track continues past the cut with chosen replies and no new events in
the graph. The additional predicate can single out particular instructions,
such as the loads of shared pointers. With no restriction on a reply the
walk retains its actual value. -/

namespace Lachesis.Router
open Front Exec Flow

export AllReduce (Track Record Location readVec writeVec reply refused)

variable {g : Gate} {S : Launches} {a b : Launched}

export Dispatch (issues_at paramBytes argumentRead Supplied supplied Follows)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem layout (g : Gate) : ∀ d ∈ programs g, (d.params.map (·.name)).Nodup ∧
    ∀ p ∈ d.params, ∀ v ∈ d.params, v.name = p.name ∨
      v.base + v.size ≤ p.base ∨ p.base + p.size ≤ v.base := by
  cases g <;> decide +kernel

namespace History
variable (H : History g S a b)
include H

theorem param_names (κ : Fin S.launches.length) :
    (S.launches[κ].d.params.map (·.name)).Nodup :=
  (layout g _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1).1

theorem param_bytes (t : S.Thread) {p : Var} {o n : Nat}
    (hp : p ∈ S.launches[t.1].d.params) (hn : 0 < n)
    (hal : p.align % n = 0) (ho : o % n = 0) (he : o + n ≤ p.size) :
    (S.prog.env t).bytes (.sp .param) n n (p.base + o) =
      some (paramBytes (S := S) t.1 p o n) := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨hnames,hd⟩ := layout g _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1
  have sep : ∀ v ∈ S.launches[κ].d.params, v ≠ p → Apart v.base v.size p.base p.size := by
    intro v hv ne
    exact (hd p hp v hv).resolve_left (fun eq => ne (List.inj_on_of_nodup_map hnames hv hp eq))
  have h := KDecoded.field_bytes hp sep hn hal ho he
  have b := (S.launches[κ].ℓ.kenv S.launches[κ].d c u).bytes _ _ _ _ h
  have eq : (S.prog.env ⟨κ,c,u⟩).bytes =
      ((S.launches[κ].ℓ.env S.launches[κ].d c u).map (fun l => (some κ.val, l)) none).bytes := by
    simp only [Launches.prog]
    split <;> rfl
  rw [eq, Rename.bytes, b, Option.map_some, List.map_map]
  rfl

end History

namespace History
variable (H : History g S a b) (t : S.Thread) (allow : Record → Prop)

structure Prefix extends Track (S.prog.env t) (Follows (S := S) t.1 allow) where
  cut : Nat
  le : cut ≤ (H.runs t).length
  start : state 0 = (S.prog.env t).start
  agree : ∀ i, i < cut → (H.runs t)[i]? = some (recd i)
  running : ∀ i, i < cut → ¬Exited (S.prog.env t) (state i)
  suffix : ∃ z, Issues (S.prog.env t) (state cut) ((H.runs t).drop cut) z
  boundary : ∀ r, (H.runs t)[cut]? = some r →
    recd cut = r ∨ ∃ z, Valid (S.prog.env t) (state cut) r z
  short : ∀ r, (H.runs t)[cut]? = some r → ¬Follows (S := S) t.1 allow r

private theorem split_good (P : Record → Prop) (rs : List Record) :
    ∃ i ≤ rs.length, (∀ r ∈ rs.take i, P r) ∧ ∀ r, rs[i]? = some r → ¬P r := by
  induction rs with
  | nil => exact ⟨0,le_rfl,by simp,by simp⟩
  | cons r rs ih =>
    by_cases h : P r
    · obtain ⟨i,hi,hs,hc⟩ := ih
      exact ⟨i+1, Nat.succ_le_succ hi, by simpa [h] using hs, hc⟩
    · exact ⟨0,Nat.zero_le _,by simp,by simpa using h⟩

theorem prefix_at {z : State} (hi : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    ∃ P : H.Prefix t allow, Issues (S.prog.env t) (P.state P.cut) ((H.runs t).drop P.cut) z := by
  obtain ⟨i,le,hg,hc⟩ := split_good (Follows (S := S) t.1 allow) (H.runs t)
  have split : ∃ s, Issues (S.prog.env t) (S.prog.env t).start ((H.runs t).take i) s ∧
      Issues (S.prog.env t) s ((H.runs t).drop i) z := by
    obtain lt|eq := le.lt_or_eq
    · have hr := List.getElem?_eq_getElem lt
      obtain ⟨a,b,pre,step,rest⟩ := issues_at hi hr
      exact ⟨a,pre,by rw [List.drop_eq_getElem_cons lt]; exact ⟨b,step,rest⟩⟩
    · rw [eq, List.take_length, List.drop_length]
      exact ⟨z,hi,rfl⟩
  obtain ⟨s,pre,post⟩ := split
  have step : ∀ r, (H.runs t)[i]? = some r → ∃ w, Next (S.prog.env t) s r w := by
    intro r hr
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp hr).2] at post
    obtain ⟨w,hn,_⟩ := post
    exact ⟨w,hn⟩
  obtain ⟨T,start,last,right,get⟩ := AllReduce.Track.extend pre hg _ step
  rw [List.length_take, Nat.min_eq_left le] at last right
  subst s
  refine ⟨⟨T,i,le,start,?_,?_,⟨z,post⟩,right,hc⟩,post⟩
  · intro j hj
    have h := List.getElem?_eq_getElem (hj.trans_le le)
    rw [(get (by rw [List.getElem?_take_of_lt hj]; exact h)).1]
    exact h
  intro j hj
  have h := List.getElem?_eq_getElem (hj.trans_le le)
  have hn := (get (by rw [List.getElem?_take_of_lt hj]; exact h)).2
  intro he
  rcases hn with hv|hf
  · unfold Valid at hv
    rw [show (S.prog.env t).code[_]? = none from he] at hv
    exact hv
  · exact hf.noStep.1 he

theorem of_issued : Nonempty (H.Prefix t allow) := by
  obtain ⟨z,hz⟩ := H.issued.1 t
  obtain ⟨P,_⟩ := H.prefix_at t allow hz
  exact ⟨P⟩

namespace Prefix
variable {H : History g S a b} {t : S.Thread} {allow : Record → Prop} (P : H.Prefix t allow)

structure Aligned : Prop where
  whole : H.Present t → P.cut = (H.runs t).length
  seen : ∀ {e : H.E} {i k x}, H.X.ev e = .own t (t,i) k x → i < P.cut

theorem own (ha : P.Aligned) {e : H.E} {i k x} (he : H.X.ev e = .own t (t,i) k x) :
    ∃ j : Nat, ((P.recd i).own[k]?).bind (·[j]?) = some x := by
  obtain ⟨m,j,eq,hm⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj eq).2
  exact ⟨j, by simpa [ownAt, P.agree _ (ha.seen he)] using hm⟩

end Prefix
end History
end Lachesis.Router
