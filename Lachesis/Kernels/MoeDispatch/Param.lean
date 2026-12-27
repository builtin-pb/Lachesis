import Proofs.Kit.Launches
import Kernels.MoeDispatch.OrderExit
import Proofs.Kit.Warp.Sites

/-! # A launch's parameter is read-only

The first cut in a thread can only use the host parameters if even later instructions on an issued path cannot change them. Strip the address renaming of each launch and check all instructions, including steps past failure. -/

namespace Lachesis.Dispatch
open Front Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 2400000

private theorem bodies : ∀ d ∈ programs,
    d.paired = false ∧ (d.V.vars.map (·.name)).Nodup ∧
    d.body.all (fun p => !Warp.writesParam p.2) := by
  decide +kernel

namespace History
variable {S : Launches} {C : Calls} (H : History S C)

include H in
private theorem late_keeps (t : S.Thread) {s r z}
    (hv : Valid (Launches.late S.launches[t.1]
      ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)) s r z) :
    (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes →
      ∀ l ∈ b.fp, S.launches[t.1].d.V.spaceOf l ≠ .param) ∧
    ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, S.launches[t.1].d.V.spaceOf l ≠ .param := by
  obtain ⟨hp,hn,hw⟩ := bodies _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1
  let e := Launches.late S.launches[t.1] ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)
  have pair : e.pair = none := by
    unfold e Launches.late
    split <;> exact Warp.env_pair hp _
  have multi : e.multi = [] := by unfold e Launches.late; split <;> rfl
  obtain ⟨g,i,hc,hu,pre,sync,post,he,hs,hpre,hpost⟩ := Warp.step_fp pair hv multi
  have hi : Warp.writesParam i = false := by
    rcases Launches.late_mem (List.mem_of_getElem? hc) with hm | h | h
    · simpa using List.all_eq_true.mp hw _ hm
    · cases h; rfl
    · cases h; rfl
  have placed {l} (h : Warp.Placed e i true l) : S.launches[t.1].d.V.spaceOf l ≠ .param := by
    unfold e Launches.late at h
    split at h <;> exact Warp.placed_np hn (t := t.2) hi h
  have meet (a b) : S.launches[t.1].d.V.spaceOf (e.meet a b) ≠ .param := by
    unfold e Launches.late
    split <;> intro ht <;> cases ht
  have beside {sy la : Bool} {b : Access Loc Empty .thread}
      (hb : Warp.Beside (Warp.Placed e i) e s (i.maskAt e s) sy la (.acc b)) :
      b.op.writes → ∀ l ∈ b.fp, S.launches[t.1].d.V.spaceOf l ≠ .param := by
    rintro h l hl
    rcases hb with p|⟨_,_,fp,_⟩
    · exact placed (by simpa [h] using p l hl)
    · rw [fp, List.mem_singleton] at hl
      subst l
      exact meet _ _
  refine ⟨fun st hst b hbs hw l hl => ?_, fun us hus b hb hw l hl =>
    placed (by simpa [hw] using hu us hus b hb l hl)⟩
  rw [he, List.mem_append, List.mem_append] at hst
  rcases hst with (hst|hst)|hst
  · exact beside (hpre st hst _ hbs) hw l hl
  · rcases hs with rfl | ⟨x, ord, told, rfl⟩
    · simp at hst
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl|rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> subst hl <;>
        exact meet _ _
  · exact beside (hpost st hst _ hbs) hw l hl

private def KeepsParams (S : Launches) (r : StepOut (Option Nat × Loc)) : Prop :=
  let I := ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host
  (∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ l ∈ a.fp, S.prog.space (I.byte l) ≠ .param) ∧
  (∀ a ∈ r.unit.flatten, a.op.writes → ∀ l ∈ a.fp, S.prog.space (I.byte l) ≠ .param)

include H in
private theorem valid_keeps (t : S.Thread) {s r z} (h : Valid (S.prog.env t) s r z) :
    KeepsParams S r := by
  have rename {l : Loc} (h : S.launches[t.1].d.V.spaceOf l ≠ .param) :
      S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte
        (some t.1.val, l)) ≠ .param :=
    fun hp => h ((Launches.space_byte t.1 l).symm.trans hp)
  have plain : S.launches[t.1].multi = [] := by rw [H.contract.call]; rfl
  have eq : S.prog.env t =
      (Launches.late S.launches[t.1] ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)).map
        (fun l => (some t.1.val, l)) (S.prog.env t).pair := by
    conv => lhs; rw [Launches.env_own, Launches.own_plain plain]
  have ren : Pair.Renames (fun l => (some t.1.val, l))
      (Launches.late S.launches[t.1] ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)).pair
      (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [eq] at h
  obtain ⟨q, hq, rfl⟩ := (Rename.valid ren).mp h
  have ok := H.late_keeps t hq
  constructor
  · intro a hm
    obtain ⟨b, hb, rfl⟩ := Launches.mem_acc hm
    obtain ⟨st, hs, hb⟩ := List.mem_flatten.mp hb
    intro hw l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact rename (ok.1 st hs b hb hw l0 hl0)
  · intro a hm
    obtain ⟨b, hb, rfl⟩ := Launches.mem_unit hm
    obtain ⟨st, hs, hb⟩ := List.mem_flatten.mp hb
    intro hw l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact rename (ok.2 st hs b hb hw l0 hl0)

private theorem issued_keeps {t : S.Thread} {i : Nat} {r} (hr : (H.runs t)[i]? = some r) :
    KeepsParams S r := by
  obtain ⟨_, hz⟩ := H.issued.1 t
  obtain ⟨_, _, _, h, _⟩ := issues_at hz hr
  rcases h with h | h
  · exact H.valid_keeps t h
  cases h with
  | error => simp [KeepsParams, StepOut.fail]
  | unset _ _ _ hv _ =>
    simpa [KeepsParams, StepOut.fail] using H.valid_keeps t hv

theorem param_only {e : H.E} {l} (hp : H.X.space l = .param)
    (hw : H.X.Writes e) (hin : H.X.In e l) : H.X.IsInit e := by
  rw [H.graph.space] at hp
  obtain ⟨name, _, _, hn, _⟩ := H.graph
  cases he : H.X.ev e with
  | init b v => exact ⟨b,v,he⟩
  | own t q k x =>
    obtain ⟨_,_,_,hm⟩ := H.own he
    simp only [ownAt, Option.bind_eq_some_iff] at hm
    obtain ⟨r,hr,st,hs,hj⟩ := hm
    cases x with
    | acc b =>
      simp only [Writes, acc?, he, Option.any_some, Warp.writes_mapR] at hw
      rw [In, fp_own he] at hin
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hin
      exact ((H.issued_keeps hr).1 b
        (List.mem_flatten.mpr ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩) hw y hy hp).elim
    | _ => simp [Writes, acc?, he] at hw
  | unit i b =>
    obtain ⟨t,n,u,j,r,b0,_,hr,hb0,_,hb⟩ := Prog.unit_name hn he
    simp only [Access.mk.injEq] at hb
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hb0
    simp only [Writes, acc?, he, Option.any_some] at hw
    rw [In, fp_unit he] at hin
    rw [← Warp.writes_mapR name, hb.2, Warp.writes_mapR] at hw
    rw [hb.1] at hin
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hin
    exact ((H.issued_keeps hr).2 b0
      (List.mem_flatten.mpr ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩) hw y hy hp).elim

end History
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.param_only
