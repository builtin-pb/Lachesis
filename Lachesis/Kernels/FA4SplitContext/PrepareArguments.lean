import Proofs.Kit.Launches
import Kernels.FA4SplitContext.PrepareParams
import Proofs.Kit.Warp.Sites

/-! # A launch's parameter is read-only

The first cut in a thread can only use the host parameters if even later instructions on an issued path cannot change them. Strip the address renaming of each launch and check all instructions, including steps past failure. -/

namespace Lachesis.FA4SplitContext
open Front Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 2400000

private theorem bodies : ∀ d ∈ programs,
    d.paired = false ∧ (d.V.vars.map (·.name)).Nodup ∧
    d.body.all (fun p => !Warp.writesParam p.2) := by
  decide +kernel

namespace History
variable {c : Call} {S : Launches} {A B C : Launched} (H : History c S A B C)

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
  have plain : S.launches[t.1].multi = [] := by
    have h := List.getElem_mem t.1.isLt
    exact (H.contract.device _ (H.launches ▸ h)).2.2.2.1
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

include H

theorem param_space (κ : Fin S.launches.length) {p : Var}
    (hp : p ∈ S.launches[κ].d.params) (i : Nat) :
    H.X.space (some κ.val, .byte p.name none i) = .param := by
  have h := Launches.space_byte κ (.byte p.name none i)
  rw [Launches.byte_word κ (l := .byte _ none i) (by intro _ _; simp)] at h
  rw [H.graph.space]
  change S.prog.flat.space (some κ.val, .byte p.name none i) = .param
  rw [h]
  exact Warp.param_space hp i

theorem param_init (κ : Fin S.launches.length) {p : Var} {j : Nat}
    (hp : S.launches[κ].d.params[j]? = some p) (i : Nat) :
    S.prog.init (some κ.val, .byte p.name none i) =
      .num (S.launches[κ].ℓ.arg j / 256 ^ i % 256) := by
  have h := KLaunch.init_arg (H.admits κ) (H.param_names κ) hp i
  simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem κ.isLt, Option.elim_some]
  exact h

theorem param_load {e : H.E} {t : S.Thread} {q k o n v s} {j : Nat} {p : Var}
    (hp : S.launches[t.1].d.params[j]? = some p)
    (he : H.X.ev e = .own t q k (.acc ⟨paramBytes (S := S) t.1 p o n, .read s .ret v⟩)) :
    v = .num ((S.launches[t.1].ℓ.arg j).field o n) := by
  have hf : H.X.fp e = paramBytes (S := S) t.1 p o n := by
    rw [fp_own he]
    simp only [Ev.fp, paramBytes, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hr : H.X.Reads e := by simp [Reads, acc?, he, Op.reads]
  have param : ∀ l ∈ paramBytes (S := S) t.1 p o n, H.X.space l = .param := by
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact H.param_space _ (List.mem_of_getElem? hp) _
  have sp : ∀ l ∈ paramBytes (S := S) t.1 p o n, (H.X.space l).bits = 8 := by
    intro l hl
    rw [param l hl]
    rfl
  obtain ⟨x, hx, eq⟩ := rv_of_inits H.ok hr hf (S.launches[t.1].ℓ.arg j / 256^o)
    (fun w l hrf => by
      obtain ⟨hw, _, hin, hl⟩ := H.ok.wf.rf_wf _ _ _ hrf
      rw [In, hf] at hl
      exact H.param_only (param l hl) hw hin)
    (fun i l u w hi hw => by
      unfold paramBytes at hi
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      rw [H.graph.initial_value hw, List.getElem_map, List.getElem_range, H.param_init _ hp,
        pow_add, Nat.div_div_eq_div_mul]) sp
  have lt := H.ok.rv_num_lt hr hx
  rw [hf, width_sum sp, pow_mul, show (2:Nat)^8 = 256 by decide, paramBytes,
    List.length_map, List.length_range] at lt
  rw [paramBytes, List.length_map, List.length_range, Nat.mod_eq_of_lt lt] at eq
  rw [eq] at hx
  simpa [rv, acc?, he, Op.rv?, Nat.field] using hx

end History
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.param_load
