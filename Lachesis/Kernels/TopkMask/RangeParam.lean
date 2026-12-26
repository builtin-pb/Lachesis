import Kernels.TopkMask.Exist
import Kernels.TopkMask.LaneBarRun
import Proofs.Kit.Warp.Sites

/-! # Parameters throughout the stream

Nothing writes a parameter, including on the speculative path of a
failed instruction. Strip the launch's renaming and its entry wait to
apply the per-kernel footprint theorem, before using any load's value. -/

namespace Lachesis.TopkMask
open Front Exec

private theorem unpaired : text.program.paired = false := by decide +kernel
private theorem names : (text.program.V.vars.map (·.name)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
private theorem noParam : text.program.body.all (fun p => !Warp.writesParam p.2) := by
  decide +kernel

namespace History
variable {S : Launches} (H : History S)

private def KeepsParams (S : Launches) (r : StepOut (Option Nat × Loc)) : Prop :=
  let I := ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host
  ∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ l ∈ a.fp, S.prog.space (I.byte l) ≠ .param

include H in
private theorem ends (t : S.Thread) :
    ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2).Ends := by
  have check : Front.checks S.launches[t.1].d := by rw [H.program]; exact text.checks
  simp only [Front.checks, Bool.and_eq_true] at check
  have ne : S.launches[t.1].d.body ≠ [] := by simpa using check.1.1.2
  exact Env.ends (e := (S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)
    check.1.1.1 (List.length_pos_iff.mpr ne)

include H in
private theorem valid_keeps (t : S.Thread) {s r z} (h : Valid (S.prog.env t) s r z) :
    KeepsParams S r := by
  let : Launches.Plain S := ⟨fun κ => by obtain ⟨_, c⟩ := H.call κ; exact c.ordinary.1⟩
  have ren : Pair.Renames (fun l => (some t.1.val, l))
      (Launches.late S.launches[t.1] ((S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2)).pair
      (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [Launches.env_own t] at h
  obtain ⟨q, hq, rfl⟩ := (Rename.valid ren).mp h
  have rename {l : Loc} (h : S.launches[t.1].d.V.spaceOf l ≠ .param) :
      S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte
        (some t.1.val, l)) ≠ .param :=
    fun hp => h ((Launches.space_byte t.1 l).symm.trans hp)
  rcases Launches.late_step (H.ends t) hq with ⟨z', hv⟩ | ⟨_, ha⟩
  · have step := Warp.step_writes (by rw [H.program]; exact unpaired)
      (by rw [H.program]; exact names) (by rw [H.program]; exact noParam) hv
    intro a hm
    obtain ⟨b, hb, rfl⟩ := Launches.mem_acc hm
    obtain ⟨st, hs, hb⟩ := List.mem_flatten.mp hb
    intro hw l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact rename (step.1 st hs b hb hw l0 hl0)
  · intro a hm
    obtain ⟨b, hb, _⟩ := Launches.mem_acc hm
    exact (ha b hb).elim

private theorem issued_keeps {t : S.Thread} {i : Nat} {r} (hr : (H.runs t)[i]? = some r) :
    KeepsParams S r := by
  obtain ⟨_, hz⟩ := H.issued.1 t
  obtain ⟨_, _, h⟩ := issued_at hz hr
  rcases h with h | h
  · exact H.valid_keeps t h
  cases h with
  | error => simp [KeepsParams, StepOut.fail]
  | unset _ _ _ hv _ =>
    simpa [KeepsParams, StepOut.fail] using H.valid_keeps t hv

theorem param_only {e : H.E} {l} (hp : H.X.space l = .param)
    (hw : H.X.Writes e) (hin : H.X.In e l) : H.X.IsInit e := by
  rw [H.graph.space] at hp
  obtain ⟨_, _, _, hn, _⟩ := H.graph
  rcases Prog.name_cases hn H.noUnits e with ⟨l,_,he⟩ | ⟨t,i,k,j,x,_,hr,he⟩
  · exact ⟨l,_,he⟩
  simp only [ownAt, Option.bind_eq_some_iff] at hr
  obtain ⟨r,hr,st,hs,hj⟩ := hr
  cases x with
  | acc b =>
    simp only [Writes, acc?, he, Option.any_some, Warp.writes_mapR] at hw
    rw [In, fp_own he] at hin
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hin
    exact (H.issued_keeps hr b
      (List.mem_flatten.mpr ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩) hw y hy hp).elim
  | _ => simp [Writes, acc?, he] at hw

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.param_only
