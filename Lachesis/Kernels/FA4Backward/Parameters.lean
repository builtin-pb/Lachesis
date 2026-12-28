import Kernels.FA4Backward.Writes
import Kernels.FA4Backward.Fit
import Proofs.Kit.FaultSharing

/-! # Parameter writes are impossible in the composed program

Lift the instruction result through the program's start dependency and
renaming. A write at an instruction with an unset operand still occurs
at a valid step with the missing registers supplied. -/

namespace Lachesis.Backward
open Front Exec Setup Warp Exist.PlacedMaps

variable {S : Launches} {t : S.Thread}

namespace ReadOnly

local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

def Keeps (S : Launches) (r : StepOut (Option Nat × Loc)) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access (Option Nat × Loc) Empty .thread,
    .acc b ∈ st → b.op.writes → ∀ l ∈ b.fp,
      S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte l) ≠ .param) ∧
  ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp,
    S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte l) ≠ .param

variable {s z : TState Reg} {r : StepOut (Option Nat × Loc)}

theorem Keeps.fail (h : Keeps S r) : Keeps S r.fail := by
  refine ⟨?_,h.2⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with hs | hs
  · exact h.1 st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  simp at hb

private theorem mapped (t : S.Thread) (l : Loc) (h : (job t).d.V.spaceOf l ≠ .param) :
    S.prog.space ((I).byte (some t.1.val,l)) ≠ .param := by
  by_cases hp : ∀ j b, l ≠ .heap j b
  · rw [Launches.byte_own hp]
    change ((some t.1.val).bind (S.launches[·]?)).elim Space.global (·.d.V.spaceOf l) ≠ .param
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]; exact h
  push Not at hp
  obtain ⟨j,b,rfl⟩ := hp
  rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)]
  change Space.global ≠ .param
  decide

private theorem lift {r : StepOut Loc} (t : S.Thread)
    (hr : Preserved (job t).d r) : Keeps S (r.map (fun l => (some t.1.val,l))) := by
  constructor
  · intro st hs b hb
    obtain ⟨es,hes,rfl⟩ := List.mem_map.mp hs
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hb
    cases x <;> cases eq
    case acc.refl c =>
      intro hw l hl
      obtain ⟨l,hl0,rfl⟩ := List.mem_map.mp hl
      exact mapped t l (hr.1 es hes c hx hw l hl0)
  · intro us hu b hb hw l hl
    obtain ⟨u,hu0,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨l,hl0,rfl⟩ := List.mem_map.mp hl
    exact mapped t l (hr.2 u hu0 a ha hw l hl0)

theorem step (D : Setup S) (hv : Valid (S.prog.env t) s r z) : Keeps S r := by
  let e := (Launches.own (job t)).env t.2
  have ren : Pair.Renames (fun l => (some t.1.val,l))
      (Launches.late (job t) e).pair (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [Launches.env_own t] at hv
  obtain ⟨q,hq,rfl⟩ := (Rename.valid ren).mp hv
  apply lift t
  have mem : (job t).d ∈ programs := (D.adm.2.1 _ (List.getElem_mem t.1.isLt)).1
  have chk := checked _ mem
  simp only [checks,Bool.and_eq_true] at chk
  have ne : (job t).d.body ≠ [] := by simpa using chk.1.1.2
  have ends : e.Ends := Env.ends (e := e) chk.1.1.1 (List.length_pos_iff.mpr ne)
  rcases Launches.late_step ends hq with ⟨z',hz⟩ | ⟨unit,none⟩
  · unfold e at hz
    rw [Launches.own_plain (D.common t).2.2.2.2.1] at hz
    exact valid (verified _ mem) hz
  exact ⟨fun st hs b hb => (none b (List.mem_flatten.mpr ⟨_,hs,hb⟩)).elim,
    by rw [unit]; simp⟩

theorem next (D : Setup S) (hn : Next (S.prog.env t) s r z) : Keeps S r := by
  rcases hn with h | h
  · exact step D h
  cases h with
  | error => exact Keeps.fail (by simp [Keeps])
  | unset _ _ _ yes => exact (step D yes).fail

end ReadOnly

namespace History

variable (H : History S)

theorem kept (D : Setup S) (u : S.Thread) :
    ∀ r ∈ H.runs u, ReadOnly.Keeps S r := by
  obtain ⟨_,run⟩ := H.issued.1 u
  exact Prog.all_records run (fun _ _ _ h => ReadOnly.next D h)

theorem parameter_writer (D : Setup S) {w : H.E} {l : Option Nat × Loc}
    (hp : H.X.space l = .param) (hW : H.X.Writes w) (hin : H.X.In w l) : H.X.IsInit w := by
  rw [H.graph.space] at hp
  obtain ⟨name, -, -, hev, -⟩ := H.graph
  cases he : H.X.ev w with
  | init l' v => exact ⟨l', v, he⟩
  | own t rr k x =>
    obtain ⟨n, j, rfl, -, hx'⟩ := Prog.own_name hev he
    obtain ⟨rec, hrec, hj⟩ := Option.bind_eq_some_iff.mp hx'
    cases x with
    | acc b =>
      obtain ⟨st, hst, hj'⟩ := Option.bind_eq_some_iff.mp hj
      simp only [Exec.Writes, Exec.acc?, he, Option.any_some, writes_mapR] at hW
      rw [Exec.In,fp_own he] at hin
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hin
      exact ((H.kept D t rec (List.mem_of_getElem? hrec)).1 st (List.mem_of_getElem? hst)
        b (List.mem_of_getElem? hj') hW a ha hp).elim
    | _ => simp [Exec.Writes, Exec.acc?, he] at hW
  | unit i b =>
    obtain ⟨t, n, u, j, rec, b0, -, hrec, hb0, -, hb⟩ := Prog.unit_name hev he
    simp only [Access.mk.injEq] at hb
    simp only [Option.bind_eq_some_iff] at hb0
    obtain ⟨us, hus, hj⟩ := hb0
    simp only [Exec.Writes, Exec.acc?, he, Option.any_some] at hW
    rw [← writes_mapR name, hb.2, writes_mapR] at hW
    rw [Exec.In,fp_unit he,hb.1] at hin
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hin
    exact ((H.kept D t rec (List.mem_of_getElem? hrec)).2 us (List.mem_of_getElem? hus)
      b0 (List.mem_of_getElem? hj) hW a ha hp).elim


/-- No origin outside the initialization of the same argument byte.
This includes the restricted execution of the completed part of a stall. -/
theorem parameter (D : Setup S) {e w : H.E} {l : Option Nat × Loc}
    (hp : H.X.space l = .param) (hw : H.X.rf w l e) : H.X.IsInit w := by
  obtain ⟨hW, -, hin, -⟩ := H.ok.wf.rf_wf w l e hw
  exact H.parameter_writer D hp hW hin

/-- The raw footprint of one argument read in a vector load. -/
def paramBytes (κ : Nat) (v : Var) (o n : Nat) :=
  (List.range n).map fun j => (some κ, Loc.byte v.name none (o+j))

theorem arg (D : Setup S) {v : Var} {j o n : Nat}
    (h : (job t).d.params[j]? = some v) {r : H.E} {i k val}
    (read : H.X.ev r = .own t (t,i) k (.acc ⟨paramBytes t.1.val v o n, .read .weak .ret val⟩))
    (fallback : Nat) : val.loaded n fallback = ((job t).ℓ.arg j).field o n := by
  have space (q : Nat) : H.X.space (some t.1.val, .byte v.name none q) = .param := by
    rw [H.graph.space]
    change ((some t.1.val).bind (S.launches[·]?)).elim Space.global
      (·.d.V.spaceOf (.byte v.name none q)) = .param
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    exact param_space (d := (job t).d) (List.mem_of_getElem? h) q
  have nd : ((job t).d.params.map (·.name)).Nodup := by
    have hcheck := ReadOnly.verified _ (D.adm.2.1 _ (List.getElem_mem t.1.isLt)).1
    have hn := of_decide_eq_true (Bool.and_eq_true_iff.mp hcheck).1
    exact hn.sublist (List.filter_sublist.map _)
  have source (q : Nat) : S.prog.init (some t.1.val, .byte v.name none q) =
      .num ((job t).ℓ.arg j / 256^q % 256) := by
    change ((some t.1.val).bind (S.launches[·]?)).elim Val.leftover
      (fun g => g.ℓ.init g.d (.byte v.name none q)) = _
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    exact KLaunch.init_arg (D.admitted t) nd h q
  have hf : H.X.fp r = paramBytes t.1.val v o n := by
    rw [fp_own read]
    simp only [Ev.fp,paramBytes,List.map_map]; rfl
  have sp l (hl : l ∈ H.X.fp r) : H.X.space l = .param := by
    rw [hf] at hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact space _
  obtain ⟨x,hx,eq⟩ := rv_of_inits H.ok (r := r)
    (by simp [Exec.Reads,acc?,read,Op.reads]) hf ((job t).ℓ.arg j / 256^o)
    (fun w l rf => H.parameter D (sp l (H.ok.wf.rf_wf _ _ _ rf).2.2.2) rf)
    (fun a l v' w ha hw => by
      rw [H.graph.initial_value hw]
      simp only [paramBytes,List.getElem?_map,Option.map_eq_some_iff] at ha
      obtain ⟨b,hb,rfl⟩ := ha
      obtain ⟨_,h'⟩ := List.getElem?_eq_some_iff.mp hb
      simp only [List.getElem_range] at h'; subst b
      rw [source,Nat.div_div_eq_div_mul,pow_add])
    (fun l hl => by rw [sp l (hf.symm ▸ hl)]; rfl)
  have valx : val = .num x := by rw [← hx,rv,acc?,read]; rfl
  rw [valx,Val.loaded,Nat.field,pow_mul,show (2:Nat)^8 = 256 from rfl]
  simpa only [paramBytes,List.length_map,List.length_range] using eq

end History
end Lachesis.Backward

#print axioms Lachesis.Backward.History.parameter
#print axioms Lachesis.Backward.History.arg
