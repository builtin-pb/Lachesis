import Kernels.FA4SplitContext.CorrWriterGraph
import Kernels.FA4SplitContext.FProtectedRun

/-! # The correction warps perform all ordinary reads of the data arrays

Outside correction, shared loads address either the grant or the mailbox.
A polling loop reads only a barrier. All three kinds miss both the scalar
array and the staging area for output. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Exec
open Corr.Fix.Output (atByte used)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record}
  {op : Instr Front.Reg} {u : Told} {v : Pick} {x j k pc addr n m : Nat}
  {y : Ev Location} {q : S.Thread × Nat}

private def clear (n a : Nat) :=
  Nat.ble (a+n) 1340 || (Nat.ble 3392 a && Nat.ble (a+n) 3456)

private noncomputable def check (pc : Nat) : Instr Front.Reg → Bool
  | .waitLoop _ .cta _ d .parity .. => controlAt pc 8 d
  | .ld .weak (.sp .shared) k ds d =>
    (Nat.ble 3321 pc && Nat.blt pc 5307) || (fixedAt pc d).any (clear (k*ds.length))
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7500000 in
private theorem checked : (List.range 5309).all (fun i => check i (lineAt i).2) :=
  by decide +kernel

private def Reads (H : History c S p f a) (pc : Nat) (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → (b.op.mapR (Empty.elim : Empty → H.E)).reads →
    ∀ ⦃x j⦄, used j → atByte x j ∈ b.fp → 3321≤pc ∧ pc<5307 ∧ ∃ v, b.op = .read .weak .ret v

private theorem no_control (yes : used j) : ¬Outside ctrls (atByte x j) := by
  intro h
  refine h x j ?_ rfl
  apply Bool.eq_false_iff.mpr
  intro hb
  simp only [ctrls,control,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at hb
  unfold used at yes
  omega

private theorem skip {H : History c S p f a} (out : Only ctrls r) : Reads H pc r :=
  fun st hs b hb _ _ _ yes raw => (no_control yes (out.own st hs b hb _ raw)).elim

section
variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

private theorem away {fps : List (List Location)} {fp : List Location}
    (loc : (S.prog.env t).elems (.sp .shared) n m addr = some fps)
    (test : clear (n*m) addr) (hf : fp ∈ fps)
    (yes : used j) (raw : atByte x j ∈ fp) : False := by
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨i,hi,h⟩ := mapM_mem mem _ hf
  obtain ⟨d,hd,here⟩ := mapM_mem h _ raw
  have lt := List.mem_range.mp hd
  have le := Nat.mul_le_mul_right n (show i+1 ≤ m from List.mem_range.mp hi)
  rw [Nat.succ_mul,Nat.mul_comm m] at le
  obtain ⟨_,eq,b⟩ := window H ht (.inl rfl) here
  simp [atByte] at b
  simp only [clear,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at test
  unfold used at yes
  omega

set_option maxHeartbeats 2100000 in
private theorem step (regs : Addresses s) (good : dataSite s.pc op) (test : check s.pc op)
    (h : Instr.step (S.prog.env t) s u v op = some (r,z)) : Reads H s.pc r := by
  unfold dataSite at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact skip (independent_step ctrls H ht plain h)
  split at good
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := h
    intro st hs b hb rd
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    cases rd
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := h
    intro st hs b hb _ x j yes raw
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact (no_control yes (ctrl_bytes H ht (.inl rfl) hf out _ raw)).elim
  · obtain ⟨_,val,_⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,us,hu,rfl,_⟩ := h
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  · unfold check at test
    obtain ⟨_,val,out⟩ := control_at H ht regs test
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := h
    intro st hs b hb _ x j yes raw
    rcases List.mem_cons.mp hs with rfl|hs
    · cases List.mem_singleton.mp hb
      exact (no_control yes (ctrl_bytes H ht (.inl rfl) hf out _ raw)).elim
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact (no_control yes (ctrl_bytes H ht (.inl rfl) hf out _ raw)).elim
  · rename_i k ds d _
    unfold check at test
    rcases Bool.or_eq_true_iff.mp test with loc|base
    · simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at loc
      simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,fps,hf,rfl,_⟩ := h
      intro st hs b hb _ x j yes raw
      obtain rfl := List.mem_singleton.mp hs
      obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
      cases hb
      exact ⟨loc.1,loc.2,_,rfl⟩
    cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some a =>
      rw [eq] at base
      have val := fixed_at H ht regs eq
      simp only [Instr.step,loadStep,val,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨fps,hf,rfl,_⟩ := h
      intro st hs b hb _ x j yes raw
      obtain rfl := List.mem_singleton.mp hs
      obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
      cases hb
      exact (away H ht hf base (List.fst_mem_of_mem_zipIdx hi) yes raw).elim
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,fps,hf,_,_,rfl,_⟩ := h
    intro st hs b hb rd
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    cases rd
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    exact skip (restrict_alloc H ht val (control_bytes out) h)
  · have sides : (S.prog.env t).sides = some [.own] := by
      unfold Env.sides
      rw [(plain H ht).1]
    simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := h
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  · intro st hs b hb
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp hb
      cases bad
    rw [hf st hs,List.mem_singleton] at hb
    cases hb
  contradiction

private theorem criterion : Criterion H t (Reads H) := by
  refine ⟨by simp [Reads],?_,?_⟩
  · intro pc r ok st hs b hb
    rcases List.mem_append.mp hs with good|bad
    · exact ok st good b hb
    obtain rfl := List.mem_singleton.mp bad
    simp at hb
  intro s z r u v op small regs _ line h
  have good := List.all_eq_true.mp all_data _ (List.mem_range.mpr small)
  have test := List.all_eq_true.mp checked _ (List.mem_range.mpr small)
  rw [←line] at good test
  exact step H ht regs good test h
end

theorem read_info {H : History c S p f a} {e : H.E} (F : Frame H) (yes : used j)
    (ev : H.X.ev e=.own t q k y) (rd : H.X.Reads e) (hit : H.X.In e (atByte x j)) :
    t.1.val=1 ∧ t.2.2.val/128=2 ∧ ∃ fp v, y=.acc ⟨fp,.read .weak .ret v⟩ := by
  have ht := (Option.some.inj (H.owner ev hit)).symm
  obtain ⟨i,h,rfl,own⟩ := H.own ev
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.Reads,acc?,ev] at rd ⊢
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (atByte x j) := by unfold atByte; infer_instance
  rw [In,fp_own ev] at hit
  have mem := List.mem_of_getElem? hj
  have raw := lone.mem.mp hit
  have non : ¬Seed.Quiet r := by
    intro quiet
    rcases quiet.2 st (List.mem_of_getElem? hs) _ mem _ raw with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [atByte] at eq
  obtain ⟨a,s,z,pc,kn,path,next⟩ := inspect F ht ev hr non
  have loc := (criterion H ht).route ht pc kn path next
  simp only [Exec.Reads,acc?,ev,Option.any_some] at rd
  obtain ⟨lo,hi,v,op⟩ := loc st (List.mem_of_getElem? hs) b mem rd yes raw
  obtain ⟨fp,o⟩ := b
  cases op
  exact ⟨ht,atCorrection ht path pc kn lo hi,_,_,rfl⟩

theorem reader {H : History c S p f a} {e : H.E} (F : Frame H) (yes : used j)
    (ev : H.X.ev e=.own t q k y) (rd : H.X.Reads e) (hit : H.X.In e (atByte x j)) :
    t.1.val=1 ∧ t.2.2.val/128=2 := by
  obtain ⟨ht,hw,_⟩ := read_info F yes ev rd hit
  exact ⟨ht,hw⟩

end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.reader
