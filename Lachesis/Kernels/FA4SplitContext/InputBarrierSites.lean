import Kernels.FA4SplitContext.FBarriers

/-! # Range and effects of the computed named barriers

At the barrier PCs, evaluate the ID operand under the register
invariant for each warp. The same check excludes reduction barriers.
The remaining instructions preserve the footprint with all CTA
barriers disabled. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Named
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {id : BarId}

private def valid (pc : Nat) (op : Instr Reg) : Bool :=
  other op || match op with
  | .bar b _ form =>
    (decide (form = .sync) || decide (form = .arrive)) &&
    (List.range 16).all (fun w => (opd 0 (Live.bank syncRegs pc w) b).any
      (fun x => Nat.blt x 11))
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem checked :
    (List.range 5309).all (fun pc => valid pc (lineAt pc).2) = true := by decide +kernel

def Effect : Ev Location → Prop
  | .acc ⟨_,.rmw _ (.bar ..) _ _⟩ | .acc ⟨_,.read ..⟩ => True
  | _ => False

def Shape (t : S.Thread) (id : BarId) (r : Record) :=
  (∀ st ∈ r.own, ∀ y ∈ st, ∀ x, (some 1,Loc.bar x id) ∈ y.fp →
    t.2.1.val=x ∧ id.val<11 ∧ Effect y) ∧
  ∀ st ∈ r.unit, ∀ b ∈ st, ∀ x, (some 1,Loc.bar x id) ∉ b.fp

theorem Shape.empty : Shape t id ⟨[],[]⟩ := by simp [Shape]

theorem Shape.failed (ok : Shape t id r) : Shape t id r.fail := by
  refine ⟨?_,ok.2⟩
  intro st hs y hy
  rcases List.mem_append.mp hs with yes|no
  · exact ok.1 _ yes _ hy
  obtain rfl := List.mem_singleton.mp no
  obtain rfl := List.mem_singleton.mp hy
  simp [Ev.fp]

private theorem Shape.free (h : FreeAt id r) : Shape t id r :=
  ⟨fun st hs y hy x hit => (h.1 st hs y hy _ x hit).elim,
    fun st hs b hb x => h.2 st hs b hb _ x⟩

set_option maxHeartbeats 1300000 in
private theorem action {b n : Src Reg} {form : BarForm Reg} {x : Nat}
    (lo : x<11) (addr : s.val (S.prog.env t) b = some x)
    (kind : form = .sync ∨ form = .arrive)
    (h : Instr.step (S.prog.env t) s u v (.bar b n form) = some (r,z)) :
    Shape t id r := by
  have index : s.barId (S.prog.env t) b = some ⟨x,by omega⟩ := by
    have md : x % 2^32 = x := Nat.mod_eq_of_lt (by omega)
    simp only [TState.barId,addr,Option.bind_eq_bind,Option.bind_some,md,
      show x < 16 by omega,↓reduceDIte]
  simp only [Instr.step,index,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,rfl,_,_,_,_,h⟩ := h
  rcases kind with rfl|rfl <;>
    simp only [Option.pure_def,Option.bind_some,meetStep,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at h
  all_goals
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    split at h <;> split at h <;> cases h <;>
      simp [Shape,StepOut.fail,syncEvs,meetEv,Ev.fp,History.meet,barEvs,History.bar,Effect] <;>
      grind

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 900000 in
private theorem effect (reg : body s.pc) (known : Live.Known syncRegs (t.2.2.val/32) s)
    (hv : Valid (S.prog.env t) s r z) : Shape t id r := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  have good := List.all_eq_true.mp checked s.pc (List.mem_range.mpr small)
  generalize lineAt s.pc = line at good code
  obtain ⟨g,op⟩ := line
  have h := hv
  unfold Valid at h
  rw [code] at h
  rcases post_of_step h with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
  · unfold valid at good
    rcases Bool.or_eq_true_iff.mp good with plain|bar
    · exact .free (freeStep id H ht hv plain h)
    split at bar
    · rename_i b n form heq
      change op = Instr.bar b n form at heq
      rw [heq] at h
      have lim := (limits H ht).2
      obtain ⟨kind,vec⟩ := Bool.and_eq_true_iff.mp bar
      have ok := List.all_eq_true.mp vec (t.2.2.val/32) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true,decide_eq_true_eq] at kind
      cases arg : opd 0 (Live.bank syncRegs s.pc (t.2.2.val/32)) b with
      | none => rw [arg] at ok; contradiction
      | some x =>
        rw [arg] at ok
        exact action (Nat.blt_eq.mp ok) (known.knows.opd (Tile.text H ht) arg) kind h
    contradiction
  exact .empty

theorem record (F : Frame H) {d : H.E} {i k : Nat} {y : Ev Location}
    (ev : H.X.ev d=.own t (t,i) k y) (hr : (H.runs t)[i]?=some r) : Shape t id r := by
  by_cases use : Seed.Quiet r
  · refine ⟨?_,by simp [use.1]⟩
    intro st hs x hx b mem
    rcases use.2 st hs x hx _ mem with ⟨_,_,he⟩|⟨_,_,_,_,he⟩ <;> cases he
  obtain ⟨_,s,_,pc,kn,run,next⟩ := inspect F ht ev hr use
  obtain ⟨known,reg⟩ := syncAlong ht (syncSeed pc kn) (by rw [pc]; rfl) run
  rcases next with hv|bad
  · exact effect H ht reg known hv
  cases bad with
  | error => exact Shape.empty.failed
  | @unset _ _ _ _ fill _ _ _ extend hv _ =>
    exact (effect H ht (s:={s with regs:=fill}) reg
      (fun d hd on_ => extend _ _ (known d hd on_)) hv).failed

end Lachesis.FA4SplitContext.Tile.Input.Named
#print axioms Lachesis.FA4SplitContext.Tile.Input.Named.record
