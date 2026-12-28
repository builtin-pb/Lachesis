import Kernels.FA4SplitContext.StreamOrdinaryOp

/-! # Separating internal synchronization and memory from data accesses
In the restricted environment the only reachable bytes belong to the
shared array. The remaining locations belong to registers, barriers,
warp groups, or the allocator. A bulk copy reads data and writes locally. -/
namespace Lachesis.FA4SplitContext.Verification.Payload
open Front Flow Exec Warp Tile
open Tile.Input.Async (localOnly)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {i : Instr Reg} {u : Told} {v : Pick}
  {l : Location} {wr : Bool} {w : Win} {al n : Nat}

private theorem apart {b : Loc}
    (now : Watch S (some t.1.val,b)) :
    (Launches.own S.launches[t.1]).space b=.global ∨
    (Launches.own S.launches[t.1]).space b=.param :=
  now.imp ((Launches.space_byte t.1 b).symm.trans) ((Launches.space_byte t.1 b).symm.trans)

private theorem meeting {m k : Nat} : ¬Watch S ((S.prog.env t).meet m k) := by
  rw [History.meet]
  intro bad
  rcases apart (t:=t) bad with h|h <;> cases h

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

private theorem internal (hw : w=.sp .shared ∨ w=.cluster)
    (loc : (S.prog.env t).locate w al n=some l) : ¬Watch S l := by
  obtain ⟨_,_,rfl⟩ := window H ht hw loc
  rw [←ht]
  intro bad
  rcases apart (t:=t) bad with h|h <;> cases h

private theorem away (pl : Placed (localOnly (S.prog.env t)) i wr l) : ¬Watch S l := by
  rcases pl with ⟨w,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|alloc|wg
  · simp only [localOnly] at loc
    split at loc
    · rw [History.locate] at loc
      obtain ⟨_,hl,rfl⟩ := Option.map_eq_some_iff.mp loc
      simp only [KLaunch.locate,Vars.locateIn] at hl
      split at hl
      · cases hl
        intro bad
        rcases apart (t:=t) bad with h|h <;> cases h
      contradiction
    · exact internal H ht (.inl rfl) loc
    · exact internal H ht (.inr rfl) loc
    contradiction
  · simp only [localOnly,History.bar]
    intro bad
    rcases apart (t:=t) bad with h|h <;> cases h
  · change ¬Watch S ((S.prog.env t).round _)
    rw [Launches.env_own,Launches.late]
    split <;> intro bad <;> rcases apart (t:=t) bad with h|h <;> cases h
  · have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    simp only [localOnly,eq] at alloc
    obtain ⟨_,hl,rfl⟩ := Option.map_eq_some_iff.mp alloc
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hl
    intro bad
    rcases apart (t:=t) bad with h|h <;> cases h
  change (S.prog.env t).wg=some l at wg
  rw [Launches.env_own,Launches.late] at wg
  split at wg <;> cases wg <;> intro bad <;> rcases apart (t:=t) bad with h|h <;> cases h

set_option maxHeartbeats 900000 in
theorem restricted (step : Instr.step (S.prog.env t) s u v i = some (r,z))
    (same : Instr.step (localOnly (S.prog.env t)) s u v i =
        Instr.step (S.prog.env t) s u v i) : Good S r := by
  rw [←same] at step
  obtain ⟨hp,hm⟩ := plain H ht
  obtain ⟨units,pre,sync,post,own,mid,before,after⟩ := instr_fp
    (env:=localOnly (S.prog.env t)) hp step hm
  have beside {μ} {x : Access Location Empty .thread} {sy la}
      (b : Beside (Placed (localOnly (S.prog.env t)) i) (localOnly (S.prog.env t)) s μ sy la (.acc x)) :
      ∀ l ∈ x.fp, ¬Watch S l := by
    intro l hl
    rcases b with b|⟨_,_,eq,_⟩
    · exact away H ht (b l hl)
    rw [eq] at hl
    obtain rfl := List.mem_singleton.mp hl
    exact meeting (t:=t)
  refine ⟨?_,fun us hu b hb l hl seen => (away H ht (units us hu b hb l hl) seen).elim⟩
  intro st hst b hb l hl seen
  exfalso
  rw [own] at hst
  rcases List.mem_append.mp hst with first|last
  · rcases List.mem_append.mp first with first|middle
    · exact beside (before st first _ hb) l hl seen
    rcases mid with rfl|⟨_,_,_,rfl⟩
    · contradiction
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at middle
    rcases middle with rfl|rfl <;> simp [meetEv] at hb <;> subst b <;>
      simp [localOnly] at hl <;> subst l <;> exact meeting (t:=t) seen
  exact beside (after st last _ hb) l hl seen

theorem bulk {sw dst src sz mb cm g}
    (h : Instr.step (S.prog.env t) s u v (.cpBulk (.sp .shared) sw dst src sz mb cm g) =
      some (r,z)) : Good S r := by
  constructor
  · intro st hst b he
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hst
    rcases List.mem_cons.mp hst with rfl|hst
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases bad
    rw [hf st hst,List.mem_singleton] at he
    cases he
  intro us hu b hb l hl seen
  obtain ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,_,_,_,hw,ans⟩ := bulk_access h hu hb
  · exact feed
  · exact feed
  have dest := dests_win _ hw
  rcases ans with ⟨_,_,_,_,_,rfl,hm⟩|⟨hd,_⟩
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
    exact (internal H ht dest ((Env.bytes_get hm).2 j l hj) seen).elim
  obtain ⟨_,_,_,loc⟩ := hd l hl
  exact (internal H ht dest loc seen).elim

end Lachesis.FA4SplitContext.Verification.Payload
#print axioms Lachesis.FA4SplitContext.Verification.Payload.bulk
