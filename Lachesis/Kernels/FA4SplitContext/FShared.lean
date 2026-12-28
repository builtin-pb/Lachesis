import Kernels.FA4SplitContext.FTraffic
import Kernels.FA4SplitContext.FAway

/-! # Shared loads and stores near the mailbox -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {k addr pc : Nat} {d : Src Reg}
  (H : History c S p f a) (ht : t.1.val = 1)

private theorem contained {fp : List Location} {x : Nat} {op : Op Empty .thread}
    (mem : fp ∈ [shared x 2384 4,shared x 2388 4,shared x 2392 4,shared x 2396 4])
    (eq : t.2.1.val = x) (ok : op.writes → t.2.2.val/32 = 15 ∧ ∃ n, op = .write .weak n)
    (site : op.reads → Opens pc ∧ ∃ v, op = .read .weak .ret v) :
    Traffic t pc 0 ⟨fp,op⟩ := by
  subst x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> exact .payload (by decide) (by decide) (by decide) ok site

theorem Verified.block {es} (good : ∀ a, Ev.acc a ∈ es → Traffic t pc 0 a) :
    Verified t pc ⟨[es],[]⟩ := by
  constructor
  · intro j st hs
    have lt : j < 1 := (List.getElem?_eq_some_iff.mp hs).1
    obtain rfl : j = 0 := by omega
    cases hs
    exact good
  simp

include H ht
theorem shared_load {ds : List Reg}
    (ha : s.val (S.prog.env t) d = some addr)
    (where_ : outside addr (k*ds.length) ∨
      Opens pc ∧ k = 4 ∧ (addr = 3408 ∧ ds.length = 4 ∨ addr = 3416 ∧ ds.length = 1 ∨ addr = 3416 ∧ ds.length = 2))
    (h : Instr.step (S.prog.env t) s u v (.ld .weak (.sp .shared) k ds d) = some (r,z)) :
    Verified t pc r := by
  simp only [Instr.step,loadStep,ha,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨fps,hf,rfl,_⟩ := h
  apply Verified.block
  intro b hb
  obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
  cases hb
  have mem : fp ∈ fps := List.fst_mem_of_mem_zipIdx hi
  rcases where_ with away|⟨site,rfl,⟨rfl,len⟩|⟨rfl,len⟩|⟨rfl,len⟩⟩
  · exact .safe (away_elems H ht hf away mem)
  · rw [len,(mail H ht).words] at hf
    cases hf
    exact contained mem rfl (by intro; contradiction) (fun _ => ⟨site,_,rfl⟩)
  · have word := elements H ht (off:=2392) (k:=4) (n:=1)
      (by decide) (by decide) (by decide) (by decide)
    rw [len] at hf
    cases word.symm.trans hf
    obtain rfl := List.mem_singleton.mp mem
    exact .payload (o:=2392) (by decide) (by decide) (by decide) (by intro; contradiction)
      (fun _ => ⟨site,_,rfl⟩)
  · have pair := elements H ht (off:=2392) (k:=4) (n:=2)
      (by decide) (by decide) (by decide) (by decide)
    rw [len] at hf
    cases pair.symm.trans hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have := List.mem_range.mp hj
    exact .payload (o:=2392+j*4) (by omega) (by omega) (by omega) (by intro; contradiction)
      (fun _ => ⟨site,_,rfl⟩)

theorem shared_store {xs : List (Src Reg)}
    (ha : s.val (S.prog.env t) d = some addr)
    (where_ : outside addr (k*xs.length) ∨
      k = 4 ∧ addr = 3408 ∧ xs.length = 4 ∧ t.2.2.val/32 = 15)
    (h : Instr.step (S.prog.env t) s u v (.st .weak (.sp .shared) k d xs) = some (r,z)) :
    Verified t pc r := by
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨fps,hf,_,_,rfl,_⟩ := h
  apply Verified.block
  intro b hb
  obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
  cases hb
  have mem : fp ∈ fps := List.of_mem_zip hi |>.1
  rcases where_ with away|⟨rfl,rfl,len,warp⟩
  · exact .safe (away_elems H ht hf away mem)
  rw [len,(mail H ht).words] at hf
  cases hf
  exact contained mem rfl (fun _ => ⟨warp,_,rfl⟩) (by intro; contradiction)

end Lachesis.FA4SplitContext.Tile
