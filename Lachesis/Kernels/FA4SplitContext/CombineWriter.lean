import Kernels.FA4SplitContext.CombineCold
import Kernels.FA4SplitContext.PrepareLocal
import Kernels.FA4SplitContext.Units

/-! # The record responsible for a write to a combine shared byte -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {r : Record} {x j i k : Nat} {w : H.E}

inductive Writer (H : History c S p f a) (w : H.E) (x j : Nat) (t : S.Thread) (i : Nat)
    (r : Record) : Prop where
  | own {k b} (ev : H.X.ev w = .own t (t,i) k (.acc b)) (mem : Ev.acc b ∈ r.own.flatten)
      (wr : b.op.writes) (at_ : addr x j ∈ b.fp)
  | unit {b a e y} (ev : H.X.ev w = .unit e a) (issue : H.X.ev e = .own t (t,i) 0 y)
      (mem : b ∈ r.unit.flatten) (wr : b.op.writes) (at_ : addr x j ∈ b.fp)

theorem writer (H : History c S p f a) {w : H.E} (writes : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (at_ : H.X.In w (addr x j)) :
    ∃ t : S.Thread, t.1.val = 2 ∧ ∃ i r, (H.runs t)[i]? = some r ∧ Writer H w x j t i r := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      (addr x j) := by unfold addr; infer_instance
  cases ev : H.X.ev w with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t q k y =>
    have ht : t.1.val = 2 := (Option.some.inj (H.owner ev at_)).symm
    obtain ⟨i,d,rfl,hx⟩ := H.own ev
    obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
    cases y with
    | acc b =>
      simp only [Exec.Writes,acc?,ev,Option.any_some,Warp.writes_mapR] at writes
      rw [In,fp_own ev] at at_
      exact ⟨t,ht,i,r,hr,.own ev
        (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
        writes (lone.mem.mp at_)⟩
    | _ => simp [Exec.Writes,acc?,ev] at writes
  | unit e a =>
    obtain ⟨name,_,_,hn,_⟩ := H.graph
    obtain ⟨u,i,d,h,r,b,_,hr,hb0,hi,hb⟩ := Prog.unit_name hn ev
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hb0
    obtain ⟨v,n,q,y,hq,_,issue⟩ := H.issuer ev
    obtain ⟨n',_,eq,hi',_⟩ := Prog.own_name hn issue
    cases eq
    cases hi.symm.trans hi'
    simp only [Access.mk.injEq] at hb
    simp only [Exec.Writes,acc?,ev,Option.any_some] at writes
    rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at writes
    rw [In,fp_unit ev,hb.1] at at_
    have raw := lone.mem.mp at_
    have mem : b ∈ r.unit.flatten :=
      List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    have ht : u.1.val = 2 := by
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨v,_,rfl⟩ := Launches.mem_unit
        (mem : b ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      exact Option.some.inj (Prod.mk.inj eq).1
    exact ⟨u,ht,i,r,hr,.unit ev issue mem writes raw⟩

theorem Writer.seen (W : Writer H w x j t i r) :
    ∃ e : H.E, ∃ k y, H.X.ev e = .own t (t,i) k y := by
  cases W with
  | own ev => exact ⟨_,_,_,ev⟩
  | unit _ issue => exact ⟨_,_,_,issue⟩

theorem Writer.event (W : Writer H w x j t i r) : r ≠ ⟨[],[]⟩ := by
  rintro rfl
  cases W with
  | own _ mem => simp at mem
  | unit _ _ mem => simp at mem

theorem Writer.cold (W : Writer H w x j t i r) (cold : Cold t r) :
    ∃ n, addr x j ∈ stage t n := by
  cases W with
  | own _ mem wr at_ => exact (cold.own _ mem wr _ _ at_).elim
  | unit _ _ mem wr at_ =>
    obtain ⟨n,h⟩ := cold.unit _ mem wr
    exact ⟨n,h ▸ at_⟩

theorem Writer.single (W : Writer H w x j t i r) {b}
    (shape : r = ⟨[[.acc b]],[]⟩) : addr x j ∈ b.fp ∧ ∃ k, H.X.ev w = .own t (t,i) k (.acc b) := by
  subst r
  cases W with
  | own ev mem _ at_ =>
    simp at mem
    subst_vars
    exact ⟨at_,_,ev⟩
  | unit _ _ mem => simp at mem

theorem Writer.copy (W : Writer H w x j t i r) {src dst v}
    (shape : r = copiedBytes src dst v) :
    addr x j ∈ dst ∧ ∃ e y a, H.X.ev w = .unit e a ∧ H.X.ev e = .own t (t,i) 0 y := by
  subst r
  cases W with
  | own _ mem => simp [copiedBytes] at mem
  | unit ev issue mem wr at_ =>
    simp [copiedBytes] at mem
    rcases mem with rfl|rfl
    · cases wr
    exact ⟨at_,_,_,_,ev,issue⟩

end Lachesis.FA4SplitContext.Combine.Shared
