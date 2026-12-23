import Proofs.Snapshot.Fp4Gemm.LedgerLabel
import Proofs.Snapshot.Fp4Gemm.ValidCalls
import Proofs.Snapshot.Shared.Project.UnitWriter

/-! # What records do at the mbarriers' bytes

`Index.access` finds an event that writes, or steps an object, in its record. `Clear` says that no such access of a record is at a
byte; a call that pays nothing leaves a clear record, initializes a word or waits. `Host.lands`: what a load of a box does. -/
namespace Lachesis.Project.Index
variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {e : E} {r : StepOut L} {fp : List L} {u : Upd} {v : Val}

theorem access (m : Index P rs G name) (act : G.Writes e ∨ G.obj e) (real : ¬G.IsInit e) :
    ∃ t i r, (name e).record = some (t,i) ∧ (rs t)[i]? = some r ∧
      ((∃ k j a, name e = .own t i k j ∧ (r.own[k]?).bind (·[j]?) = some (.acc a) ∧ G.ev e = .own t (t,i) k (.acc a)) ∨
        ∃ u j b, name e = .unit t i u j ∧ (r.unit[u]?).bind (·[j]?) = some b ∧ G.fp e = b.fp ∧ b.op.writes = true) := by
  cases ev : G.ev e with
  | init l v => exact (real ⟨l,v,ev⟩).elim
  | own t r' k x =>
    obtain ⟨i,j,rfl,na,here⟩ := Prog.own_name m.atName ev
    obtain ⟨r,row,here⟩ := Option.bind_eq_some_iff.mp here
    cases x with
    | acc a => exact ⟨t,i,r,by rw [na]; rfl,row,.inl ⟨k,j,a,na,here,rfl⟩⟩
    | _ => simp [Exec.Writes,Exec.obj,Exec.acc?,ev] at act
  | unit f a =>
    obtain ⟨t,i,u,j,r,b,na,row,here,_⟩ := Prog.unit_name m.atName ev
    obtain ⟨_,b',hu,hb,fp,wr,_⟩ := m.unitAt na row
    refine ⟨t,i,r,by rw [na]; rfl,row,.inr ⟨u,j,b',na,by rw [hu]; exact hb,fp,wr.mp (act.elim id fun ob => ?_)⟩⟩
    obtain ⟨_,o⟩ := a
    cases o <;> simp [Exec.obj,Exec.acc?,ev,Op.obj,Exec.Writes,Op.writes] at ob ⊢

/-- A unit's update of an object. -/
theorem signal (m : Index P rs G name) (pos : name e = .unit t i k j) (row : (rs t)[i]? = some r)
    (here : (r.unit[k]?).bind (·[j]?) = some (.signal fp u v)) : G.upd? e = some u ∧ G.fp e = fp := by
  obtain ⟨_,w,ev,_,eq⟩ := Prog.unit_ev m.atName pos row here
  obtain ⟨ls,o⟩ := w
  obtain ⟨rfl,eq⟩ := Access.mk.inj eq
  cases o <;> simp [Access.signal,Op.mapR] at eq
  obtain ⟨_,rfl,_,_⟩ := eq
  exact ⟨by simp [Exec.upd?,Exec.acc?,ev],by simp [Exec.fp,ev]⟩

end Lachesis.Project.Index

namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Spot} {s z : State} {r : StepOut Loc} {i : Instr Nat} {u o : Nat} {l : Loc}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- No access of a record at `l` writes or steps an object. -/
structure Clear (r : StepOut Loc) (l : Loc) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → l ∈ a.fp → a.op.writes = false ∧ a.op.obj = false
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, l ∈ b.fp → b.op.writes = false

theorem Clear.of (no : ∀ w, ¬Touch r l w) : Clear r l :=
  ⟨fun _ hs _ ha hl => (no _ (.own hs ha hl rfl)).elim,fun _ hu _ hb hl => (no _ (.unit hu hb hl rfl)).elim⟩

/-- Where a thread only issues, or reads for its registers, no write is enough. -/
theorem Clear.dull (no : ¬Touch r l true) (dull : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.obj = false) : Clear r l := by
  refine ⟨fun st hs a ha hl => ⟨?_,dull st hs a ha⟩,fun us hu b hb hl => ?_⟩
  · cases h : a.op.writes with
    | false => rfl
    | true => exact (no (.own hs ha hl h)).elim
  · cases h : b.op.writes with
    | false => rfl
    | true => exact (no (.unit hu hb hl h)).elim

theorem Host.idles (h : Host ℓ) (quiet : idle i) (run : Took Eₜ s i r z) : Clear r (octet u o) := by
  obtain ⟨quiet,no⟩ := Bool.and_eq_true_iff.mp quiet
  unfold Fp4.mute at quiet
  split at quiet
  · refine .dull (Touch.load_only run) ?_
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    intro st hs a ha
    cases List.mem_singleton.mp hs
    obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
    cases eq; rfl
  · cases no
  · refine .dull (Touch.multiply run) ?_
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    intro st hs a ha
    cases List.mem_singleton.mp hs
    simp at ha
  · refine .dull (h.scaled run) ?_
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    intro st hs a ha
    cases List.mem_singleton.mp hs
    simp at ha
  · obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    exact ⟨fun _ hs => (List.not_mem_nil hs).elim,fun _ hu => (List.not_mem_nil hu).elim⟩
  · refine .dull (Touch.outbound run) ?_
    obtain ⟨_,step⟩ := run
    obtain ⟨own,_⟩ := Flow.Barriers.Marked.store_global step
    exact fun st hs a ha => (own _ hs _ ha).elim
  · exact .of fun w hit => by rw [hit.shared run] at quiet; cases quiet

theorem Host.keeps_clear (h : Host ℓ) {i' j : Nat} {xs : List Nat} {x : Nat → Nat} (hi : i' < 4) (hj : j < 4) (four : xs.length = 4) (ho : o < 1024)
    (run : Took Eₜ s (keep (rank t) t.2.val i' j xs x) r z) : Clear r (octet u o) := by
  refine .of fun w hit => ?_
  obtain ⟨a,ha,b,hb,at_⟩ := hit.store run rfl
  have tid := t.2.isLt; have := h.threads
  have small : j ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hj (Nat.mod_lt _ (by decide))
  rw [List.length_map,four] at ha
  rw [place_add,place_add,h.located .own (by unfold stagedAt; omega) (Nat.mod_one _) (Nat.mod_one _)] at at_
  have := (octet_inj.mp (Option.some.inj at_)).2
  unfold stagedAt at this; omega

theorem Host.alloc_clear (h : Host ℓ) (ho : o < 104 ∨ 108 ≤ o) (run : Took Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z) :
    Clear r (octet u o) := by
  refine .of fun w hit => ?_
  have e : hand = 104 := rfl
  rcases hit.alloc run rfl with at_ | ⟨j,hj,at_⟩
  · have := (h.located (t := t) (o := hand) (k := 4) .own (by decide) (by decide) (by decide)).symm.trans at_
    have := (octet_inj.mp (Option.some.inj this)).2
    omega
  · rw [place_add] at at_
    have := (h.located (t := t) (o := hand + j) (k := 1) .own (by omega) (Nat.mod_one _) (Nat.mod_one _)).symm.trans at_
    have := (octet_inj.mp (Option.some.inj this)).2
    omega

/-- **What a load does**: it reads its tensor, its bytes land in the other CTA's buffers, and it tells the first CTA's `FULL` of them all. -/
theorem Host.lands (h : Host ℓ) {i dst a total : Nat} {tile : List Nat} {m : Tmap} (hi : i < 5) (into : 1024 ≤ dst ∧ dst + total ≤ 228352)
    {g : Nat → Option Nat} (placed : (Eₜ).tmap a = some m) (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total g)
    (run : Took Eₜ s (load (rank t) i dst a tile) r z) : ∃ ls ld lf v w, r = tileRec ls ld (bytes (2 * pair t) (full' i) 8) lf total v w ∧
      ∀ l ∈ ls ++ ld ++ lf, Valid.Soft l := by
  obtain ⟨ls,ld,lf,v,w,rfl,⟨_,read⟩,laid⟩ := h.laid hi into placed box run
  refine ⟨ls,ld,lf,v,w,rfl,fun l m => ?_⟩
  rw [List.append_assoc,List.mem_append] at m
  rcases m with m | m
  · obtain ⟨_,_,e⟩ := mapM_mem read _ m; exact Valid.global_soft e
  · obtain ⟨k,_,rfl⟩ := laid l m; exact fun g : _ < 104 => by omega

end Lachesis.Fp4
