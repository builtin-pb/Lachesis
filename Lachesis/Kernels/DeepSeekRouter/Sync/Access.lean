import Kernels.DeepSeekRouter.Sync.PrivateStep
import Kernels.DeepSeekRouter.Sync.RoundEvents
import Kernels.DeepSeekRouter.Readback

/-! # A partition for all memory operations

Before the inputs to an address computation are known, a lookup still
identifies a byte, and strong data operations can only be shared atomics.
Every other access is on a synchronization word. -/

namespace Lachesis.Router.History
open Front Exec Realizable

variable {gate : Gate} {S : Launches} {A B : Launched} (H : History gate S A B)
    {t : S.Thread} {e : H.E} {i k : Nat} {a : Access Location Empty .thread}

inductive AccessCase (H : History gate S A B) (e : H.E) : Prop where
  | data {t : S.Thread} {i k a} (ev : H.X.ev e = .own t (t,i) k (.acc a))
      (op : PrivatePlace.DataOp a.op)
      (place : ∀ {l}, H.X.In e l → Byte l.2 ∧ H.X.space l ≠ .tmem ∧
        (l.1 = none ∨ l.1 = some t.1.val) ∧ (H.X.strong e → H.X.space l = .shared)) : AccessCase H e
  | bar (t : S.Thread) (hit : H.X.In e ((S.prog.env t).bar 0)) : AccessCase H e
  | warp (κ : Fin S.launches.length) (c w μ m : Nat)
      (hit : H.X.In e (some κ.val,.meet c w μ m)) : AccessCase H e
  | round (κ : Fin S.launches.length) (c d : Nat)
      (hit : H.X.In e (some κ.val,.cround c d)) : AccessCase H e

private theorem classify_data (ev : H.X.ev e = .own t (t,i) k (.acc a))
    (plain : PrivatePlace.DataOp a.op) (fp : PrivatePlace.Placed (S:=S) t a.fp)
    (strong : a.op.scope?.isSome → ∀ l ∈ a.fp, ∃ al n, (S.prog.env t).locate (.sp .shared) al n = some l) :
    H.AccessCase e := by
  refine .data ev plain ?_
  intro l hit
  rw [In,fp_own ev,Ev.fp] at hit
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
  refine and_assoc.mp (and_assoc.mp ⟨?_,?_⟩)
  · obtain ⟨w,hw,where_⟩ := fp
    have ne : w ≠ .sp .tmem := by intro eq; subst w; cases hw
    obtain ⟨al,n,hl⟩ := where_ u hu
    rw [History.locate] at hl
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hl
    have h := Layout.locate (ℓ:=S.launches[t.1].ℓ) (d:=S.launches[t.1].d)
      (c:=t.2.1) (t:=t.2.2) (w:=w) (al:=al) (n:=n) hv
    rw [Layout.Data,ite_eq_right ne] at h
    obtain ⟨p,tag⟩ := h
    cases v <;> simp only [Loc.ByteAt] at tag
    case byte name pos b =>
      rw [Launches.byte_own (by intros; simp),H.own_space t.1 (by intros; simp)]
      refine ⟨⟨⟨p,tag⟩,?_⟩,.inr rfl⟩
      cases pos with
      | none => simp only [Vars.spaceOf]; split <;> simp
      | some pos => rcases pos with ⟨_,_|_⟩ <;> intro h <;> cases h
    case heap =>
      rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt),H.graph.space]
      exact ⟨⟨⟨none,rfl⟩,by intro h; cases h⟩,.inl rfl⟩
  · intro hs
    have sc : a.op.scope?.isSome := by simpa [Exec.strong,scope?,acc?,ev] using hs
    obtain ⟨al,n,hl⟩ := strong sc u hu
    rw [History.locate] at hl
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hl
    simp only [KLaunch.locate,Vars.locateIn] at hv
    split at hv
    case isFalse => contradiction
    obtain ⟨x,_,eq,_,_,_,_,rfl⟩ := Layout.varInfo hv
    rw [eq,Launches.byte_own (by intros; simp),H.own_space t.1 (by intros; simp)]
    rfl

theorem access_case (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) : H.AccessCase e := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | unit f a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,q,r,x,_,hr,hx,-⟩ := Prog.unit_name hn he
    rw [H.noUnits u n r hr] at hx
    simp at hx
  | own t q k x =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    cases x <;> try (simp [IsMemOp,Reads,Writes,acc?,he] at mem; done)
    rename_i a
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
    rcases PrivatePlace.record H hr st (List.mem_of_getElem? hs) a (List.mem_of_getElem? hj)
      with ⟨pl,op,_,_,strong⟩|⟨_,sync|⟨μ,m,meet⟩|⟨d,round⟩⟩
    · exact H.classify_data he op pl strong
    · exact .bar t (by simp [In,fp_own he,Ev.fp,sync,History.bar,Launches.byte_own])
    · exact .warp t.1 t.2.1.val (t.2.2.val / 32) μ m
        (by simp [In,fp_own he,Ev.fp,meet,History.meet,Launches.byte_own])
    · exact .round t.1 (S.launches[t.1].ℓ.clusters.clu t.2.1.val) d
        (by simp [In,fp_own he,Ev.fp,round,round_loc,Launches.byte_own])

end Lachesis.Router.History
