import Kernels.SpeculativeTree.FineStallClock
import Kernels.SpeculativeTree.Origin

/-! # Only rendezvous can be pending

A blocking stage in any of the three texts is strictly after an offer
at the same instruction. At a stall this puts the offer in the admitted
prefix even when the wait itself is outside it. -/

namespace Lachesis.SpeculativeTree.Stall
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {r : Record} {s z : TState Reg}

private def ordinary : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .bra .. | .exit | .atom ..
  | .asyncWait .. | .launchDependents | .unpack .. => true
  | _ => false

private def check (permit : Bool) : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync) | (_,.shfl ..) | (_,.redux ..) => permit
  | (_,i) => ordinary i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem body (H : History S programs n calls) (t : S.Thread) :
    S.launches[t.1].d.body.all (check (t.1.val%3 != 0)) = true := by
  have l := Nat.mod_lt t.1.val (by decide : 0 < 3)
  rcases show t.1.val%3 = 0 ∨ t.1.val%3 = 1 ∨ t.1.val%3 = 2 by omega with h|h|h
  · rw [H.walk_program h,h]; decide +kernel
  · rw [H.chunk_program h,h]; decide +kernel
  · rw [H.final_program h,h]; decide +kernel

private theorem line (H : History S programs n calls) {j : Nat} {g i}
    (hl : (S.prog.env t).code[j]? = some (g,i)) : check (t.1.val%3 != 0) (g,i) := by
  have mem : (g,i) ∈ S.launches[t.1].d.body ∨ i = .asyncWait .start ∨ i = .bra 0 := by
    have h := List.mem_of_getElem? hl
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog] at h
    split at h
    · exact .inl h
    simp only [startAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    tauto
  rcases mem with hm|rfl|rfl
  · exact List.all_eq_true.mp (body H t) _ hm
  · cases g <;> rfl
  · cases g <;> rfl

private def OnlyMeet (t : S.Thread) (r : Record) :=
  ∀ ⦃k j : Nat⦄ ⦃a : Access Location Empty .thread⦄,
    (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks →
    t.1.val%3 ≠ 0 ∧ 0 < k ∧ ∃ μ m o ins v,
      let l := (S.prog.env t).meet μ m
      (r.own[0]?).bind (·[0]?) = some (.meet l o ins) ∧
      (r.own[0]?).bind (·[1]?) = some (.acc ⟨[l],.rmw .weak .rendezvousArrive none v⟩) ∧
      ((k=1 ∧ ∃ y, a = ⟨[l],.read .weak (.wait (.reached ((S.prog.env t).peers μ))) y⟩) ∨
       k=3 ∧ (S.prog.env t).bar 0 ∈ a.fp)

private theorem failed (h : OnlyMeet (S:=S) t r) : OnlyMeet (S:=S) t r.fail := by
  intro k j a at_ bl
  by_cases lt : k < r.own.length
  · simp only [StepOut.fail,List.getElem?_append_left lt] at at_
    simp only [StepOut.fail,List.getElem?_append_left (show 0 < r.own.length by omega)]
    exact h at_ bl
  simp only [StepOut.fail,List.getElem?_append_right (Nat.le_of_not_lt lt)] at at_
  cases eq : k-r.own.length <;> cases j <;> simp [eq] at at_

private theorem sync {μ x : Nat} {v : Told}
    (p : t.1.val%3 ≠ 0) :
    OnlyMeet (S:=S) t ⟨syncEvs (S.prog.env t) s μ x false v ++ [],[]⟩ := by
  intro k j a h bl
  rcases k with _|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at h
  · subst a
    contradiction
  subst a
  exact ⟨p,by decide,μ,s.meets,_,_,_,rfl,rfl,.inl ⟨rfl,_,rfl⟩⟩

private theorem bar_sync {pc m : Nat} {v : Told}
    (p : t.1.val%3 ≠ 0) :
    OnlyMeet (S:=S) t (Dispatch.Bar.arrival (S.prog.env t) pc m v) := by
  intro k j a h bl
  rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
    simp [Dispatch.Bar.arrival,syncEvs,meetEv,barEvs] at h
  all_goals subst a
  · contradiction
  · exact ⟨p,by decide,full,m,_,_,_,rfl,rfl,.inl ⟨rfl,_,rfl⟩⟩
  · contradiction
  exact ⟨p,by decide,full,m,_,_,_,rfl,rfl,.inr ⟨rfl,List.mem_cons_self⟩⟩

private theorem warp {x : Nat} {v : Told} {c : Pick} {i : Instr Reg}
    {post : Option (TState Reg)}
    (p : t.1.val%3 ≠ 0)
    (h : meetStep (S.prog.env t) s i x false v c [] post = some (r,z)) :
    OnlyMeet (S:=S) t r := by
  obtain ⟨_,eq,_⟩ := meetStep_read h
  rw [← eq]
  cases yes : MeetOk s v.ins
  · intro k j a hit _
    rcases k with _|_|k <;> cases j <;> simp [StepOut.fail,meetEv] at hit
  simp only [Bool.and_self,↓reduceIte]
  cases post
  · exact failed (sync p)
  · exact sync p

private theorem plain {i : Instr Reg} {y : Told} {p : Pick}
    (hi : ordinary i) (h : Instr.step (S.prog.env t) s y p i = some (r,z)) :
    OnlyMeet (S:=S) t r := by
  have free : ∀ st ∈ r.own, ∀ a : Access Location Empty .thread, .acc a ∈ st → ¬a.op.blocks := by
    cases i <;> cases hi
    case ld =>
      simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,he,rfl,_⟩ := h
      intro st hs a ha
      cases List.mem_singleton.mp hs
      obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp ha
      cases eq
      exact Bool.false_ne_true
    case st =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
      intro st hs a ha
      cases List.mem_singleton.mp hs
      obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp ha
      cases eq
      exact Bool.false_ne_true
    all_goals
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      cases_type* Exists And
      subst_vars
      simp [Op.blocks]
  intro k j a at_ bl
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp at_
  exact (free _ (List.mem_of_getElem? hs) a (List.mem_of_getElem? ha) bl).elim

private theorem valid (H : History S programs n calls) (hv : Valid (S.prog.env t) s r z) :
    OnlyMeet (S:=S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · have ok := line H hl
      unfold check at ok
      split at ok <;> rename_i he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      next =>
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          exact bar_sync (bne_iff_ne.mp ok)
        · cases h
          intro k j a hit _
          rcases k with _|_|k <;> cases j <;> simp [Dispatch.Bar.failed] at hit
      next =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,_,_,_,_,h⟩ := h
        exact warp (bne_iff_ne.mp ok) h
      next =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,h⟩ := h
        exact warp (bne_iff_ne.mp ok) h
      next => exact plain ok h
    · intro k j a at_
      simp at at_
  next => contradiction

private theorem only_meet (H : History S programs n calls) {i : Nat} (hr : (H.runs t)[i]? = some r) :
    OnlyMeet (S:=S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H v
  cases f with
  | error => apply failed; intro k j a at_; simp at at_
  | unset _ _ _ v _ => exact failed (valid H v)

theorem pending_offer (σ : Stall S n calls) {b : σ.E} (wait : σ.Waiting t b) :
    t.1.val%3 ≠ 0 ∧ ∃ i e μ m o v,
      σ.H.X.ev e = .own t (t,i) 0 (.meet ((S.prog.env t).meet μ m) o v) ∧
      (μ = full → σ.Offered t m) ∧
      ((μ = full → σ.WarpWait t m) ∨ σ.H.barAt t i ∧ σ.CtaWait t (σ.H.barIndex t i)) := by
  have block := wait.1.2.1
  obtain ⟨u,q,k,x,ev⟩ := blocks_thread block
  obtain rfl : u = t := by simpa [thOf,ev] using wait.2
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,_,at_⟩ := Prog.own_name hn ev
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp at_
  cases x with
  | acc a =>
    have bl : a.op.blocks := by
      simp only [blocks,acc?,ev,Option.any_some] at block
      cases h : a.op with
      | read s u v => rw [h] at block; cases u <;> exact block
      | rmw s u use v =>
        rw [h] at block
        cases use with
        | none => exact block
        | some a => cases a <;> exact block
      | _ => rw [h] at block; exact block
    obtain ⟨p,gt,μ,m,o,v,y,first,arr,how⟩ := only_meet σ.H (t:=u) hr hit bl
    let l := (S.prog.env u).meet μ m
    obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,gt⟩) (j:=0) (y:=.meet l o v)
      (by rw [ownAt,hr]; exact first)
    obtain ⟨z,hz⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,gt⟩) (j:=1)
      (y:=.acc ⟨[l],.rmw .weak .rendezvousArrive none y⟩) (by rw [ownAt,hr]; exact arr)
    refine ⟨p,i,e,μ,m,o,v,he,?_,?_⟩
    · rintro rfl
      exact ⟨z,_,_,_,_,hz⟩
    rcases how with ⟨rfl,a',rfl⟩|⟨rfl,mem⟩
    · left
      rintro rfl
      exact ⟨b,wait,i,a',ev⟩
    rcases σ.H.bar_shape (t:=u) hr with no|⟨pc,j',y',rfl⟩
    · obtain ⟨s,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
      rw [History.bar] at mem
      exact (no.2 s (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ _ mem).elim
    exact .inr ⟨⟨pc,j',y',hr⟩,b,wait,i,j',pc,y',_,hr,ev,rfl⟩
  | _ => simp [blocks,acc?,ev] at block

end Lachesis.SpeculativeTree.Stall
#print axioms Lachesis.SpeculativeTree.Stall.pending_offer
