import Proofs.Kit.Warp.Footprint

/-!
# Blocking events of a single-CTA instruction

Without a spin loop or a cluster wait, the only possibilities are a
barrier query, a warp rendezvous and the allocator's room test. The
thread instruction's own events suffice, since a stall waits in a thread.
-/

namespace Lachesis.Warp

open Lachesis.Front

variable {L : Type} {env : Env Reg L} {s s' : TState Reg}
  {i : Instr Reg} {r : StepOut L}

def objectWaits : Instr Reg → Bool
  | .spin .. | .casSpin .. | .cluWait => false
  | _ => true

def barrierWait : Op Empty .thread → Bool
  | .read _ (.wait (.parity _)) _ | .read _ (.wait (.past _)) _ => true
  | _ => false

private def classified (env : Env Reg L) (s : TState Reg) : Ev L → Prop
  | .acc a => a.op.blocks →
      a.fp = [env.meet s.meets] ∨ (∃ l, env.alloc = some l ∧ a.fp = [l]) ∨ barrierWait a.op
  | _ => True

private def Classified (env : Env Reg L) (s : TState Reg) (ys : List (List (Ev L))) : Prop :=
  ∀ st ∈ ys, ∀ x ∈ st, classified env s x

private theorem meeting {x : Nat} {ord ok : Bool} {mt : Meet} {ys : List (List (Ev L))}
    {so : Option (TState Reg)} (hy : Classified env s ys)
    (h : meetStep env s i x ord mt ys so ok = some (r,s')) :
    Classified env s r.own := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> cases h <;> simp [Classified,classified,syncEvs,meetEv,Op.blocks] at hy ⊢
  exact hy

private theorem issued {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access L Nat .unit)}
    {s0 : TState Reg} (h : tcIssue env s i x mt c u s0 = some (r,s')) : Classified env s r.own := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r0,s1⟩,hm,h⟩ := h
  cases h
  have hy := meeting (by simp [Classified]) hm
  simpa [Classified,classified] using hy

private theorem allocator {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))}
    {after : List (List (Ev L))}
    (hrest : ∀ rs, rest () = some rs → Classified env s (rs ++ after)) (ha : Classified env s after)
    (h : tcStep env s i x mt rest after = some (r,s')) : Classified env s r.own := by
  unfold tcStep at h
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs,hrs,h⟩ := h
    exact meeting (hrest rs hrs) h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, List.nil_append] at h
    exact meeting ha h

set_option maxHeartbeats 1400000 in
private theorem instr_blocks (hp : env.pair = none) {c : Choice i}
    (hi : objectWaits i) (h : Instr.step env s i c = some (r,s')) :
    Classified env s r.own := by
  have hss : env.sides = some [.own] := by simp [Env.sides,hp]
  cases i <;> try contradiction
  case alloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,la,hla,_,_,_,_,ss,hss',h⟩ := h
    rw [hss] at hss'
    cases hss'
    refine allocator ?_ (by simp [Classified,classified]) h
    intro rs hrs
    simp only [hp, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
    obtain ⟨_,_,ls,hls,cs,_,rfl⟩ := hrs
    have he : ls = [la] := Option.some.inj hls.symm
    simp [he,hla,Classified,classified,Op.blocks]
  case clcQuery _ _ _ fld =>
    rcases fld with _ | ⟨_,_⟩ <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h <;> cases_type* Exists And <;>
      subst_vars <;> simp [Classified]
  case cpAsync =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := h
    split at h <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h <;>
      cases_type* Exists And <;> subst_vars <;> simp [Classified,classified]
  case cpFenceProxy =>
    obtain ⟨mt, v, n⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, ⟨r0, s0⟩, hm, ls, -, h⟩ := h
    have hy := meeting (by simp [Classified]) hm
    split at h <;> simp only [Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨-, -, lw, -, rfl, -⟩ := h
      simpa [Classified, classified, Op.blocks] using hy
    · obtain ⟨rfl, -⟩ := h
      simpa [Classified, classified, Op.blocks] using hy
  case' bar f => cases f
  all_goals
    simp only [Instr.step,loadStep,Env.peerWait_unpaired hp,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    try cases_type* Exists And
    try subst_vars
  all_goals
    try first
      | exact issued ‹_›
      | refine allocator ?_ ?_ ‹_›
      | refine meeting ?_ ‹_›
  all_goals try simp [Classified,classified,barEvs,Op.blocks,barrierWait]
  all_goals try
    intro rs hrs
    simp [Option.bind_eq_some_iff] at hrs
    first | obtain rfl := hrs | obtain ⟨_,_,rfl⟩ := hrs
    simp
  all_goals try split <;> simp
  all_goals intros; subst_vars; first | (intro hb; cases hb) | simp_all

theorem object_wait (hp : env.pair = none) (hok : ∀ g i, (g,i) ∈ env.code → objectWaits i)
    (hv : Valid env s r s') {k j : Nat} {a : Access L Empty .thread}
    (he : (r.own[k]?).bind (·[j]?) = some (.acc a)) (hb : a.op.blocks) :
    a.fp = [env.meet s.meets] ∨ (∃ l, env.alloc = some l ∧ a.fp = [l]) ∨ barrierWait a.op := by
  obtain ⟨st,hk,hj⟩ := bind_getElem_mem he
  unfold Valid at hv
  split at hv
  next g i hc =>
    rcases post_of_step hv with ⟨_,c,h⟩ | ⟨_,rfl,_⟩
    · exact instr_blocks hp (hok _ _ (List.mem_of_getElem? hc)) h _ (List.mem_of_getElem? hk)
        _ (List.mem_of_getElem? hj) hb
    · simp at hk
  next => exact hv.elim

end Lachesis.Warp
