import Proofs.Kit.Warp.Footprint

/-! # Position of a meeting's arrival

The only event which can precede the rendezvous in the record is a
Tensor Memory issue, but in `tensormap.cp_fenceproxy`, whose copy and
release precede it (D-CFP). An unsuccessful meeting with no arrival ends
the thread's run without exiting, and cannot block in the failed record.
-/

namespace Lachesis.Warp

open Lachesis.Front

def laterCount : Instr Reg → Bool
  | .alloc .. | .cluWait => true
  | _ => false

variable {env : Env Reg Loc} {s s' : TState Reg} {i : Instr Reg} {r : StepOut Loc}

private def Post (i : Instr Reg) (ss : List (List (Ev Loc))) : Prop :=
  laterCount i ∨ ∀ st ∈ ss, ∀ fp sm n v, (Ev.acc ⟨fp,.read sm (.wait (.reached n)) v⟩) ∉ st

private def Body (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg)
    (ss : List (List (Ev Loc))) (s' : TState Reg) : Prop :=
  (s'.fault = true ∧ s'.pc = s.pc ∧ ∃ x ins, ss = [[meetEv env s x ins]]) ∨
  ∃ y ord mt ys, ss = syncEvs env s y ord mt ++ ys ∧ Post i ys

private def Frame (env : Env Reg Loc) (s : TState Reg) (i : Instr Reg)
    (r : StepOut Loc) (s' : TState Reg) : Prop :=
  Body env s i r.own s' ∨ (∃ c ys, r.own = [.issue c] :: ys ∧ Body env s i ys s') ∨
  (∃ a b, i = .cpFenceProxy a b) ∧ ∃ pre ys, r.own = pre ++ ys ∧ Post i pre ∧ Body env s i ys s'

private theorem syncBody {x : Nat} {ord ok : Bool} {mt : Meet} {ys : List (List (Ev Loc))}
    {so : Option (TState Reg)} (hp : Post i ys)
    (h : meetStep env s i x ord mt ys so ok = some (r,s')) : Body env s i r.own s' := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> cases h
  · exact .inr ⟨_,_,_,_,rfl,hp⟩
  · exact .inl ⟨rfl,rfl,_,_,rfl⟩

private theorem issued {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access Loc Nat .unit)}
    {s0 : TState Reg} (h : tcIssue env s i x mt c u s0 = some (r,s')) : Frame env s i r s' := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r0,s1⟩,hm,h⟩ := h
  cases h
  exact .inr (.inl ⟨_,_,rfl,syncBody (by simp [Post]) hm⟩)

private theorem allocated {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev Loc)))}
    {after : List (List (Ev Loc))}
    (hrest : ∀ rs, rest () = some rs → Post i (rs ++ after)) (ha : Post i after)
    (h : tcStep env s i x mt rest after = some (r,s')) : Frame env s i r s' := by
  unfold tcStep at h
  left
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs,hrs,h⟩ := h
    exact syncBody (hrest rs hrs) h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, List.nil_append] at h
    exact syncBody ha h

set_option maxHeartbeats 1200000 in
private theorem frame {c : Choice i} (hi : i.mask.isSome) (h : Instr.step env s i c = some (r,s')) :
    Frame env s i r s' := by
  cases i <;> try contradiction
  case cpFenceProxy a b =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,⟨r0,s0⟩,hm,_,_,h⟩ := h
    have hb := syncBody (i := .cpFenceProxy a b) (by simp [Post]) hm
    refine .inr (.inr ⟨⟨_,_,rfl⟩,?_⟩)
    split at h
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := h
      exact ⟨_,_,rfl,by simp [Post],hb⟩
    · simp only [Option.pure_def,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨[_],_,rfl,by simp [Post],hb⟩
  case' bar f => cases f
  all_goals
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    try cases_type* Exists And
  all_goals first
    | exact issued ‹_›
    | refine allocated ?_ ?_ ‹_›
    | refine Or.inl (syncBody ?_ ‹_›)
  all_goals try simp [Post,laterCount,barEvs]
  all_goals try
    intro rs hrs
    simp [Option.bind_eq_some_iff] at hrs
    obtain ⟨_,_,rfl⟩ := hrs
    simp
  all_goals first
    | (split <;> simp)
    | (intros; subst_vars; simp)
    | (intro st hst; obtain ⟨_, rfl⟩ := Env.mem_peerWait hst; simp)

private theorem shape {l : Loc} {o : Offer} {ins : Offers} (hv : Valid env s r s') (hm : MeetR r l o ins) :
    ∃ g i, env.code[s.pc]? = some (g,i) ∧ l = env.meet s.meets ∧ Frame env s i r s' := by
  obtain ⟨_,g,i,hc,hf⟩ := stepFacts hv
  obtain ⟨hi,hg,hl,_⟩ := hf.meet _ _ _ hm
  refine ⟨g,i,hc,hl,?_⟩
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨_,c,h⟩ | ⟨h,_,_⟩
  · exact frame hi h
  · rw [hg] at h; contradiction

theorem arrival_or_fault {l : Loc} {o : Offer} {ins : Offers}
    (hv : Valid env s r s') (hm : MeetR r l o ins) :
    (∃ k, (k ≤ 1 ∨ ∃ g a b, env.code[s.pc]? = some (g,.cpFenceProxy a b)) ∧ ∃ sm v, (r.own[k]?).bind (·[1]?) =
      some (.acc ⟨[l],.rmw sm .rendezvousArrive none v⟩)) ∨
    (s'.fault = true ∧ ¬Exited env s' ∧ ((∃ g a b, env.code[s.pc]? = some (g,.cpFenceProxy a b)) ∨
      ∀ (k j : Nat) a, (r.own[k]?).bind (·[j]?) ≠ some (.acc a))) := by
  obtain ⟨_,_,hc,rfl,hb | ⟨c,ys,hy,hb⟩ | ⟨⟨a,b,rfl⟩,pre,ys,hy,_,hb⟩⟩ := shape hv hm
  · rcases hb with ⟨hf,hp,x,ins,he⟩ | ⟨x,ord,mt,post,he,_⟩
    · exact .inr ⟨hf,by simp [Exited,hp,hc],.inr (by
        rintro (_|k) (_|j) a <;> simp [he,meetEv])⟩
    · exact .inl ⟨0,.inl (by decide),_,_,by rw [he]; rfl⟩
  · rcases hb with ⟨hf,hp,x,ins,rfl⟩ | ⟨x,ord,mt,post,rfl,_⟩
    · exact .inr ⟨hf,by simp [Exited,hp,hc],.inr (by
        rintro (_|_|k) (_|j) a <;> simp [hy,meetEv])⟩
    · exact .inl ⟨1,.inl (by decide),_,_,by rw [hy]; rfl⟩
  · rcases hb with ⟨hf,hp,-⟩ | ⟨x,ord,mt,post,rfl,_⟩
    · exact .inr ⟨hf,by simp [Exited,hp,hc],.inl ⟨_,_,_,hc⟩⟩
    · exact .inl ⟨pre.length,.inr ⟨_,_,_,hc⟩,_,_,by
        rw [hy,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl⟩

private theorem count_body {ys : List (List (Ev Loc))} (h : Body env s i ys s')
    {k j : Nat} {fp sm n v} (he : (ys[k]?).bind (·[j]?) =
      some (.acc ⟨fp,.read sm (.wait (.reached n)) v⟩)) :
    0 < k ∧ (n = env.peers ∨ laterCount i) := by
  rcases h with ⟨_,_,x,ins,rfl⟩ | ⟨x,ord,mt,post,rfl,hp⟩
  · cases k <;> cases j <;> simp [meetEv] at he
  rcases k with _ | _ | k
  · rcases j with _ | _ | j <;> simp [syncEvs,meetEv] at he
  · cases j <;> simp [syncEvs] at he
    exact ⟨by decide,.inl he.2.2.1.symm⟩
  · refine ⟨by omega,.inr (hp.resolve_right ?_)⟩
    intro hp'
    obtain ⟨st,hst,hj⟩ := bind_getElem_mem he
    exact hp' st (List.mem_of_getElem? (by simpa [syncEvs] using hst)) _ _ _ _ (List.mem_of_getElem? hj)

theorem count_step {l : Loc} {o : Offer} {ins : Offers} (hv : Valid env s r s') (hm : MeetR r l o ins)
    {k j : Nat} {fp sm n v} (he : (r.own[k]?).bind (·[j]?) =
      some (.acc ⟨fp,.read sm (.wait (.reached n)) v⟩)) :
    0 < k ∧ (n = env.peers ∨ ∃ g i, env.code[s.pc]? = some (g,i) ∧ laterCount i) := by
  obtain ⟨g,i,hc,_,h⟩ := shape hv hm
  have h' : 0 < k ∧ (n = env.peers ∨ laterCount i) := by
    rcases h with h | ⟨c,ys,hy,h⟩ | ⟨⟨a,b,rfl⟩,pre,ys,hy,hp,h⟩
    · exact count_body h he
    · rw [hy] at he
      cases k with
      | zero => cases j <;> simp at he
      | succ k => exact ⟨by omega,(count_body h he).2⟩
    rw [hy] at he
    by_cases hk : k < pre.length
    · rw [List.getElem?_append_left hk] at he
      obtain ⟨st,hst,hj⟩ := bind_getElem_mem he
      exact ((hp.resolve_left (by simp [laterCount])) st (List.mem_of_getElem? hst) _ _ _ _
        (List.mem_of_getElem? hj)).elim
    rw [List.getElem?_append_right (by omega)] at he
    exact ⟨by have := (count_body h he).1; omega,(count_body h he).2⟩
  exact ⟨h'.1,h'.2.imp_right (fun h => ⟨_,_,hc,h⟩)⟩

end Lachesis.Warp
