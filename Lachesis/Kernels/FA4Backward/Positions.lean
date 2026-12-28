import Kernels.FA4Backward.Trace

/-! # Positions of visible actions in an instruction prefix

Keep the strictly increasing embedding into all instructions. It lets a
read-from argument name the same record as a numerical calculation. -/

namespace Lachesis.Backward.Script
open Front Flow
variable {S : Launches} {t : S.Thread} {A : Type} {p : Script A}
  {m k i : Nat} {bs rs cs : List Record} {f g : List A} {r : Record}

theorem Reads.passes (h : p.Reads t m f bs rs k g cs) : ∀ r ∈ rs, r.fails = false := by
  induction h with
  | nil => simp
  | quiet q _ _ ih => exact List.forall_mem_cons.mpr ⟨q.passes,ih⟩
  | act _ _ ok _ ih => exact List.forall_mem_cons.mpr ⟨ok,ih⟩

variable (p t)

/-- The index of action j in the full instruction prefix is atLine j.
The remaining positions are the ones the ordering proof can skip. -/
structure Positions (m : Nat) (rs : List Record) (acts : List A) (log : List Record)
    (atLine : Nat → Nat) : Prop where
  size : acts.length = log.length
  mono : StrictMono atLine
  seen : ∀ j, ∀ a, acts[j]? = some a →
    ∃ r, log[j]? = some r ∧ rs[atLine j]? = some r ∧
      let w := m + ((acts.take j).map p.meetings).sum
      p.shape a w r ∧ p.reply a w r
  cover : ∀ i r, rs[i]? = some r →
    (Quiet t r ∧ Fields.Heard t r) ∨ ∃ j < acts.length, atLine j = i

variable {p t}

private def insertFirst (pos : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pos j+1

private theorem ordered {pos : Nat → Nat} (h : StrictMono pos) : StrictMono (insertFirst pos) := by
  intro x y lt
  cases y with
  | zero => omega
  | succ y =>
    cases x with
    | zero => exact Nat.succ_pos _
    | succ x => exact Nat.succ_lt_succ (h (Nat.lt_of_succ_lt_succ lt))

theorem Reads.positions (h : p.Reads t m f bs rs k g cs) :
    ∃ acts log pos, f = acts ++ g ∧ cs = log.reverse ++ bs ∧
      k = m + (acts.map p.meetings).sum ∧ p.Positions t m rs acts log pos := by
  induction h with
  | nil =>
    exact ⟨[],[],id,rfl,rfl,rfl,rfl,strictMono_id,by simp,by simp⟩
  | quiet q heard _ ih =>
    obtain ⟨acts,log,pos,rfl,e,hk,len,mono,seen,cover⟩ := ih
    refine ⟨acts,log,(fun j => pos j + 1),rfl,e,hk,len,
      fun _ _ h => Nat.succ_lt_succ (mono h),?_,?_⟩
    · intro j a ha
      obtain ⟨v,vh,vr,rest⟩ := seen j a ha
      exact ⟨v,vh,vr,rest⟩
    rintro (_|j) r hr
    · obtain rfl := Option.some.inj hr
      exact .inl ⟨q,heard⟩
    rcases cover j r hr with h|⟨u,hu,he⟩
    · exact .inl h
    exact .inr ⟨u,hu,congrArg Nat.succ he⟩
  | @act _ w a f g cs bs r rs shape reply _ _ ih =>
    obtain ⟨acts,log,pos,rfl,e,hk,len,mono,seen,cover⟩ := ih
    refine ⟨a::acts,r::log,insertFirst pos,rfl,by simp [e],
      by rw [hk,List.map_cons,List.sum_cons,add_assoc],congrArg Nat.succ len,ordered mono,?_,?_⟩
    · rintro (_|j) b hb
      · obtain rfl := Option.some.inj hb
        exact ⟨r,rfl,rfl,shape,reply⟩
      obtain ⟨v,vh,vr,rest⟩ := seen j b hb
      refine ⟨v,vh,vr,?_⟩
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,← add_assoc]
      exact rest
    rintro (_|j) v hv
    · exact .inr ⟨0,Nat.succ_pos _,rfl⟩
    rcases cover j v hv with h|⟨u,hu,he⟩
    · exact .inl h
    exact .inr ⟨u+1,Nat.succ_lt_succ hu,congrArg Nat.succ he⟩

end Lachesis.Backward.Script
#print axioms Lachesis.Backward.Script.Reads.positions
