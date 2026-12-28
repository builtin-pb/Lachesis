import Kernels.FA4Backward.SafeLocal

/-! # Operation validity and obligations at exit

For a blind store in the auxiliary grids the destination is shared
or global. At a global address the previous state is ordinary data,
including when the store clears an uninitialized dQ word. -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {H : History S} {l : Place} {e : H.E}

theorem History.global_pred (D : Setup S) (ok : H.Sound)
    (ni : ¬H.X.IsInit e) (hi : H.X.In e l) (sp : H.X.space l = .global)
    {a : H.E} (wr : H.X.Writes a) (ha : H.X.In a l) :
    (H.X.wv a).obj = false := by
  by_cases init : H.X.IsInit a
  · exact History.heap_init_plain D ok ni hi sp init ha
  obtain ⟨_,num⟩ := History.heap_numeric D ok wr init ha sp
  rw [num]; rfl

namespace Main.Guarded

open private Exec.strong_mem from Proofs.Kit.ByLocation in
theorem valid (core : Guarded H) (D : Setup S) (ok : H.Sound) : ¬H.X.Invalid := by
  rintro (⟨a,op,ha,hn⟩|⟨a,b,co,next,obj,blind⟩|⟨a,l,str,hi,local_⟩)
  · exact Bool.false_ne_true (hn.symm.trans (core.defined D ok a op ha))
  · obtain ⟨wa,wb,l,ha,hb⟩ := H.ok.wf.co_wf a b co
    have ne : a ≠ b := by rintro rfl; exact H.ok.wf.co_irrefl _ co
    have ni : ¬H.X.IsInit b := fun h =>
      H.ok.co_cycle co (H.ok.wf.co_init _ _ h wa ⟨l,hb,ha⟩ ne.symm)
    by_cases sp : H.X.space l = .global
    · exact Bool.false_ne_true ((History.global_pred D ok ni hb sp wa ha).symm.trans obj)
    by_cases k : (H.X.ctaOf b).1 = 1
    · have tag := History.private_tag ni hb sp
      rw [k] at tag
      exact (core.places ni (.inr wb) hb tag).overwrite co next obj ⟨wb,blind⟩ ni ha hb
    have clean := History.simple D ok ni k
    have shared := (clean.blind wb blind l hb).resolve_left sp
    exact Bool.false_ne_true ((clean.shared_before a l co blind ha hb shared).symm.trans obj)
  obtain ⟨ni,mem⟩ := Exec.strong_mem str hi
  by_cases k : (H.X.ctaOf a).1 = 1
  · have tag := History.private_tag ni hi (by rw [local_]; decide)
    rw [k] at tag
    exact (core.places ni mem hi tag).nonlocal (core.fed D ok) ni mem hi str local_
  exact (History.simple D ok ni k).nonlocal l hi local_

-- As for Router, initial heap and per-launch bytes have no outstanding obligation.
private theorem initial_clear (S : Launches) (l : Place) : (S.prog.init l).owed = false := by
  rcases l with ⟨_|k,v⟩
  · cases v <;> try rfl
    case heap m b =>
      change (match S.init m b with | some n => Val.num n.val | none => .leftover).owed = false
      split <;> rfl
  change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d v).owed = false
  cases S.launches[k]? with
  | none => rfl
  | some g => exact g.ℓ.init_owed g.d v

theorem free (core : Guarded H) (D : Setup S)
    (all : S.prog.Executes H.runs H.X) (done : S.prog.Complete H.runs) : ¬H.X.Leak := by
  rintro ⟨a,owe,last⟩
  have wr := Exec.writes_of_owed owe
  suffices (H.X.wv a).owed = false from Bool.false_ne_true (this.symm.trans owe)
  by_cases init : H.X.IsInit a
  · obtain ⟨_,_,ev⟩ := init
    rw [wv,ev,all.initial_value ev]
    exact initial_clear S _
  by_cases k : (H.X.ctaOf a).1 = 1
  case neg => exact (History.simple D (.inl all) init k).free wr
  by_cases empty : H.X.fp a = []
  · exact (core.clipped init (.inr wr) k empty).2 wr
  obtain ⟨l,hi⟩ := List.exists_mem_of_ne_nil _ empty
  by_cases sp : H.X.space l = .global
  · obtain ⟨_,num⟩ := History.heap_numeric D (.inl all) wr init hi sp
    rw [num]; rfl
  have tag := History.private_tag init hi sp
  rw [k] at tag
  exact (core.places init (.inr wr) hi tag).owed (core.fed D (.inl all)) ⟨all,done⟩ wr init hi last

theorem lifetime (core : Guarded H) (D : Setup S)
    (all : S.prog.Executes H.runs H.X) (done : S.prog.Complete H.runs) : ¬H.X.OutsideLifetime := by
  rintro ⟨a,l,hr|⟨_,_,_,_,iss⟩,no⟩
  · by_cases k : (H.X.ctaOf a).1 = 1
    · have sp : H.X.space l ≠ .global := by
        rcases hr.2.2.1 with s|s <;> rw [s] <;> decide
      have tag := History.private_tag hr.not_init hr.2.1 sp
      rw [k] at tag
      exact no ((core.places hr.not_init hr.1 hr.2.1 tag).lifetime ⟨all,done⟩ hr)
    exact (History.simple D (.inl all) hr.not_init k).lifetime l (.inl hr)
  unfold asyncOp at iss
  split at iss <;> cases iss
  exact History.no_request D H (by assumption)

end Main.Guarded
end Lachesis.Backward
#print axioms Lachesis.Backward.Main.Guarded.valid
#print axioms Lachesis.Backward.Main.Guarded.lifetime
#print axioms Lachesis.Backward.Main.Guarded.free
