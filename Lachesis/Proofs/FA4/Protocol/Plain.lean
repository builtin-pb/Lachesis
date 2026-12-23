import Proofs.FA4.Protocol.Inspect

/-! # Fences, asynchronous waits and commit groups -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Flow

variable {e : Env Nat Loc} {v v' : State} {r : StepOut Loc} {eff : Effect}

def Plain (e : Env Nat Loc) (v : State) : Tag → StepOut Loc → Prop
  | .tcWait b, r => ∃ mt, r = ⟨syncEvs e v 0 false mt ++ [[.asyncWait (.tc b)]], []⟩
  | .fence f, r => r = ⟨[[.fence f]], []⟩
  | .groupCommit b, r => r = ⟨[[.commitGroup b]],[]⟩
  | .asyncWait a, r => r = ⟨[[.asyncWait a]],[]⟩
  | _, _ => False

private theorem tc_plain (e : Env Nat Loc) (v : State) (b : Bool) :
    Can e v (.tcWait b) ∧ ∀ r v', Took e v (.tcWait b) r v' → v'.fault = false →
      Plain e v (.tcWait b) r := by
  constructor
  · let mt : Meet := (fun _ => none,.num 0,.num 0)
    have h : (Instr.step e v (.tcWait b) mt).isSome := by
      simp [Instr.step,meetStep,Instr.mask,TState.val,full,MeetOk,Offers.all,mt,
        Option.bind_eq_bind,Option.pure_def]
    obtain ⟨⟨r,v'⟩,hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨mt,r,v',hr⟩
  · rintro r v' ⟨mt,h⟩ hf
    simp only [Instr.step] at h
    rcases meetStep_cases h with ⟨_,rfl,_⟩|⟨_,_,rfl⟩
    · exact ⟨mt,rfl⟩
    contradiction

set_option maxHeartbeats 800000 in
theorem plain_step (hf : v.fault = false) (hseen : Seen e v (some eff))
    (htag : plain eff.tag) :
    (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' → v'.fault = false → Plain e v eff.tag r := by
  obtain ⟨i,ds,⟨g,hc,hg⟩,args,data,hp,_⟩ := hseen
  suffices Can e v i ∧ ∀ r v', Took e v i r v' → v'.fault = false → Plain e v eff.tag r from
    ⟨this.1.valid hc hg hf,fun r v' hv => this.2 _ _ (took hc hg hf hv)⟩
  obtain ⟨tag,_⟩ := eff
  simp only at hp htag ⊢
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals cases hp
  all_goals try contradiction
  all_goals try exact tc_plain e v _
  all_goals refine ⟨⟨(),_,_,rfl⟩,?_⟩; rintro r v' ⟨⟨⟩,h⟩ _; cases h; rfl

theorem plain_record (hf : v.fault = false) (hseen : Seen e v (some eff))
    (htag : plain eff.tag) (hv : Valid e v r v') (hf' : v'.fault = false) :
    Plain e v eff.tag r := (plain_step hf hseen htag).2 r v' hv hf'

theorem Plain.records {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {tag : Tag}
    (h : Plain ((ℓ.prog d).env t) v tag r) : Records t.1 none r := by
  have hm : ((ℓ.prog d).env t).meet v.meets = .meet t.1 (t.2.val / 32) v.meets := rfl
  cases tag <;> simp only [Plain] at h <;> cases h
  all_goals try subst r
  all_goals simp [Records,OtherEv,OtherAccess,OffWord,syncEvs,meetEv,hm]

end Lachesis.FA4.Protocol
