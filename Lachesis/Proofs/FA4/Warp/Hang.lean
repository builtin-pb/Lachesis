import Proofs.FA4.Allocator.Room
import Proofs.FA4.Warp.Answers
import Proofs.FA4.Warp.Selected
import Proofs.FA4.Protocol.Safety
import Proofs.Kit.Warp.Blocks

/-!
# The least pending wait

Each blocking event intersects a protocol word, an allocation state or
a rendezvous counter. All three arguments use the same rank, including
instruction stages within an allocation.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {D : E → Prop}

private theorem other_wait {a : Access Loc Empty .thread} (ho : OtherEv (.acc a))
    (hw : barrierWait a.op) : False := by
  obtain ⟨fp,op⟩ := a
  simp only [barrierWait] at hw
  split at hw <;> first | contradiction | exact ho.2

private theorem barrier_location (h : Trace d f) {t : Thread ℓ} {i : Nat} {r : StepOut Loc}
    {st : List (Ev Loc)} {a : Access Loc Empty .thread}
    (hr : (runs t)[i]? = some r) (hs : st ∈ r.own) (he : Ev.acc a ∈ st)
    (hw : barrierWait a.op) : ∃ l ∈ a.fp, ¬OffWord l := by
  have hrec := h.records hr
  unfold role roleAt at hrec
  cases hl : siteAt (passes ℓ t.1) (keys ℓ) t.2 (f.wins t) (f.pos t i) with
  | none =>
    rw [hl,Option.map_none] at hrec
    exact (other_wait (hrec.1 _ hs _ he) hw).elim
  | some s =>
    rw [hl,Option.map_some] at hrec
    cases s with
    | init =>
      obtain ⟨_,_,rfl⟩ := hrec
      simp at hs; subst st; simp at he; subst a; contradiction
    | arrive | expect =>
      obtain ⟨_,rfl⟩ := hrec
      simp at hs; subst st; simp at he; subst a; contradiction
    | load =>
      obtain ⟨_,_,_,_,rfl,_⟩ := hrec
      simp at hs; subst st; simp at he
    | commit =>
      obtain ⟨_,rfl⟩ := hrec
      simp at hs; subst st; simp at he
    | wait b m =>
      obtain ⟨_,_,rfl⟩ := hrec
      obtain ⟨l,hl',ho⟩ : ∃ l ∈ mbFp t.1 b, ¬OffWord l := by
        have hv : (Word.mb b).Valid := (Site.shape hl).1
        obtain ⟨l,hmem⟩ := Word.byte hv t.1
        exact ⟨l,hmem,Word.protected_loc hv hmem⟩
      simp at hs
      rcases hs with rfl | rfl <;> simp at he <;> subst a
      · contradiction
      · exact ⟨l,hl',ho⟩
    | bar id n wait m j =>
      obtain ⟨_,s₀,s₁,_,_,_,rfl,h₀,h₁⟩ := hrec
      rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact (other_wait (h₀ _ he) hw).elim
        · rw [List.mem_singleton] at hs; subst st
          exact (other_wait (h₁ _ he) hw).elim
      · rcases List.mem_cons.mp hs with rfl | hs
        · simp at he; subst a; contradiction
        cases wait <;> simp at hs
        subst st; simp at he; subst a
        exact ⟨_,List.mem_singleton_self _,fun h => h⟩

private theorem pending (hd : decodeKernelText text = .ok d) (hr : (ℓ.prog d).Runs runs)
    (hx : (ℓ.prog d).Executes runs G) (ht : Trace d f) {b : E} (hb : G.WaitsAt D b) :
    (∃ l, G.In b l ∧ ¬OffWord l) ∨ (∃ c, G.In b (.alloc c)) ∨
      ∃ c w m, G.In b (.meet c w m) := by
  obtain ⟨t,_,k,x,he⟩ := hb.thread
  have hbl := hb.2.1
  cases x <;> simp only [Exec.blocks,Exec.acc?,he] at hbl <;> try cases hbl
  case acc a =>
    have hba : a.op.blocks := by simpa using hbl
    obtain ⟨i,j,r,rfl,hri,hacc⟩ := hx.upTo.own_at he
    obtain ⟨_,hs⟩ := hr.1 t
    obtain ⟨s,s',hv⟩ := valid_at hs hri
    have hcode : (decodeKernelText text).toOption.map (fun d =>
        d.body.all (fun x => objectWaits x.2)) = some true := by native_decide
    rw [hd] at hcode
    have hok : ∀ g z, (g,z) ∈ ((ℓ.prog d).env t).code → objectWaits z :=
      fun _ _ h => List.all_eq_true.mp (Option.some.inj hcode) _ h
    rcases object_wait (env_pair (single_of hd).2 t) hok hv hacc hba with hm | ⟨l,hl,hal⟩ | hp
    · rw [env_meet] at hm
      exact .inr (.inr ⟨t.1,t.2.val/32,s.meets,by simp [Exec.In,Exec.fp,he,Ev.fp,hm]⟩)
    · obtain rfl : Loc.alloc t.1 = l := Option.some.inj hl
      exact .inr (.inl ⟨t.1,by simp [Exec.In,Exec.fp,he,Ev.fp,hal]⟩)
    · obtain ⟨_,hk,hj⟩ := bind_getElem_mem hacc
      obtain ⟨l,hl,ho⟩ := barrier_location ht hri (List.mem_of_getElem? hk) (List.mem_of_getElem? hj) hp
      exact .inl ⟨l,by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl,ho⟩

theorem ProgressPoints.responds (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (D) (hang : G.HangAt D)
    (f : Profile ℓ runs) (h : ProgressPoints d f) (hg : Allocator.Trace d f)
    (hs : Allocator.Scope f G) (ht : Trace d f) (hm : Matrix.Trace d f)
    (hP : Inputs ℓ d runs) (ex : Ended d runs G D) :
    ∃ rank : E → Nat, ∀ H : Exec _ {e // D e}, G.RestrictsTo D H → H.Admitted →
      ∀ b, G.WaitsAt D b → (∀ b', G.WaitsAt D b' → rank b ≤ rank b') → G.AnswersLast H b := by
  obtain ⟨rank,hk⟩ := ranked f he.upTo
  refine ⟨rank,?_⟩
  intro H hp ha b hb hmin
  rcases pending hd hr he ht hb with hl | ⟨_,hl⟩ | ⟨_,_,_,hl⟩
  · exact ht.responds hm (hc.threads hd) he hang ex (WarpPoints.elected_prior h hd hc hr hP he hang ht)
      hk hp ha hb hmin hl
  · exact hg.room hd hc he hs hang hp ha hb hl
  · exact h.answers hd hc hr hP he hang ex hg.grants (hg.writes (full_warps hd hc) he.upTo hs)
      hk hp ha hb hmin hl

end Lachesis.FA4
