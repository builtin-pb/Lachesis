import Proofs.FA4.Allocator.Classify

/-! # Answer the allocator's room test even on a stalled run -/

namespace Lachesis.FA4.Allocator

open Lachesis.Front

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {a // D a}}
  {c : Nat} {a : E}

theorem entry_lt_drain {pc pc' : Nat} : (⟨0,0,pc⟩ : Point) < drain ℓ c pc' :=
  .inl (Nat.succ_pos _)

theorem Trace.update (h : Trace d f) (hw : ℓ.nthreads % 32 = 0)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hs : Scope f G)
    (hi : ¬G.IsInit a) (hl : G.In a (.alloc c)) : Update f G c a :=
  locate_word h hw hx (hs.word hi hl) hl

theorem Trace.writes (h : Trace d f) (hw : ℓ.nthreads % 32 = 0)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hs : Scope f G) : AllocatorWrites f G := by
  intro a c _ hi hl
  cases h.update hw hx hs hi hl with
  | take ht _ h | give ht h | free ht _ h =>
    obtain ⟨i,hp,he⟩ := h
    refine ⟨_,_,_,_,he,ht.1,ht.2,by simp [Exec.Reads,Exec.acc?,he,Op.reads],?_⟩
    rw [hp]
    first | exact .inr ⟨rfl,rfl⟩ | exact .inl entry_lt_drain

theorem Trace.room (h : Trace d f) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hx : (ℓ.prog d).Executes runs G) (hs : Scope f G) (hh : G.HangAt D)
    (hp : G.RestrictsTo D H) (ha : H.Admitted)
    (hb : G.WaitsAt D a) (hl : G.In a (.alloc c)) : G.AnswersLast H a := by
  obtain ⟨_,_,_,_,he⟩ := hb.thread
  have hm := hb.2.1
  have hw := full_warps hd hc
  cases h.update hw hx.upTo hs (Exec.not_init_own he) hl with
  | take ht _ he =>
    obtain ⟨i,hpos,hq⟩ := he
    rw [←ht.1] at hq
    exact ProgressPoints.room hd hc hx hh h.grants (h.writes hw hx.upTo hs) hp ha hq hpos ht.2 hb
  | give _ he | free _ _ he =>
    obtain ⟨_,_,hq⟩ := he
    simp [Exec.blocks,Exec.acc?,hq,Op.blocks] at hm

end Lachesis.FA4.Allocator
