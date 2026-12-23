import Proofs.Snapshot.Shared.Project.Shuffle

/-! # A common broadcast at a warp's first rendezvous

The proof needs only straight-line code before the shuffle and an
input value computable by each lane. It makes no assumptions about
the remainder of the kernel, in particular no agreement about which
warp path comes next.
-/

namespace Lachesis.Project
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads}
  {q dst pred' : Nat} {a : Src Nat} {val : Nat → Nat → Nat}

private theorem reaches {l : Loc} {o : Offer} {ins : Offers} {m k j : Nat}
    (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (checked : plain d.body q) (here : ownAt runs t m k j = some (.meet l o ins)) :
    q < (runs t).length ∧ ∃ n, l = .meet t.1 (t.2 / 32) n := by
  obtain ⟨r,s,z,hit,hv,ev⟩ := ownAt_step issued here
  have atKey := ((valid_meets hv).2 _ _ _ ⟨k,j,ev⟩).1
  refine ⟨?_,s.meets,atKey⟩
  obtain ⟨live,_⟩ := List.getElem?_eq_some_iff.mp hit
  by_cases early : m < q
  · obtain ⟨z,h⟩ := issued t
    obtain ⟨x,start,_⟩ := trace_of_run h
    have pc := (x.head start rfl checked live early.le).1
    rcases x.step hit with valid | ⟨_,empty,_⟩
    · obtain ⟨_,g,i,site,f⟩ := stepFacts valid
      have mask := (f.meet _ _ _ ⟨k,j,ev⟩).1
      rw [(plain.line (e := (ℓ.prog d).env t) checked (by omega) site).2] at mask
      contradiction
    · simp [empty] at ev
  omega

variable (code : plain d.body q)
  (site : d.body[q]? = some (none,.shfl .idx dst pred' a (.imm 0) (.imm 31) (.imm full)))
  (apart : dst ≠ pred')
  (input : ∀ t (x : Trace ((ℓ.prog d).env t) (runs t)), x.st 0 = ((ℓ.prog d).env t).start →
     q < (runs t).length → (x.st q).val ((ℓ.prog d).env t) a = some (val t.1 (t.2 / 32)) ∧
       val t.1 (t.2 / 32) < 2^32)

include code site apart input

private theorem response
    (x : Trace ((ℓ.prog d).env t) (runs t)) (start : x.st 0 = ((ℓ.prog d).env t).start)
    (lt : q < (runs t).length) :
    ∃ ins, ownAt runs t q 0 0 = some (.meet (.meet t.1 (t.2/32) 0) ⟨q,val t.1 (t.2/32)⟩ ins) ∧
      (MeetOk (x.st q) ins →
        (∃ v, ownAt runs t q 1 0 = some (.acc ⟨[.meet t.1 (t.2/32) 0],
          .read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩)) ∧
        (ins 0 = none → (x.st (q+1)).fault = true ∧ (x.st (q+1)).pc = q) ∧
        ∀ o, ins 0 = some o → (x.st (q+1)).fault = false ∧
          (x.st (q+1)).pc = q+1 ∧ (x.st (q+1)).regs dst = some o.arg) := by
  obtain ⟨pc,count,hf⟩ := x.head start rfl code lt le_rfl
  obtain ⟨arg,fits⟩ := input t x start lt
  have line := site
  rw [← pc] at line
  have h := (x.step (List.getElem?_eq_getElem lt)).broadcast hf line arg fits apart
  rw [count,pc] at h
  simp only [ownAt,List.getElem?_eq_getElem lt,Option.bind_some]
  obtain ⟨ins,hev,after⟩ := h
  exact ⟨ins,hev,fun ok => (after ok).2⟩

variable (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
   (met : (ℓ.prog d).Met runs)
   (x : Trace ((ℓ.prog d).env t) (runs t)) (start : x.st 0 = ((ℓ.prog d).env t).start)
   (lt : q < (runs t).length)

include issued met start lt

theorem initial_shuffle :
    ∃ ins, ownAt runs t q 0 0 = some (.meet (.meet t.1 (t.2/32) 0) ⟨q,val t.1 (t.2/32)⟩ ins) ∧
      (∃ v, ownAt runs t q 1 0 = some (.acc ⟨[.meet t.1 (t.2/32) 0],
        .read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩)) ∧
      ((ins 0 = none ∧ (x.st (q+1)).fault = true ∧ (x.st (q+1)).pc = q) ∨
        ((x.st (q+1)).fault = false ∧ (x.st (q+1)).pc = q+1 ∧
          (x.st (q+1)).regs dst = some (val t.1 (t.2/32)))) := by
  obtain ⟨ins,ev,conclude⟩ := response code site apart input x start lt
  have same : ∀ k {o}, ins k = some o → o = ⟨q,val t.1 (t.2/32)⟩ := by
    apply prescribed met ev (fun _ => ⟨q,val t.1 (t.2/32)⟩)
    intro u m a' b y other record
    obtain ⟨live,n,whereAt⟩ := reaches issued code record
    obtain ⟨last,run⟩ := issued u
    obtain ⟨otherX,beg,_⟩ := trace_of_run run
    obtain ⟨reply,offer,_⟩ := response code site apart input otherX beg live
    obtain ⟨c,w,-⟩ := Loc.meet.inj whereAt
    exact ⟨q,0,0,reply,by rw [c,w]; exact offer⟩
  have ok : MeetOk (x.st q) ins := by
    unfold MeetOk Offers.all
    apply List.all_eq_true.mpr
    intro k _
    cases h : ins k with
    | none => rfl
    | some o =>
      rw [same k h]
      simp [(x.head start rfl code lt le_rfl).1]
  obtain ⟨wait,missing,success⟩ := conclude ok
  refine ⟨ins,ev,wait,?_⟩
  cases h : ins 0 with
  | none => exact .inl ⟨rfl,missing h⟩
  | some o => exact .inr (by rw [same 0 h] at h; exact success _ h)

end Lachesis.Project
