import Kernels.GatedDelta.MeetHistory
import Kernels.GatedDelta.MeetMma
import Kernels.GatedDelta.MeetAlloc
import Kernels.GatedDelta.MeetExchange

/-! # Returned warp operations

The issue preceding a Tensor Memory transfer shifts the stages by one.
Allocation appends the second phase of its meeting. Both use the same
answer theorem at the first wait. A warp MMA has suppliers whenever
that wait has returned, even for a numerical result left open.
-/

namespace Lachesis.GatedDelta
open Front
open Lachesis.Float (bf16)

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i m pc arg : Nat}
    {u : Told} {v : Pick} {r : Rec}

private theorem bind_present {A B : Type} {x : Option A} {f : A → Option B}
    (a : x.isSome) (b : ∀ y, (f y).isSome) : (x.bind f).isSome := by
  obtain ⟨y,rfl⟩ := Option.isSome_iff_exists.mp a
  exact b y

theorem syncWords_present {e : Env Nat Loc} {width : Nat} {acc : List Nat}
    (all_ : ∀ q, (u.ins q).isSome) : (syncWords e width acc u v).isSome := by
  unfold syncWords
  rw [Option.isSome_map]
  unfold mmaSyncOuts
  apply mapM_isSome
  rintro ⟨⟨j,l⟩,idx⟩ _
  simp only [matrixCoord,syncKey,Numerics.Key.sync,show (bf16 : Numerics.Elt).bits = 16 from rfl,
    show max 32 16 / 16 = 2 from rfl, Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind]
  apply bind_present
  · apply bind_present
    · apply mapM_isSome
      intro p _
      split
      · exact bind_present (all_ _) (fun _ => rfl)
      · omega
    · exact fun _ => rfl
  intro _
  apply bind_present
  · apply bind_present
    · apply mapM_isSome
      intro p _
      split
      · exact bind_present (all_ _) (fun _ => rfl)
      · omega
    · exact fun _ => rfl
  exact fun _ => rfl

namespace History

variable (H : History k d) {P : Fin 32 → Offer → Prop}

theorem transfer_good {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    {check : Told → Pick → Prop}
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.transfer t pc arg op accesses check).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc) (uniform : ∀ q o, P q o → o.arg = arg)
    (ready : (∀ q, ∃ o, u.ins q = some o ∧ P q o) → check u v) :
    r = ⟨[.issue op] :: Tree.met t m pc arg false u,[accesses u]⟩ ∧
      r.fails = false ∧ check u v ∧ ∀ q, ∃ o, u.ins q = some o ∧ P q o := by
  change r = ⟨[.issue op] :: (Tree.meetRecord t m pc arg false (ArgOk arg u.ins) [] true u).own,
    [accesses u]⟩ at act
  have own : r.own = [[.issue op]] ++ (Tree.meetRecord t m pc arg false (ArgOk arg u.ins) [] true u).own :=
    congrArg StepOut.own act
  obtain ⟨hs,hok,answers⟩ := off.record reach at_ own site (fun h => arg_agrees h uniform)
  simp only [Tree.meetRecord,hs,hok,Bool.and_true,↓reduceIte,List.append_nil] at act
  exact ⟨act,by rw [act]; rfl,ready answers,answers⟩

theorem grant_good
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.grant t pc).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc)
    (uniform : ∀ q o, P q o → o.arg = Nat.pair 512 (adr 560)) :
    r = ⟨Tree.met t m pc (Nat.pair 512 (adr 560)) false u ++
      Tree.allocTail t m u v (rectangle t.1 0 128 512),[]⟩ ∧
    r.fails = false ∧ ∀ q, ∃ o, u.ins q = some o ∧ P q o := by
  have hr := act.1
  obtain ⟨hs,hok,answers⟩ := off.record (pre := []) reach at_ (congrArg StepOut.own hr)
    site (fun h => arg_agrees h uniform)
  simp only [Tree.meetRecord,hs,hok,Bool.and_true,↓reduceIte] at hr
  refine ⟨hr,?_,answers⟩
  rw [hr,Tree.met_fails]
  unfold Tree.allocTail
  split <;> rfl

theorem exchange_good {j : Fin 32}
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.exchange t pc arg j).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc) :
    r.fails = false ∧ ∃ o, u.ins j = some o ∧ P j o := by
  unfold Tree.exchange at act
  obtain ⟨_,hf,_,answers⟩ := H.meeting_good at_ act reach off site (fun _ => rfl)
    (fun all_ => ⟨Option.isSome_iff_exists.mpr ⟨_,(all_ j).choose_spec.1⟩,trivial⟩) rfl
  exact ⟨hf,answers j⟩

theorem mmaSync_good {width : Nat} {ab acc : List Nat} {check : Told → Pick → Prop}
    (at_ : (H.runs t)[i]? = some r)
    (act : (Tree.mmaSync (env k d t) t pc width ab acc check).effect m u v r)
    (reach : H.Reaches t i m) (off : H.OffersAt t m P)
    (site : ∀ q o, P q o → o.site = pc)
    (ready : (∀ q, ∃ o, u.ins q = some o ∧ P q o) → check u v) :
    r.fails = false ∧ check u v ∧ ∀ q, ∃ o, u.ins q = some o ∧ P q o := by
  unfold Tree.mmaSync at act
  exact (H.meeting_good at_ act reach off site (fun _ => rfl) (fun all_ =>
    ⟨syncWords_present (fun q => Option.isSome_iff_exists.mpr ⟨_,(all_ q).choose_spec.1⟩),
      ready all_⟩) rfl).2

end History
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.History.transfer_good
#print axioms Lachesis.GatedDelta.History.grant_good
#print axioms Lachesis.GatedDelta.History.mmaSync_good
