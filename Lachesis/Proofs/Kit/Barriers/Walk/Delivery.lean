import Proofs.Kit.Barriers.Walk.Selected
import Proofs.Kit.Barriers.Dispatch.Agreement

/-! # Supply the actual parameter and mailbox replies before a stop -/

namespace Lachesis.Flow.Barriers.Walk

open Exec.Protocol Prog Front Mailbox

section

private theorem located {L : Type} {e : Env Nat L} {rs} {x : Tape e rs} {inp : Inputs}
    {a b : Nat} {p} (h : p ∈ contacts x inp a b) : a ≤ p.1 ∧ p.1 < b := by
  obtain ⟨j,inJ,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨k,lt,rfl⟩ := List.mem_range'.mp inJ
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  simp only [Nat.one_mul]
  omega

def acquires {e : Env Nat Loc} {rs} (x : Tape e rs) (inp : Inputs) (w : LocalWord) (j : Nat) :=
  ((contacts x inp 0 j).filter (waitsOn w ∘ Prod.snd)).length

theorem turn_eq {e : Env Nat Loc} {rs} (x : Tape e rs) (inp : Inputs)
    {j : Nat} (lt : j < rs.length) (w : LocalWord) :
    turn x inp w j = acquires x inp w j - 1 := by
  let finish := untilLive x rs.length
  have le : j ≤ finish := by unfold finish untilLive; split <;> omega
  have split : contacts x inp 0 finish = contacts x inp 0 j ++ contacts x inp j finish := by
    simp only [contacts,Nat.sub_zero,←List.flatMap_append]
    rw [←Nat.add_sub_of_le le,←List.range'_append_1]
    simp
  let before (p : Nat × Pulse) := decide (p.1 < j) && waitsOn w p.2
  have a : (contacts x inp 0 j).filter before =
      (contacts x inp 0 j).filter (waitsOn w ∘ Prod.snd) := by
    apply List.filter_congr
    intro p hp
    simp [before,(located hp).2]
  have b : (contacts x inp j finish).filter before = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [before,not_lt.mpr (located hp).1]
  change ((contacts x inp 0 finish).filter before).length - 1 = _
  rw [split,List.filter_append,a,b,List.append_nil]
  rfl

theorem indexAt {e : Env Nat Loc} {rs} {x : Tape e rs} {inp : Inputs}
    {j : Nat} {xs} (seg : Segment x inp 0 j xs) (lt : j < rs.length) (w : LocalWord) :
    turn x inp w j = count w xs - 1 := by
  have eq : (signals xs).filter (waitsOn w) = xs.filter (waitsOn w) := by
    rw [signals,List.filter_filter]
    apply List.filter_congr
    intro p _
    cases p <;> simp [waitsOn]
  rw [turn_eq x inp lt,acquires,← List.length_map (f := Prod.snd),← List.filter_map,seg.contacts_ok.1,eq]
  rfl

variable {E : Type} {ℓ : KLaunch} {d : KDecoded} {stride : Nat}
  {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {n addr k : Nat} {g : Guard Nat} {ds : List Nat}

/-- Parameter values come from the issued records. Only the load itself
needs to be in the ordinary part of the lane's tape. -/
theorem parameter_prefix (ha : ℓ.Admits d) (slots : Warp.slots stride d)
    (names : (d.V.vars.map (·.name)).Nodup) (clean : d.body.all (fun gi => !Warp.writesParam gi.2))
    (sub : runs t <+: issued t)
    (hl : ∀ u, Prog.Later ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (issued u))
    (hx : (ℓ.prog d).ExecutesUpTo issued G) (adm : G.Admitted)
    (lt : n < (runs t).length) (done : Present issued G t n)
    (line : d.body[((tape t).st n).pc]? = some (g,.ld .weak (.sp .param) k ds (.imm addr)))
    (onGuard : g.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (v : Valuation) :
    Results (valuation ℓ stride v) ((tape t).st n) ((tape t).st (n+1)) ds
      ((List.range ds.length).map fun j => some (parameter addr j k)) := by
  have recd := List.getElem?_eq_getElem lt
  have valid := (tape t).step recd
  have same : (issued t)[n]? = (runs t)[n]? := by
    obtain ⟨_,eq⟩ := sub
    rw [←eq,List.getElem?_append_left lt]
  have params := Warp.param_step ha names clean hl hx adm (same.trans recd) valid
    (fun _ _ _ _ _ _ j _ _ _ ev => done j _ ev)
  obtain ⟨cs,step⟩ := took line onGuard ((tape t).fault_free lt) valid
  obtain ⟨len,hg⟩ := Warp.slot_load slots ha names params line step
  intro b hb
  refine (hb.write (cs := cs) _ ?_).change (Writes.vector step).2
  rw [List.forall₂_iff_get]
  refine ⟨by simp [len],?_⟩
  intro i hi hi'
  have he := hg i _ (List.getElem?_eq_getElem (by simpa using hi' : i < cs.length))
  simpa [List.get_eq_getElem] using he.symm

theorem parameter_at (ha : ℓ.Admits d) (slots : Warp.slots stride d)
    (names : (d.V.vars.map (·.name)).Nodup) (clean : d.body.all (fun gi => !Warp.writesParam gi.2))
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (adm : G.Admitted)
    (loads : LoadedPrefix G tape limit) (le : limit t ≤ (runs t).length) (lt : n < limit t)
    (line : d.body[((tape t).st n).pc]? = some (g,.ld .weak (.sp .param) k ds (.imm addr)))
    (onGuard : g.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (v : Valuation) :
    Results (valuation ℓ stride v) ((tape t).st n) ((tape t).st (n+1)) ds
      ((List.range ds.length).map fun j => some (parameter addr j k)) :=
  parameter_prefix (tape := tape) (t := t) ha slots names clean (List.prefix_refl _)
    hr.later hx adm (lt.trans_le le) (loads lt line) line onGuard v

end

/-! ## All external inputs to a control step on a serial response stream -/

section

variable {E Q K : Type} {ℓ : KLaunch} {d : KDecoded} {stride : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {s : Description Q} {name : String} {last : Q} {p : Program}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}
  {win : Nat → Nat → Fin 32} {r : Refinement Q K} {a b : Point K} {v : Stream}

theorem answers (h : Blocks s d ℓ name last)
    (ha : ℓ.Admits d) (slots : Warp.slots stride d)
    (names : (d.V.vars.map (·.name)).Nodup) (clean : d.body.all (fun gi => !Warp.writesParam gi.2))
    (pairs : ∀ {pc : Nat} {g : Guard Nat} {l h : Nat} {src}, d.body[pc]? = some (g,Instr.ld .weak (.sp .shared) 8 [l,h] src) → g = none)
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (adm : G.Admitted)
    (loads : LoadedPrefix G tape limit) (le : limit t ≤ (runs t).length)
    (returnAt : ∀ {j z g i}, j < (runs t).length → ((tape t).st (j+1)).fault = false →
      d.body[((tape t).st j).pc]? = some (g,i) → p.sites[((tape t).st j).pc]? = some z →
      z.active → g.eval ((ℓ.prog d).env t) ((tape t).st j) = some true →
      Reply ((ℓ.prog d).env t) (s.crew.memberAt (ℓ := ℓ) win t).inp ((tape t).st j) i ((tape t).st (j+1)))
    (R : Responses G tape (fun t => (s.crew.memberAt (ℓ := ℓ) win t).inp) r.word index)
    (hist : History G index t.1 v)
    (ctx : Valuation) (value : a.valuation = valuation ℓ stride ctx)
    (args : (r.change a.key b.key).inputs.parameters = parameter)
    (returns : ∀ {n x y}, (r.change a.key b.key).inputs.pair n = some (x,y) →
      let z := v.payload (a.index + n - 1)
      x.eval a.valuation = bits z 0 64 ∧ y.eval a.valuation = bits z 64 64) :
    r.Answers p (s.crew.memberAt (ℓ := ℓ) win t) (tape t) (untilLive (tape t) (limit t)) a b := by
  intro j xs z turn seg lt site active countN guard i line onGuard
  have live := untilLive.live (tape t) le
  have atJ := lt.trans_le live.1
  have lt' : j < limit t := by unfold untilLive at lt; split at lt <;> omega
  refine ⟨returnAt atJ (live.earlier lt).2 line site active onGuard,?_,?_⟩
  · rintro x ds k rfl
    rw [args,value]
    exact parameter_at ha slots names clean hr hx adm loads le lt' line onGuard ctx
  rintro l hi src x y rfl found
  obtain rfl := pairs line
  have pair := R.vector (t := t) hist loads le lt' line
  have eq := indexAt seg atJ r.word
  have words := returns found
  dsimp only at pair words
  rw [pair,eq,countN,words.1,words.2]
  rfl

end

end Lachesis.Flow.Barriers.Walk
