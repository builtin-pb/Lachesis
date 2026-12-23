import Proofs.Snapshot.Shared.Project.Passage

/-!
# Carry the result of a sparse calculation through a region

Only the instructions on the data slice have to be total. Between them
check a control-flow and frame condition. The intermediate instructions
may communicate, and may have no step. All records they issue remain
in the trace.
-/

namespace Lachesis.Project

open Flow

namespace Relay

def localArg : Src Nat → Bool
  | .shared _ => false
  | _ => true

def compute (xs : Fields) : Flow.Line → Option Fields
  | (none,.alu o d args) => do
    guard (args.all localArg)
    let (_,b) ← silent id 0 0 (initial xs) (.alu o d args)
    retain b (d :: xs.map Prod.fst)
  | _ => none

/-- A sorted list of selected PCs. Only the live outputs need a
name at the end of the region. -/
def check (code : List Flow.Line) (stop : Nat) (outs : List Nat) :
    List Nat → Nat → Fields → Option Fields
  | [], a, xs => do
    guard (intact a stop (xs.map Prod.fst) code)
    retain (initial xs) outs
  | p::ps, a, xs => do
    guard (intact a p (xs.map Prod.fst) code)
    let ys ← compute xs (← code[p]?)
    check code stop outs ps (p+1) ys

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {i j p a b : Nat} {xs ys : Fields} {ρ : Valuation}

theorem carry (x : Trace e rs)
    (ok : intact a b (xs.map Prod.fst) e.code)
    (atI : i ≤ rs.length → (x.st i).pc = a ∧ FitsFields ρ xs (x.st i)) :
    ∃ j, x.Passage i j a b ∧ (j ≤ rs.length → FitsFields ρ xs (x.st j)) := by
  have le := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨j,range,frame⟩ := x.cross ok
    (fun hi => by rw [(atI hi).1]; exact ⟨le_rfl,le⟩)
  refine ⟨j,range,fun hj d t h => ?_⟩
  rw [frame hj d (List.mem_map.mpr ⟨_,h,rfl⟩)]
  exact (atI (range.le.trans hj)).2 _ _ h

theorem next (x : Trace e rs) (start : x.st 0 = e.start)
    {l : Flow.Line} (site : e.code[p]? = some l)
    (go : compute xs l = some ys)
    (atJ : j ≤ rs.length → (x.st j).pc = p ∧ FitsFields ρ xs (x.st j)) :
    x.Passage j (j+1) p (p+1) ∧
      (j+1 ≤ rs.length → (x.st (j+1)).pc = p+1 ∧ FitsFields ρ ys (x.st (j+1))) := by
  obtain ⟨g,o⟩ := l
  cases g <;> try contradiction
  cases o <;> try contradiction
  case alu op d args =>
    simp only [compute,Option.bind_eq_bind,Option.bind_eq_some_iff,silent,Option.pure_def,
      Option.some.injEq] at go
    obtain ⟨_,argsOk,_,⟨_,ar,vs,readEq,rfl⟩,save⟩ := go
    suffices h : j+1 ≤ rs.length →
        (x.st (j+1)).pc = p+1 ∧ FitsFields ρ ys (x.st (j+1)) from
      ⟨.single (fun hj => (atJ hj).1) (fun hj => (h hj).1),h⟩
    intro hj
    obtain ⟨hp,hx⟩ := atJ (by omega)
    rw [← hp] at site
    have localOnly := (Option.guard_eq_some' _).mp argsOk
    have reads : args.mapM (read id e.window (initial xs)) = args.mapM (read id 0 (initial xs)) := by
      apply Warp.mapM_congr'
      intro arg use
      have ha := List.all_eq_true.mp localOnly arg use
      cases arg <;> first | rfl | contradiction
    have he : silent id e.window (x.st j).pc (initial xs) (.alu op d args) =
        some (p+1,(initial xs).insert d (Flow.compute id op vs)) := by
      simp only [silent,reads,ar,readEq,hp,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    have hf := x.unfaulted start (by omega) site rfl
    obtain ⟨can,after⟩ := silent_ok (ρ := ρ) (fun _ => rfl) hx.holds he
    have ready : Ready e (x.st j) := Can.valid site rfl hf can
    have used := ready.valid (x.step (List.getElem?_eq_getElem (show j < rs.length from hj)))
    obtain ⟨_,pc,_,holds⟩ := after _ _ (took site rfl hf used)
    exact ⟨pc,retain_ok holds save⟩

theorem run (x : Trace e rs) (start : x.st 0 = e.start)
    {ps out : List Nat} (ok : check e.code b out ps a xs = some ys)
    (atI : i ≤ rs.length → (x.st i).pc = a ∧ FitsFields ρ xs (x.st i)) :
    ∃ j, x.Passage i j a b ∧ (j ≤ rs.length → FitsFields ρ ys (x.st j)) := by
  induction ps generalizing i a xs with
  | nil =>
    simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,test,save⟩ := ok
    obtain ⟨j,range,fields⟩ := carry x ((Option.guard_eq_some' _).mp test) atI
    exact ⟨j,range,fun hj => retain_ok (fields hj).holds save⟩
  | cons p ps ih =>
    simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,test,l,site,mid,go,rest⟩ := ok
    obtain ⟨j,range,fields⟩ := carry x ((Option.guard_eq_some' _).mp test) atI
    obtain ⟨step,done⟩ := next x start site go (fun le => ⟨range.endAt le,fields le⟩)
    obtain ⟨k,suffix,final⟩ := ih rest done
    exact ⟨k,(range.join step).join suffix,final⟩

end Relay
end Lachesis.Project
