import Proofs.FA4Clc.Output.Route
import Proofs.FA4.Output.Log

/-! # The log-sum-exp word at its global address -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n i k h a v : Nat} {t : Thread ℓ}
  {s r : FA4.Out.Row} {H : TileRun w f tape G} {R : AtRow w b.tile i h a} {u : Thread ℓ}

theorem TileRun.endpoints (H : TileRun w f tape G) : FA4.Out.Endpoints G := by
  refine ⟨H.matrix.admitted,fun k a => ?_,H.unique⟩
  rw [H.matrix.events.space]
  rfl

namespace Tail

open FA4.Out.Log (value)
open FA4.Out.Softmax (single)
open FA4.Out.Normalize (nonzero)
open FA4 (arg lseAt)
open Flow.Barriers.Walk

private def scale : Origin := .source 0 (.reg 5840)
private def log (D : Route) (g : Nat) := value (D.word g false) (D.word g true) scale
private def last (D : Route) := D.code.length-1

private def links (D : Route) (g : Nat) :=
  let k := last D
  let bs := D.inputs
  Origin.stored D.code bs k 0 4 (log D g) &&
    match D.code[k]?, bs[k]? with
    | some (none,.st .weak (.sp .global) 4 a [_]), some b =>
      (List.range' 256 128).all fun t =>
        let h := seed t
        decide (Origin.formula h scale = some (param 9)) &&
          decide (Origin.operand h b k a = some ((FA4.Cut.lseTerm g (t%128)).bind replace))
    | _, _ => false

private theorem parse {g t : Nat} (ht : t/128 = 2) (D : Route) (chk : links D g) :
    let k := last D
    Origin.stored D.code D.inputs k 0 4 (log D g) ∧
    ∃ a s b, D.code[k]? = some (none,.st .weak (.sp .global) 4 a [s]) ∧
      D.inputs[k]? = some b ∧ Origin.formula (seed t) scale = some (param 9) ∧
      Origin.operand (seed t) b k a = some ((FA4.Cut.lseTerm g (t%128)).bind replace) := by
  simp only [links,Bool.and_eq_true] at chk
  refine ⟨chk.1,?_⟩
  replace chk := chk.2
  split at chk
  · rename_i a s b la lb
    have ok := List.all_eq_true.mp chk t (by simp; omega)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨a,s,b,la,lb,ok⟩
  exact (Bool.false_ne_true chk).elim

private theorem log_graph (hd : decodeKernelText text = .ok d) {g : Nat}
    (hg : g < 2) (z : Bool) : links (route d g z) g := by
  exact halves hd hg z (fun d g z => links (route d g z) g) (by native_decide)

theorem Path.lse (P : Path f (tape u) b n) (A : Tail H b u R s) {ls : List Loc}
    (bytes : bytesAt ℓ (lseAt ℓ i h a) 4 = some ls) :
    ∃ z < 2^32, (∀ v, Ends G ls v ↔ v = z) ∧
      ∃ g y w, Float.Holds .lg2 true [s.sum] g ∧
        (single .fma).gives [arg ℓ 9 0 4,s.m,g] y ∧
        (single .mul).gives [y,0x3f317218] w ∧
        z = if nonzero.apply [s.sum,0] = 0 then 0xff800000 else w := by
  obtain ⟨store,addr,src,bank,line,tab,factor,operand⟩ :=
    parse A.lane.group _ (log_graph H.decode b.hg (zero ℓ))
  have heap : Tiles.HeapOnly d := (Out.storage_eq H.decode H.contract.cluster H.contract.smem).2
  obtain ⟨r,v,hr,hw⟩ :=
    FA4.Out.Log.scalar heap.address bytes P.segment P.holds line tab operand (address A)
  apply FA4.Out.Log.output H.matrix.events H.endpoints bytes P.segment store hr hw
    (P.word A false) (P.word A true)
  intro q hq
  have eq := hq.fits P.holds
  rw [factor,fits_term,cut,Work.argument] at eq
  exact eq.symm

#print axioms Path.lse

end Tail
end Lachesis.FA4Clc.Proof
