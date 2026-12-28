import Kernels.GemmFp4.LastRound

/-! # The initialization fence before the final cluster rendezvous -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {runs : Thread ℓ → List (StepOut Loc)}
  {w : Word} {t : Thread ℓ} {p : Spot} {c : Slot} {i : Nat} {e : E}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
  (limit : ∀ t, stop t ≤ (runs t).length)
include a h hr hx ad limit


theorem Window.past_site (le : i ≤ stop t) (slot : (tape t (wins ℓ t))[i]? = some c)
    (made : Made t (wins ℓ t) p) (lt : p < c.spot) :
    ∃ (j : Nat) (b : Slot), ∃ r s z, j < i ∧ (tape t (wins ℓ t))[j]? = some b ∧ b.op.isSome ∧ b.spot = p ∧
      (runs t)[j]? = some r ∧ r.fails = false ∧ Took Eₜ s (callAt t p (data s)) r z := by
  obtain ⟨b,mem,op,rfl⟩ := made
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have ji := (sorted_index (tape_sorted t _) hit slot).1.mp lt
  obtain ⟨r,s,z,row,ok,took⟩ := hx.passed h a hr ad (ji.trans_le le) (limit t) hit op
  exact ⟨_,_,_,_,_,ji,hit,op,rfl,row,ok,took⟩

theorem Window.fenced {f : Fence} (le : i ≤ stop t) (slot : (tape t (wins ℓ t))[i]? = some c)
    (made : Made t (wins ℓ t) p) (lt : p < c.spot) (ins : ∀ x, callAt t p x = .fence f) :
    ∃ (j : Nat) (b : Slot), ∃ g, j < i ∧ (tape t (wins ℓ t))[j]? = some b ∧ b.spot = p ∧
      X.ev g = .own t (t,j) 0 (.fence f) := by
  obtain ⟨j,b,r,s,z,ji,hit,_,spot,row,_,told,pick,step⟩ := hx.past_site a h hr ad limit le slot made lt
  rw [ins] at step
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  rw [← step.1] at row
  obtain ⟨g,ev⟩ := hx.done (ji.trans_le le)
    (show ownAt runs t j 0 0 = some (.fence f) by rw [ownAt,row]; rfl)
  exact ⟨_,_,_,ji,hit,spot,ev⟩

theorem Window.at_gate (le : i ≤ stop t) (slot : (tape t (wins ℓ t))[i]? = some c)
    (late : heading 146 < c.spot) :
    ∃ (j : Nat) (b : Slot), ∃ q x, j < i ∧ (tape t (wins ℓ t))[j]? = some b ∧ b.spot = heading 146 ∧
      X.ev q = .own t (t,j) 2 (.acc ⟨[(Eₜ).round 2],.read (.strong .acquire .cluster) (.wait (.reached (Eₜ).cluSize)) x⟩) := by
  obtain ⟨j,b,r,_,_,ji,hit,op,spot,row,ok,_⟩ := hx.past_site a h hr ad limit le slot (gated t _).2.2 late
  obtain ⟨s,z,cl,run⟩ := hx.at_round a h hr ad (ji.le.trans le) row hit op (by rw [spot]; exact le_rfl)
  rw [spot] at cl run
  change s.clu = 5 at cl
  change Took _ _ .cluWait _ _ at run
  obtain ⟨told,pick,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,step⟩ := step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  swap; · simp [StepOut.fails] at ok
  have recorded : ownAt runs t j 2 0 = some (.acc ⟨[(Eₜ).round (s.clu / 2)],
      .read (.strong .acquire .cluster) (.wait (.reached (Eₜ).cluSize)) (told.own 2)⟩) := by
    rw [ownAt,row]; rfl
  obtain ⟨q,ev⟩ := hx.done (ji.trans_le le) recorded
  rw [cl] at ev
  exact ⟨_,_,_,_,ji,hit,spot,ev⟩

theorem Window.planted
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (inj : Function.Injective name) (real : w.Real ℓ) (same : w.home / 2 = pair t)
    {q : E} {x : Val} (wait : X.ev q = .own t (t,i) 2 (.acc ⟨[(Eₜ).round 2],
      .read (.strong .acquire .cluster) (.wait (.reached (Eₜ).cluSize)) x⟩)) :
    ∃ e s k, Began stop name w.home w.line e ∧
      X.ev e = .own s (s,k) 0 (.acc ⟨w.fp,.fresh ⟨w.size,w.size_ok⟩⟩) ∧ X.BaseCause e q := by
  obtain ⟨s,home,made⟩ := seeder h real
  have pairs : pair s = pair t := by rw [← same,← home]; rfl
  obtain ⟨ar,o,y,m,le,⟨ca,hit,arr⟩,ea,obs⟩ := hx.round_seen a h hr ad named inj pairs wait
  obtain ⟨j,b,g,jm,slot,spot,hg⟩ := hx.fenced a h hr ad limit le hit (gated s _).1
    (by rw [arr]; earlier) (f := .restricted .mbarInit) (fun _ => rfl)
  have low : w.line < 120 := (by decide : ∀ x ∈ seeds0 ++ seeds5, x.1 < 120) _ (Word.seed real)
  obtain ⟨k,d,r,v,z,kj,at_,op,line,row,_,took⟩ := hx.past_site a h hr ad limit (jm.le.trans le) slot made (by rw [spot]; earlier)
  rw [Word.init_call real home] at took
  obtain ⟨count,eq,rfl⟩ := h.seeds_record (Word.seed real) ((Word.size_ok w).2.trans (by decide)) took
  obtain rfl : count = ⟨w.size,w.size_ok⟩ := Subtype.ext eq
  have record : ownAt runs s k 0 0 = some (.acc ⟨w.fp,.fresh ⟨w.size,w.size_ok⟩⟩) := by
    rw [ownAt,row,Word.fp,← home]; rfl
  obtain ⟨e,ev⟩ := hx.done ((kj.trans jm).trans_le le) record
  obtain ⟨k',n,equal,key,event⟩ := Prog.own_name named ev
  cases equal
  have zero : n = 0 := by cases n <;> simp [ownAt,row] at event ⊢
  subst n
  exact ⟨e,s,k,⟨s,k,d,home,(kj.trans jm).le.trans le,at_,op,line,key⟩,ev,
    Cluster.carried hx.events (h.clu_same pairs) ea wait obs ⟨_,_,_,_,_,ev⟩ hg
      (hx.events.order ev hg (.inl kj)) (hx.events.order hg ea (.inl jm))⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.planted
