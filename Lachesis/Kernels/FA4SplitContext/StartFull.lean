import Kernels.FA4SplitContext.StartProgress

/-! # A lane past setup has performed both synchronizations -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}

variable {σ : Stall c S p f a} {b : σ.E} {y : Ev Location} {o : Access Location Empty .thread}
variable {Q : SetupPath σ.H t z}

private theorem no_exit (s : Site t x) :
    ¬x.shape m ⟨[[.exit]],[]⟩ := by
  intro shape
  cases s with
  | sync =>
    obtain ⟨_,_,_,_,eq|⟨eq,_⟩|⟨eq,_⟩⟩ := shape <;>
      simp [syncEvs,StepOut.fail] at eq
  | cta =>
    obtain ⟨_,_,_,_,eq|⟨eq,_⟩⟩ := shape <;>
      simp [syncEvs,StepOut.fail] at eq
  | twin => obtain ⟨_,_,eq⟩ := shape; cases eq
  | load => obtain ⟨_,eq⟩ := shape; cases eq
  | first | init | fence | cut => cases shape

theorem beyond (ht : t.1.val=1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y)
    (later : Q.pre.length < i) : Q.done = startup c f t (t.2.2.val/32) := by
  have post : Q.post ≠ [] := by
    obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
    obtain ⟨q,j,eq,_,raw⟩ := Prog.own_name hn ev
    obtain rfl : i=q := (Prod.mk.inj eq).2
    change ownAt σ.H.runs _ _ _ _ = _ at raw
    obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp raw
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    intro empty
    rw [Q.steps_eq,empty,List.append_nil] at lt
    omega
  have large := W15.past σ.frame Q ht (K:=setupTable (t.2.2.val/32)) trivial
    ⟨[cutoff],rfl⟩ (setup_script σ.H ht _) (setupPaths σ.H) post
    (fun _ hr => W15.stage_before wait.1 ev later hr)
  obtain ⟨_,_,hx,_⟩ := Q.cut post
  have small := (List.getElem?_eq_some_iff.mp hx).1
  simp only [List.length_append,List.length_cons,List.length_nil] at small
  have eq : Q.done.length = (startup c f t (t.2.2.val/32)).length := by omega
  have h := congrArg (List.take Q.done.length) Q.script_eq
  rw [List.take_append_of_le_length le_rfl,List.take_length,eq,
    List.take_append_of_le_length le_rfl,List.take_length] at h
  exact h.symm

theorem past_exit (Q : SetupPath σ.H t z) {e : σ.H.E}
    (ev : σ.H.X.ev e = .own t (t,i) k .exit) : Q.pre.length < i := by
  obtain ⟨q,eq,hr,_⟩ := σ.H.exit_pos ev
  obtain rfl : i=q := (Prod.mk.inj eq).2
  by_contra! small
  obtain ⟨x,m,_,mem,sh⟩ := Prepare.mark Q hr (by simp) small
  exact no_exit (site mem) sh

theorem ready (rnd : σ.Round 1) : ∀ n, ¬Missing σ.H n := by
  classical
  by_contra! missing
  apply Nat.find_spec missing
  intro t ht
  obtain ⟨_,⟨Q⟩⟩ := setupPath σ.H ht
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · obtain ⟨q,k,e,ev⟩ := fin
    have pres := (σ.H.exit_last ev).1
    obtain ⟨i,rfl,_⟩ := σ.H.exit_pos ev
    have done := setupDone σ.frame Q ht ev (past_exit Q ev)
    intro j x hx one
    exact completed (n:=Nat.find missing) ht Q done (fun _ _ _ {_ _} h => pres h) hx one
  obtain ⟨i,k,j,y,ev,_⟩ := W15.wait_pos wait
  rcases lt_or_ge Q.pre.length i with lt|le
  · intro j x hx one
    exact completed (n:=Nat.find missing) ht Q (beyond ht wait ev lt)
      (fun _ prior _ => σ.before wait.1 ev (.inl (prior.trans lt))) hx one
  obtain ⟨m,arrived,no⟩ := waiting rnd ht wait ev le
  intro j x hx one
  exact arrived.lower (Nat.find_min' missing no) hx one

theorem after (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y) (Q : SetupPath σ.H t z) :
    Q.pre.length < i := by
  by_contra! le
  obtain ⟨_,_,no⟩ := waiting rnd ht wait ev le
  exact ready rnd _ no

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.ready
