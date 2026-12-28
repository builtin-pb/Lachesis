import Kernels.FA4Backward.Main.PortProtocol

/-! # Reading the traffic of one performed instruction

Retain the script ordinal, the actual record and the issuing
instruction. A footprint in a secondary stage or a remote unit
of the instruction is as much a visit as one in stage zero. -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {H : History S} {e : H.E} {l : Place} {i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

def Fits (P : Place → Prop) (r : Record) :=
  (∀ s ∈ r.own, ∀ y ∈ s, ∀ l ∈ y.fp, P l) ∧
  (∀ s ∈ r.unit, ∀ y ∈ s, ∀ l ∈ y.fp, P l)

theorem visit [one : (I).Lone l] (hi : H.X.In e l) (atI : AtIssue H t i e)
    (hr : (H.runs t)[i]? = some r) {P : Place → Prop} (ok : Fits P r) : P l := by
  rcases atI.raw hr with ⟨k,j,x,hit,he⟩|⟨o,u,j,x,b,op,_,_,hit,he,_⟩
  · obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
    rw [In,fp_own he] at hi
    exact ok.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ (one.mem.mp hi)
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
  rw [In,fp_unit he] at hi
  exact ok.2 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ (one.mem.mp hi)

def aux (l : Place) : Prop :=
  match l.2 with
  | .cell .. => False
  | .byte _ (some (_,none)) o => o < 1024
  | _ => True

variable {P : Place → Prop}

theorem observe [one : (I).Lone l]
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ni : ¬H.X.IsInit e) (hi : H.X.In e l) (target : ¬ aux l)
    (which : (H.X.ctaOf e).1 = 1) :
    ∃ t, Active D t ∧ ∃ i a m rec, (actions D t)[i]? = some a ∧
      (H.runs t)[pos t i]? = some rec ∧ shape t a m rec ∧ AtIssue H t (pos t i) e := by
  obtain ⟨t,h,i,r,pres,hr,ev⟩ := Port.source ni which D
  rcases (emb t h).observed hr pres with silent|⟨j,a,m,entry,rfl,form,_⟩
  · exfalso
    apply target
    apply visit hi ev hr
    rcases silent with rfl | ⟨hu,st,hs,formed⟩
    · simp [Fits]
    refine ⟨?_,by simp [hu]⟩
    intro ys hy x hx
    rw [hs] at hy
    obtain rfl := List.mem_singleton.mp hy
    obtain ⟨v,_,o,w,val,rfl⟩ := formed x hx
    intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    trivial
  exact ⟨t,h,j,a,m,r,entry,hr,form,ev⟩

theorem Fits.lift {Q : Place → Prop} (h : Fits P r) (all : ∀ l, P l → Q l) : Fits Q r :=
  ⟨fun s hs y hy l hl => all l (h.1 s hs y hy l hl),
    fun s hs y hy l hl => all l (h.2 s hs y hy l hl)⟩

theorem meeting (t : S.Thread) (m : Nat) : aux ((S.prog.env t).meet full m) := by
  rw [shuffle_slot]; trivial

theorem meet_place (t : S.Thread) (m : Nat) :
    ∀ a b, (a,b) = (S.prog.env t).meet full m → aux (a,b) := by
  intro a b eq
  rw [eq]
  exact meeting t m

theorem synced {ord test : Bool} {rest : List (List (Ev Place))}
    (h : ∀ st ∈ rest, ∀ e ∈ st, ∀ l ∈ e.fp, aux l) :
    Fits aux (sync t m pc x ord u rest test) := by
  unfold sync
  dsimp only
  split
  · refine ⟨?_,by simp⟩
    intro st hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [Ev.fp,meetEv] <;> exact meet_place t m
    exact h st hs
  simp [Fits,meetEv,Ev.fp]
  exact meet_place t m

theorem shuffled {lane : Fin 32} : Fits aux (shuffleRecord t m pc x lane u) := by
  unfold shuffleRecord
  dsimp only
  split
  · split <;> simp [Fits,StepOut.fail,syncEvs,meetEv,Ev.fp] <;> exact meet_place t m
  simp [Fits,StepOut.fail,meetEv,Ev.fp]
  exact meet_place t m

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.observe
