import Kernels.SparseAttention.BankUpper
import Kernels.SparseAttention.HangHouse

/-! # The handle belongs to warp two

The grant writes its four-byte handle. The following warp rendezvous
must have returned before any read of the handle. After the load
the remaining tree does not name those four bytes again. -/

namespace Lachesis.SparseAttention.Grant.Handle
open Front Progress

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m n c o i j : Nat} {r : Rec} {q last : Tree} {b : Bool} {a : Action}
    {next : Told → Pick → Tree} {rs : List Rec} {ts : List (Option Tree.Item)}

def range (o : Nat) := 229648 ≤ o ∧ o < 229652

def awaited (t : Thread k) (v : Val) : Ev Loc :=
  .acc ⟨[.meet t.1 (wp t) full 3],.read (.strong .acquire .cta) (.wait (.reached 32)) v⟩

def mark (t : Thread k) (r : Rec) := ∃ v, (r.own[1]?).bind (·[0]?) = some (awaited t v)

def form (t : Thread k) (armed : Prop) (r : Rec) :=
  wp t = 2 ∧ ((∃ u p, r = grantRecord t u p) ∨
    (armed ∧ ∃ y, r = ⟨[[.acc ⟨handle t.1,.read .weak .ret y⟩]],[]⟩))

inductive Scoped (H : History k d) (t : Thread k) : Nat → Bool → Tree → Prop
  | sealed {q : Tree} {m : Nat} (clear : Bank.Checks False H.runs t q) : Scoped H t m false q
  | step {a : Action} {next : Told → Pick → Tree} {m : Nat} {b b' : Bool}
      (safe : ∀ u p r, a.effect m u p r → ∀ c o, range o → Bank.Touch r (sm c o) → form t b r)
      (record : b' = true → ∀ x : Tree.Item, x.AtNode m a x.recd → x.Good → mark t x.recd)
      (tail : ∀ u p, Scoped H t (m+a.meets) b' (next u p)) :
      Scoped H t m b (.ask a next)

theorem Scoped.after (g : Scoped H t m b q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last) :
    ∃ b', Scoped H t n b' last ∧ (b' = true → b = true ∨ ∃ r ∈ rs, mark t r) := by
  induction path generalizing b with
  | nil => exact ⟨_,g,fun h => .inl h⟩
  | skip no _ _ => cases no
  | @does m q r tag m' q' rs ts n last step path ih =>
    cases tag with
    | none =>
      obtain ⟨_,rfl,rfl⟩ := step
      obtain ⟨_,h,f⟩ := ih g
      exact ⟨_,h,fun x => (f x).imp_right fun ⟨_,hr,a⟩ => ⟨_,.tail _ hr,a⟩⟩
    | some x =>
      obtain ⟨_,_,rfl,node,good,rfl,rfl⟩ := step
      obtain rfl := node.2.2.1.symm
      cases g with
      | sealed clear =>
        cases clear with
        | step _ tail => exact ⟨_,.sealed ((tail _ _).suffix path),by nofun⟩
      | step _ found tail =>
        obtain ⟨_,g,f⟩ := ih (tail _ _)
        refine ⟨_,g,fun on => .inr ?_⟩
        rcases f on with armed|⟨_,hr,h⟩
        · exact ⟨_,.head _,found armed x node good⟩
        · exact ⟨_,.tail _ hr,h⟩

theorem Scoped.leaf {x : Tree.Item} (g : Scoped H t m b (.ask a next))
    (node : x.AtNode m a r) (ho : range o) (hit : Bank.Touch r (sm c o)) : form t b r := by
  cases g with
  | sealed clear =>
    cases clear with
    | step site _ =>
      exact ((site _ _ _ _ node.2.2.2).1.no_handle ho hit).elim
  | step safe _ _ => exact safe _ _ _ node.2.2.2 _ _ ho hit

private theorem shfl {pc arg y : Nat} (rest : Scoped H t (m+1) false q) :
    Scoped H t m false (Tree.shfl t pc arg y q) := by
  refine Scoped.step (b' := false) ?_ (by nofun) (fun _ _ => rest)
  rintro u v _ rfl a j _ hit
  unfold Tree.meetRecord at hit
  split at hit
  · split at hit <;> simp [Bank.Touch,Tree.met,StepOut.fail,sm] at hit
  · simp [Bank.Touch,sm] at hit

private theorem opened (more : Scoped H t 4 true q) :
    Scoped H t 3 false (Tree.barWarp t 119 q) := by
  refine .step ?_ ?_ (fun _ _ => more)
  · rintro u v _ rfl a j _ hit
    unfold Tree.meetRecord at hit
    split at hit <;> simp [Bank.Touch,Tree.met,sm] at hit
  · intro _ x node good
    have eq : x.recd = Tree.meetRecord t 3 119 0 true true [] true x.told := node.2.2.2
    have ok := good.1
    rw [eq] at ok
    exact ⟨x.told.own 1,by rw [eq];exact Tree.meetRecord_wait (Tree.meetRecord_ok ok).1⟩

private theorem reserve (hw : wp t = 2) (clean : Bank.Checks False H.runs t q) :
    Scoped H t 2 false (Tree.reserve t q) := by
  refine Scoped.step (b' := false) ?_ (by nofun) (fun _ _ => opened ?_)
  · rintro u v _ ⟨rfl,_⟩ a j _ hit
    unfold Tree.meetRecord at hit ⊢
    split at hit
    · refine ⟨hw,.inl ⟨u,v,?_⟩⟩
      rw [ite_eq_left (by assumption)]; rfl
    · simp [Bank.Touch,sm] at hit
  refine Scoped.step (b' := false) ?_ (by nofun) (fun _ _ => .sealed ?_)
  · rintro u v _ rfl _ _ _ _
    exact ⟨hw,.inr ⟨rfl,_,rfl⟩⟩
  · exact Bank.Checks.meeting (by intro u p;split <;> simp [Bank.Stages,Bank.Safe,sm])
      fun _ _ => clean

private theorem publish {pc : Nat} {ws : List (Nat × MbCount)}
    (ok : ∀ w ∈ ws, Bank.Word w.1) (more : Bank.Checks False H.runs t q) :
    Bank.Checks False H.runs t (Tree.publish t pc ws q) := by
  apply Bank.Checks.elect
  split
  · induction ws with
    | nil => exact Bank.Checks.fence more
    | cons w ws ih =>
      exact Bank.Checks.record (fun _ => .fresh (w := w) (ok w (.head _)))
        (ih (fun _ h => ok _ (.tail _ h)))
  · exact more

theorem program (H : History k d) (t : Thread k) :
    Scoped H t 0 false (Tree.program t (tasks k H.runs t.1)) := by
  have clean := Bank.Checks.bar (pc := 125) (b := .start)
    (Bank.Checks.work (boot := False) (t := t) H.setup (H.setup.tasks_jobs H.issued.2.2 t.1))
  refine shfl (shfl ?_)
  unfold Tree.prepare
  split
  · exact reserve (by assumption) clean
  split
  · exact .sealed (publish (by unfold Bank.Word;decide) clean)
  split
  · exact .sealed (publish (by unfold Bank.Word;decide) clean)
  · exact .sealed clean

theorem at_handle (hr : (H.runs t)[i]? = some r) (past : H.Past t i)
    (ho : range o) (hit : Bank.Touch r (sm c o)) :
    form t (∃ y ∈ (H.runs t).take i, mark t y) r := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,_,path,node⟩ := script.locate past hr
    (by rintro rfl; simp [Bank.Touch] at hit)
  obtain ⟨_,g,f⟩ := (program H t).after path
  obtain ⟨hw,x|⟨on,y⟩⟩ := g.leaf node ho hit
  · exact ⟨hw,.inl x⟩
  · exact ⟨hw,.inr ⟨(f on).resolve_left (by decide),y⟩⟩

end Lachesis.SparseAttention.Grant.Handle
#print axioms Lachesis.SparseAttention.Grant.Handle.at_handle
