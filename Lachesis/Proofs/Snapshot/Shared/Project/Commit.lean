import Proofs.Snapshot.Shared.Project.Flight

/-!
# Commit to a local or multicast list of completion words

Check addresses without guessing the returned barrier states. Every
unit is a singleton and preserves its position in the target list.
-/
namespace Lachesis.Project
open Flow

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L}
  {x : Nat} {m : Option Nat} {a : Src Nat} {cm : Option (Src Nat)}
  {words : List (List L)}

structure Committed (r : StepOut L) (words : List (List L)) : Prop where
  kind : r.own = [r.unit.map fun _ => .issue .commit]
  size : r.unit.length = words.length
  signal : ∀ ⦃j : Nat⦄ ⦃fp : List L⦄, words[j]? = some fp →
    ∃ w, r.unit[j]? = some [.signal fp (.mb 1 0) w]

def commitTarget (e : Env Nat L) (x : Nat) (p : Win × (Nat → Option Nat)) :=
  (p.2 x).bind (e.mbar p.1)

private def send (e : Env Nat L) (x : Nat) (p : (Win × (Nat → Option Nat)) × Val) :
    Option (List (Access L Nat .unit)) := do
  let ((w,f),v) := p
  pure [.signal (← e.mbar w (← f x)) (.mb 1 0) v]

private theorem signals {ds : List (Win × (Nat → Option Nat))} {ws : List Val}
    (placed : ds.mapM (commitTarget e x) = some words) (cnt : ws.length = ds.length) :
    ∃ us, (ds.zip ws).mapM (send e x) = some us ∧ us.length = words.length ∧
      ∀ ⦃j : Nat⦄ ⦃fp : List L⦄, words[j]? = some fp → ∃ w, us[j]? = some [.signal fp (.mb 1 0) w] := by
  induction ds generalizing words ws with
  | nil =>
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero cnt
    have : words.length = 0 := Warp.mapM_length placed
    obtain rfl := List.eq_nil_of_length_eq_zero this
    exact ⟨[],rfl,rfl,by simp⟩
  | cons p ds ih =>
    obtain ⟨w,f⟩ := p
    cases ws with
    | nil => simp at cnt
    | cons v ws =>
      rw [List.mapM_cons] at placed
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at placed
      obtain ⟨fp,atP,fps,rest,rfl⟩ := placed
      obtain ⟨u,ok,len,atU⟩ := ih rest (Nat.succ.inj cnt)
      have msg : send e x ((w,f),v) = some [.signal fp (.mb 1 0) v] := by
        obtain ⟨y,hy,hz⟩ := Option.bind_eq_some_iff.mp atP
        change f x = some y at hy
        change e.mbar w y = some fp at hz
        simp [send,hy,hz]
      refine ⟨[.signal fp (.mb 1 0) v]::u,by
        simp only [List.zip_cons_cons,List.mapM_cons,msg,ok,Option.bind_eq_bind,
          Option.bind_some,Option.pure_def],by simp [len],?_⟩
      intro j loc pos
      cases j with
      | zero =>
        obtain rfl : fp = loc := Option.some.inj pos
        exact ⟨v,rfl⟩
      | succ j => exact atU pos

theorem commit (addr : s.val e a = some x) (mask : cm.mapM (s.val e) = some m)
    (placed : (e.dests .cluster m).mapM (commitTarget e x) = some words) :
    Can e s (.commit a cm) ∧ ∀ r z, Took e s (.commit a cm) r z → Committed r words := by
  let ds := e.dests .cluster m
  have run (ws : List Val) :
      Instr.step e s (.commit a cm) ws =
        (do guard (ws.length = ds.length)
            let us ← (ds.zip ws).mapM (send e x)
            pure (⟨[us.map fun _ => .issue .commit],us⟩,s.adv)) := by
    simp only [Instr.step,addr,mask,Option.bind_eq_bind,Option.bind_some]
    rfl
  constructor
  · let ws := List.replicate ds.length (Val.num 0)
    have len : ws.length = ds.length := List.length_replicate
    obtain ⟨u,h,_⟩ := signals placed len
    refine ⟨ws,⟨[u.map fun _ => .issue .commit],u⟩,s.adv,?_⟩
    rw [run]
    change (ds.zip ws).mapM (send e x) = some u at h
    simp [guard,len,h]
  rintro r z ⟨ws,h⟩
  rw [run] at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,len,u,ok,rfl,rfl⟩ := h
  obtain ⟨v,act,sz,sig⟩ := signals placed len
  cases Option.some.inj (act.symm.trans ok)
  exact ⟨rfl,sz,sig⟩

end Lachesis.Project
