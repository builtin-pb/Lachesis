import Kernels.FA4SplitContext.W15Path
import Kernels.FA4SplitContext.CombinePoint

/-! # Checking a warp script with data-bearing meetings

A tensor instruction issues a unit before the warp meeting and
returns data in addition to the offers. Its proof may therefore need
the exact script index at the end of the checked prefix. Ordinary
meetings and loads reuse the scheduler warp's rules.
-/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : W15.Table} {n m j : Nat} {z : State}
  {xs es ys : List (Entry Location)} {x : Entry Location}
  {P : Combine.Path H t xs z n}

def Replies (H : History c S p f a) := (∀ t, H.Present t) ∨ ¬H.X.Failed

structure Rule (P : Combine.Path H t xs z n) (K : W15.Table)
    (m j : Nat) (x : Entry Location) : Prop where
  predict : ∀ r, x.shape m r → ∀ l o ins,
    Ev.meet ((S.prog.env t).meet full l) o ins ∈ r.own.flatten →
      l = m ∧ o = ⟨K.site m,K.value m (S.prog.env t).lane⟩
  answer : Frame H → Replies H → t.1.val = 1 →
    P.done.length = j → xs[j]? = some x →
    ∀ r : Record, (H.runs t)[P.pre.length]? = some r → x.shape m r → H.Visible t P.pre.length r →
    (∀ (k : Nat) (ins : Offers), (r.own[k]?).bind (·[0]?) = some
      (Ev.meet ((S.prog.env t).meet full m) ⟨K.site m,K.value m (S.prog.env t).lane⟩ ins) →
        Combine.Selected H t m (K.site m) (K.value m)) →
    x.reply r

theorem Rule.plain
    (quiet : ∀ r, x.shape m r → ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten)
    (value : ∀ ⦃i r⦄, Combine.Point P i j → (H.runs t)[i]? = some r → x.shape m r →
      H.Visible t i r → x.reply r) : Rule P K m j x where
  predict r sh _ _ _ h := (quiet r sh _ _ _ h).elim
  answer _ _ _ eq _ _ hr sh vis _ := value (.inr ⟨eq.symm,rfl⟩) hr sh vis

theorem Rule.role (ok : K.accepts xs) (role : W15.Role H t K m x) :
    Rule P K m j x where
  predict _ sh _ _ _ h := role.predict sh h
  answer F _ ht eq hx r hr sh vis sel := by
    cases role with
    | plain _ _ get => exact get hr sh vis
    | pinned _ _ get => exact get P ok (by rw [eq]; exact hx) _ hr sh vis
    | speaks _ report =>
      obtain ⟨rep,ans⟩ := report r sh
      rw [ans]
      obtain ⟨ins,first,_⟩ := rep
      exact W15.reply F ht (sel 0 ins first) hr (report r sh).1 vis

def Guide (P : Combine.Path H t xs z n) (K : W15.Table)
    (m j : Nat) (es : List (Entry Location)) :=
  ∀ ⦃d : Nat⦄ ⦃x⦄, es[d]? = some x → Rule P K (m + meetings (es.take d)) (j+d) x

theorem Guide.nil : Guide P K m j [] := by
  intro d x h
  simp at h

theorem Guide.step (head : Rule P K m j x) (tail : Guide P K (m+x.meets) (j+1) es) :
    Guide P K m j (x::es) := by
  rintro (_|d) y get
  · cases Option.some.inj get
    exact head
  simpa [meetings,Nat.add_assoc,Nat.add_comm 1] using tail (d:=d) get

theorem Guide.append (left : Guide P K m j es)
    (right : Guide P K (m+meetings es) (j+es.length) ys) :
    Guide P K m j (es ++ ys) := by
  intro d y get
  rcases lt_or_ge d es.length with lt|ge
  · rw [List.getElem?_append_left lt] at get
    rw [List.take_append_of_le_length lt.le]
    exact left get
  rw [List.getElem?_append_right ge] at get
  rw [List.take_append,List.take_of_length_le ge]
  simpa [meetings,Nat.add_assoc,Nat.add_sub_of_le ge] using right get

theorem Guide.of_script {stop : Nat} (ok : K.accepts xs)
    (A : W15.Script H t K stop m es) : Guide P K m j es :=
  fun _ _ get => Rule.role ok (A.locate get)

end Lachesis.FA4SplitContext.Prepare
