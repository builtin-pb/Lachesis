import Kernels.FA4SplitContext.PrepareOpen
import Kernels.FA4SplitContext.PrepareRun

/-! # The barrier after unrestricted loads still occupies meeting ten

All earlier replies after the argument setup may be arbitrary. Thus a
visible disagreement can only be at barrier 88, and no later record
could contribute a second offer to that very meeting. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}
  {es : List (Entry (Option Nat × Loc))}

def Recognized (H : History c S p f a) (t : S.Thread) (m : Nat)
    (x : Entry (Option Nat × Loc)) : Prop :=
  ((∀ ⦃i : Nat⦄ ⦃r⦄, (H.runs t)[i]? = some r → x.shape m r → H.Visible t i r → x.reply r) ∧
    ∀ r, x.shape m r → ∀ o ins, Ev.meet (place 10) o ins ∉ r.own.flatten) ∨
    m = 10 ∧ x = barrier (S.prog.env t) 88

def Ready (H : History c S p f a) (t : S.Thread) (m : Nat)
    (es : List (Entry (Option Nat × Loc))) : Prop :=
  ∀ ⦃j x⦄, es[j]? = some x → Recognized H t (m + meetings (es.take j)) x

theorem Ready.step (hx : Recognized H t m x) (tail : Ready H t (m+x.meets) es) :
    Ready H t m (x::es) := by
  rintro (_|j) y h
  · cases Option.some.inj h; exact hx
  simpa [meetings,Nat.add_assoc] using tail (j:=j) (x:=y) h

theorem Ready.nil : Ready H t m [] := by intro j x; simp

theorem Recognized.prior (F : Frame H) (ht : t.1.val = 0)
    (small : m ≤ 2) (R : Role H t m x) : Recognized H t m x := by
  have ready := (early H).mono small
  refine .inl ⟨fun _ _ => R.answer ht F ready (selected F ready),?_⟩
  intro r shape o ins hit
  have := (R.identify ht shape hit).1
  omega

theorem Ready.args (F : Frame H) (ht : t.1.val = 0) (A : Script H t 0 m es)
    {ys} (tail : Ready H t 0 ys) : Ready H t m (es ++ ys) := by
  have low : m ≤ 2 := by have := A.count; omega
  induction A with
  | nil => exact tail
  | step role rest ih =>
    have := rest.count
    exact .step (.prior F ht low role) (ih (by omega))

theorem Ready.plain (keep : ∀ r, x.shape m r → ∀ o ins, Ev.meet (place 10) o ins ∉ r.own.flatten)
    (silent : x.meets = 0) (yes : ∀ r, x.reply r) (tail : Ready H t m es) :
    Ready H t m (x::es) := by
  apply Ready.step (.inl ⟨fun _ _ _ _ _ => yes _,keep⟩)
  rwa [silent,Nat.add_zero]

private theorem Ready.write {pc v fp} (tail : Ready H t m es) :
    Ready H t m (Prepare.write pc fp v :: es) := by
  refine .plain ?_ rfl (fun _ => trivial) tail
  rintro _ rfl; simp

private theorem Ready.read {pc fp} (tail : Ready H t m es) :
    Ready H t m (unknown pc fp :: es) := by
  refine .plain ?_ rfl (fun _ => trivial) tail
  rintro _ ⟨_,rfl⟩; simp

private theorem Ready.store {pc fp} (tail : Ready H t m es) :
    Ready H t m (anyStore pc fp :: es) := by
  refine .plain ?_ rfl (fun _ => trivial) tail
  rintro _ ⟨_,rfl⟩; simp

private theorem Ready.shuffle {pc} (ht : t.1.val = 0) (ne : m ≠ 10) (tail : Ready H t (m+1) es) :
    Ready H t m (sending (S.prog.env t) pc :: es) := by
  refine .step (.inl ⟨fun _ _ _ _ _ => trivial,?_⟩) tail
  rintro _ ⟨v,s,u,hs,hm,h⟩ o ins hit
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,hs,hm,meeting H ht,lane H ht,place] at hit <;>
    exact ne hit.1.symm

private theorem Ready.loose (H : History c S p f a) (ht : t.1.val = 0) :
    Ready H t 5 (Prepare.loose (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
  have out : Ready H t 11 [last] := by
    refine .plain ?_ rfl (fun _ => trivial) .nil
    rintro _ rfl; simp
  have done : Ready H t 10 (effects (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
    unfold effects
    refine .step (.inr ⟨rfl,rfl⟩) (.read ?_)
    split
    · exact .store (.store out)
    · exact out
  refine .shuffle ht (by decide) (.shuffle ht (by decide) (.shuffle ht (by decide)
    (.shuffle ht (by decide) (.shuffle ht (by decide) ?_))))
  unfold modified
  split
  · rw [List.singleton_append]
    refine .plain ?_ rfl (fun _ => trivial) done
    rintro _ ⟨_,_,rfl⟩; simp
  · exact done

set_option maxHeartbeats 1200000 in
theorem ready (F : Frame H) (ht : t.1.val = 0) : Ready H t 0 (openTrace t c p) := by
  have key : Ready H t 4 (freeK (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
    unfold freeK request
    split
    · rw [List.singleton_append]
      exact .read (.shuffle ht (by decide) (.loose H ht))
    · exact .shuffle ht (by decide) (.loose H ht)
  have q : Ready H t 3 (freeQ (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
    unfold freeQ request
    split
    · rw [List.singleton_append]
      exact .read (.shuffle ht (by decide) key)
    · exact .shuffle ht (by decide) key
  unfold openTrace
  refine Ready.args F ht (planArgs H ht) ?_
  unfold throughIndex
  refine .step (.prior F ht (by decide) (.shfl rfl)) (.plain ?_ rfl (fun _ => trivial)
    (.step (.prior F ht (by change 1 ≤ 2; decide) (.shfl rfl)) ?_))
  · rintro _ ⟨_,rfl⟩; simp
  unfold zeros
  split
  · exact .write (.step (.prior F ht le_rfl (.bar rfl rfl)) (.write q))
  · exact .step (.prior F ht le_rfl (.bar rfl rfl)) q

end Lachesis.FA4SplitContext.Prepare
