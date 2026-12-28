import Kernels.FA4SplitContext.PrepareReply

/-! # The ordinal of each full-mask rendezvous in every lane

Only three non-parameter loads can stop a path. The prefix guard
admits lane batch as well as the live requests. No such guard is
ever applied to a warp instruction. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n : Nat} {x : Entry (Option Nat × Loc)}

def site : Nat → Nat
  | 0 => 14 | 1 => 18 | 2 => 24 | 3 => 37 | 4 => 55 | 10 => 88
  | n => 75 + 2*(n-5)

def operand (c : Call) : Nat → Nat → Nat
  | 0 => fun _ => 1024
  | 1 | 2 | 10 => fun _ => 0
  | 3 => supplied c c.q
  | 4 => supplied c c.k
  | n => c.subtotal (n-5)

/-- A prerequisite of a resolution at ordinal m. -/
structure Inputs (H : History c S p f a) (m : Nat) : Prop where
  q : 3 ≤ m → ∀ (t : S.Thread), t.1.val = 0 → tid t ≤ c.batch →
    H.Forced t (read 35 (cells c p (tid t) .cuQ) (c.q (tid t)))
  k : 4 ≤ m → ∀ (t : S.Thread), t.1.val = 0 → tid t ≤ c.batch →
    H.Forced t (read 54 (cells c p (tid t) .cuK) (c.k (tid t)))
  sum : 11 ≤ m → ∀ (t : S.Thread), t.1.val = 0 → H.Forced t (read 89 scratch c.work)

theorem Inputs.mono (u : Inputs H n) (h : m ≤ n) : Inputs H m :=
  ⟨fun b => u.q (b.trans h),fun b => u.k (b.trans h),fun b => u.sum (b.trans h)⟩

inductive Role (H : History c S p f a) (t : S.Thread) (m : Nat)
    (x : Entry (Option Nat × Loc)) : Prop where
  | plain (count : x.meets = 0)
      (quiet : ∀ r, x.shape m r → ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten)
      (value : Inputs H m → H.Forced t x)
  | shfl (which : x = exchange (S.prog.env t) (site m) (operand c m))
  | bar (which : x = barrier (S.prog.env t) (site m)) (zero : operand c m = fun _ => 0)

inductive Script (H : History c S p f a) (t : S.Thread) (stop : Nat) :
    Nat → List (Entry (Option Nat × Loc)) → Prop where
  | nil : Script H t stop stop []
  | step {m x es} (role : Role H t m x) (rest : Script H t stop (m+x.meets) es) :
    Script H t stop m (x::es)

variable {stop : Nat} {es : List (Entry (Option Nat × Loc))}

theorem Script.locate (q : Script H t stop m es) {j : Nat} (hx : es[j]? = some x) :
    Role H t (m + meetings (es.take j)) x := by
  induction q generalizing j with
  | nil => simp at hx
  | @step m y xs role _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hx
      exact role
    | succ j =>
      have step := ih (j:=j) hx
      simpa [meetings,Nat.add_assoc] using step

theorem Script.append {ys : List (Entry (Option Nat × Loc))}
    (A : Script H t n m es) (B : Script H t stop n ys) : Script H t stop m (es ++ ys) := by
  induction A with
  | nil => exact B
  | step role _ ih => exact .step role ih

private theorem Script.put {pc v : Nat} {fp : List (Option Nat × Loc)}
    (A : Script H t stop m es) : Script H t stop m (write pc fp v :: es) := by
  refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial)) A
  rintro _ rfl
  simp

private theorem Script.load {pc v : Nat} {fp : List (Option Nat × Loc)}
    (value : Inputs H m → H.Forced t (read pc fp v)) (A : Script H t stop m es) :
    Script H t stop m (read pc fp v :: es) := by
  refine .step (.plain rfl ?_ value) A
  rintro _ ⟨_,rfl⟩
  simp

private theorem Script.pair {pc i : Nat} (value : H.Forced t (Prepare.pair t p pc i))
    (A : Script H t stop m es) : Script H t stop m (Prepare.pair t p pc i :: es) := by
  refine .step (.plain rfl ?_ (fun _ => value)) A
  rintro _ ⟨_,_,rfl⟩
  simp

private theorem Script.par {pc i o k : Nat} (value : H.Forced t (Prepare.par t p pc i o k))
    (A : Script H t stop m es) : Script H t stop m (Prepare.par t p pc i o k :: es) :=
  .load (fun _ => value) A

theorem planArgs (H : History c S p f a) (ht : t.1.val = 0) :
    Script H t 0 0 (params t p) := by
  unfold params
  repeat' first
    | refine Script.par (forcePar H ht _ _ _ _ rfl) ?_
    | refine Script.pair (forcePair H ht _ _ rfl) ?_
  exact .nil

private theorem planResults (H : History c S p f a) (ht : t.1.val = 0) :
    Script H t 11 5 (results (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
  have tail : Script H t 11 11 (publication c (tid t) (c.m (tid t)) (c.count (tid t))
      (cells c p (tid t))) := by
    have exit : Script H t 11 11 [last] := by
      refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial)) .nil
      rintro _ rfl
      simp
    unfold publication
    split
    · exact .put (.put exit)
    exact exit
  have end_ : Script H t 11 10 (ending (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) :=
    .step (.bar rfl rfl) (.load (fun h => h.sum le_rfl t ht) tail)
  have add : Script H t 11 10 (increments c (tid t) scratch ++
      ending (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
    unfold increments
    split
    · rw [List.singleton_append]
      refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial)) end_
      rintro _ ⟨_,rfl⟩
      simp
    exact end_
  exact .step (.shfl rfl) (.step (.shfl rfl) (.step (.shfl rfl)
    (.step (.shfl rfl) (.step (.shfl rfl) add))))

set_option maxHeartbeats 900000 in
theorem plan (H : History c S p f a) (ht : t.1.val = 0) :
    Script H t 11 0 (trace t c p) := by
  have key : Script H t 11 4 (fromK (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
    unfold fromK fetch
    split
    next h =>
      rw [List.singleton_append]
      exact .load (fun u => u.k le_rfl t ht h) (.step (.shfl rfl) (planResults H ht))
    next => exact .step (.shfl rfl) (planResults H ht)
  have q : Script H t 11 3 (fromQ (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) := by
    unfold fromQ fetch
    split
    next h =>
      rw [List.singleton_append]
      exact .load (fun u => u.q le_rfl t ht h) (.step (.shfl rfl) key)
    next => exact .step (.shfl rfl) key
  refine (planArgs H ht).append ?_
  refine .step (.shfl rfl) (.step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial))
    (.step (.shfl rfl) ?_))
  · rintro _ ⟨_,rfl⟩
    simp
  unfold zeros
  split
  · exact .put (.step (.bar rfl rfl) (.put q))
  · exact .step (.bar rfl rfl) q

end Lachesis.FA4SplitContext.Prepare
