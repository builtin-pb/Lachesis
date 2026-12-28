import Kernels.FA4SplitContext.CScanLaunch
import Kernels.FA4SplitContext.PrepareVisible

/-! # Every ordinal of the combine selection warp

All lanes attend the same sequence. Only a load of a cumulative query
offset can be skipped by a strict subset of the warp. The additional
exchange of the prior endpoint occurs except in the first request.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b m n : Nat} {x : Entry (Option Nat × Loc)}

def site (b : Nat) : Nat → Nat
  | 0 => 20 | 1 => 30
  | 8 => 120 | 9 => if b = 0 then 127 else 126 | 10 => 127
  | i => 38 + 4*(i-2)

def operand (c : Call) (b : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 1024
  | 1 => supplied c c.q
  | 2 => Combine.contribution c
  | 3 => up 1 (Combine.contribution c)
  | 4 => up 2 (up 1 (Combine.contribution c))
  | 5 => up 4 (up 2 (up 1 (Combine.contribution c)))
  | 6 => up 8 (up 4 (up 2 (up 1 (Combine.contribution c))))
  | 7 => Tile.scanned (Combine.contribution c)
  | 8 => fun i => Flow.ind (i < b)
  | 9 => if b = 0 then Combine.contribution c else Combine.endAt c
  | _ => Combine.contribution c

structure Inputs (H : History c S p f a) (t : S.Thread) (m : Nat) : Prop where
  q : 1 ≤ m → ∀ j ≤ c.batch, ∀ pc, H.Forced t (read pc (word c p.ℓ j) (c.q j))
  count : 10 ≤ m → ∀ j < c.batch,
    H.Forced t (read 148 (Combine.source c p.ℓ .counts (4*j) 4) (c.count j))

theorem Inputs.mono (u : Inputs H t n) (h : m ≤ n) : Inputs H t m :=
  ⟨fun b => u.q (b.trans h),fun b => u.count (b.trans h)⟩

inductive Role (H : History c S p f a) (t : S.Thread) (b m : Nat)
    (x : Entry (Option Nat × Loc)) : Prop where
  | plain (count : x.meets = 0)
      (quiet : ∀ r, x.shape m r → ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten)
      (value : Inputs H t m → H.Forced t x)
  | shfl (which : x = exchange (S.prog.env t) (site b m) (operand c b m))

inductive Script (H : History c S p f a) (t : S.Thread) (b stop : Nat) :
    Nat → List (Entry (Option Nat × Loc)) → Prop where
  | nil : Script H t b stop stop []
  | step {m x es} (role : Role H t b m x) (rest : Script H t b stop (m+x.meets) es) :
    Script H t b stop m (x::es)

variable {stop : Nat} {es : List (Entry (Option Nat × Loc))}

theorem Script.locate (q : Script H t b stop m es) {j : Nat} (hx : es[j]? = some x) :
    Role H t b (m + meetings (es.take j)) x := by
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

theorem Script.total (q : Script H t b stop m es) : m + meetings es = stop := by
  induction q with
  | nil => rfl
  | step _ _ ih => simpa [meetings,Nat.add_assoc] using ih

theorem Script.append {ys : List (Entry (Option Nat × Loc))}
    (A : Script H t b n m es) (B : Script H t b stop n ys) : Script H t b stop m (es ++ ys) := by
  induction A with
  | nil => exact B
  | step role _ ih => exact .step role ih

private theorem Script.load {pc v : Nat} {fp : List (Option Nat × Loc)}
    (value : Inputs H t m → H.Forced t (read pc fp v)) (A : Script H t b stop m es) :
    Script H t b stop m (read pc fp v :: es) := by
  refine .step (.plain rfl ?_ value) A
  rintro _ ⟨_,rfl⟩
  simp

private theorem forcePar (H : History c S p f a) (ht : t.1.val = 2)
    (pc j o n : Nat) (decl : combine.program.params[j]? = some (argVar combine.program j)) :
    H.Forced t (param t a pc j o n) := by
  rintro i m r _ ⟨v,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  have arg : S.launches[t.1].d.params[j]? = some (argVar combine.program j) := by
    rwa [H.third ht,kernel H]
  have value := H.param_load arg ev
  rw [H.third ht] at value
  rw [value]
  rfl

private theorem forcePair (H : History c S p f a) (ht : t.1.val = 2)
    (pc j : Nat) (decl : combine.program.params[j]? = some (argVar combine.program j)) :
    H.Forced t (pair t a pc j) := by
  rintro i m r _ ⟨v,w,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  obtain ⟨d,ed⟩ := seen (k:=0) (j:=1) rfl
  have arg : S.launches[t.1].d.params[j]? = some (argVar combine.program j) := by
    rwa [H.third ht,kernel H]
  have left := H.param_load arg ev
  have right := H.param_load arg ed
  rw [H.third ht] at left right
  rw [left,right]
  rfl

private theorem Script.paired {pc i : Nat} (value : H.Forced t (pair t a pc i))
    (A : Script H t b stop m es) : Script H t b stop m (pair t a pc i :: es) := by
  refine .step (.plain rfl ?_ (fun _ => value)) A
  rintro _ ⟨_,_,rfl⟩
  simp

private theorem Script.par {pc i o k : Nat} (value : H.Forced t (param t a pc i o k))
    (A : Script H t b stop m es) : Script H t b stop m (param t a pc i o k :: es) :=
  .load (fun _ => value) A

set_option maxHeartbeats 1300000 in
private theorem planArgs (H : History c S p f a) (ht : t.1.val = 2) :
    Script H t b 0 0 (args t a) := by
  unfold args
  repeat' first
    | refine Script.par (forcePar H ht _ _ _ _ rfl) ?_
    | refine Script.paired (forcePair H ht _ _ rfl) ?_
  exact .nil

private theorem planScan (H : History c S p f a) (ht : t.1.val = 2) :
    Script H t b 8 0 (prefixScan t c p a) := by
  refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial)) ?_
  · rintro _ rfl
    simp
  refine (planArgs H ht).append ?_
  have scans : Script H t b 8 2 (Tile.rounds (S.prog.env t) 38 4 (Combine.contribution c)) :=
    .step (.shfl rfl) (.step (.shfl rfl) (.step (.shfl rfl)
      (.step (.shfl rfl) (.step (.shfl rfl) (.step (.shfl rfl) .nil)))))
  refine Script.append (n:=2) ?_ scans
  refine .step (.shfl rfl) ?_
  unfold readQ fetch
  split
  · rename_i active
    exact .load (fun h => h.q le_rfl _ active _) (.step (.shfl rfl) .nil)
  exact .step (.shfl rfl) .nil

theorem back_script (H : History c S p f a) (ht : t.1.val = 2) :
    Script H t 0 8 0 (back t c p a) := by
  refine (planScan H ht).append (.step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial)) .nil)
  rintro _ rfl
  simp

theorem front_script (H : History c S p f a) (ht : t.1.val = 2) (hb : b < c.batch) :
    Script H t b (10 + (if b = 0 then 0 else 1)) 0 (front t c p a b) := by
  refine (planScan H ht).append ?_
  have after : Script H t b (10 + (if b = 0 then 0 else 1)) (10 + (if b = 0 then 0 else 1))
      (reads c p.ℓ b) := by
    refine Script.load (fun h => h.count (by omega) _ hb) ?_
    refine Script.load (fun h => h.q (by omega) _ hb.le _) ?_
    refine Script.load (fun h => h.q (by omega) _ hb _) ?_
    refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ _ => trivial)) .nil
    rintro _ rfl
    simp
  refine Script.append ?_ after
  refine .step (.shfl rfl) ?_
  unfold prior
  by_cases h : b = 0
  · rw [if_pos h,if_pos h,List.nil_append]
    subst b
    exact .step (.shfl rfl) .nil
  · rw [if_neg h,if_neg h,List.singleton_append]
    refine .step (.shfl ?_) (.step (.shfl rfl) .nil)
    change exchange (S.prog.env t) 126 (Combine.endAt c) =
      exchange (S.prog.env t) (site b 9) (operand c b 9)
    simp [site,operand,h]

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.front_script
