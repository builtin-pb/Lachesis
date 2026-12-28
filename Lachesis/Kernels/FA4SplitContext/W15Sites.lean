import Kernels.FA4SplitContext.W15Args
import Kernels.FA4SplitContext.W15Inputs

/-! # The common prefix and the first scan

Each request contributes one number, the number of its query pairs
times its count. The table lists the six operands, including the final
broadcast. Its first entries and the scan rule are shared with W14. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Tile
open Dispatch (Location)

abbrev OfferAt := Nat × (Nat → Nat)

def opening (w : Nat) : Nat → OfferAt
  | 0 => (26,fun _ => 1024)
  | 1 => (29,fun _ => w)
  | 2 => (30,fun _ => w)
  | 3 => (161,fun _ => 0)
  | 4 => (177,fun _ => 0)
  | _ => (180,fun _ => 0)

def round (pc step : Nat) (v : Nat → Nat) : Nat → OfferAt
  | 0 => (pc,v)
  | 1 => (pc+step,up 1 v)
  | 2 => (pc+step*2,up 2 (up 1 v))
  | 3 => (pc+step*3,up 4 (up 2 (up 1 v)))
  | 4 => (pc+step*4,up 8 (up 4 (up 2 (up 1 v))))
  | _ => (pc+step*5,Tile.scanned v)

def follow (c : Call) (b j : Nat) : Nat → OfferAt
  | 0 => (509,Tile.pairs c 0)
  | 1 => (510,Tile.counts c 0)
  | 2 => (550,Tile.offered c j)
  | 3 => (560,endpoints c b)
  | 10 => (728,fun _ => 0)
  | n => round 586 3 (c.contribution b) (n-4)

def visit (c : Call) (b j m : Nat) : OfferAt :=
  if m < 6 then opening 15 m
  else if m = 6 then (382,endpoints c 0)
  else if m < 13 then round 404 4 (c.contribution 0) (m-7)
  else if m = 13 then (499,fun i => ind (i < b))
  else if m = 14 ∧ b ≠ 0 then (505,Tile.scanned (c.contribution 0))
  else follow c b j (m-(14+if b = 0 then 0 else 1))

def table (c : Call) (b j : Nat) (accept : List (Entry Location) → Prop) : Table where
  site m := (visit c b j m).1
  value m := (visit c b j m).2
  accepts := accept

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : Table} {m n pc b j : Nat} {es : List (Entry Location)}
  {accept : List (Entry Location) → Prop}

theorem Script.observe {fp : List Location} {odd : Bool}
    (rest : Script H t K n m es) : Script H t K n m (Tile.observe pc fp odd :: es) := by
  refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) rest
  rintro _ ⟨_,_,rfl⟩
  simp

theorem Script.leave : Script H t K m m [Tile.leave] := by
  refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) .nil
  rintro _ rfl
  simp

theorem prologue (H : History c S p f a) {w : Nat}
    (site : ∀ i < 6, K.site i = (opening w i).1)
    (value : ∀ i < 6, K.value i = (opening w i).2) :
    Script H t K 6 0 (Tile.prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) w) := by
  refine .step (.shfl (site 0 (by decide)) (value 0 (by decide))) ?_
  refine .step (.shfl (site 1 (by decide)) (value 1 (by decide))) ?_
  refine .step (.shfl (site 2 (by decide)) (value 2 (by decide))) ?_
  refine .step (fence H) ?_
  refine .step (.bar (site 3 (by decide)) (value 3 (by decide))) ?_
  refine .step (fence H) ?_
  refine .step (.bar (site 4 (by decide)) (value 4 (by decide))) ?_
  exact .step (.adjust (site 5 (by decide)) (value 5 (by decide))) .nil

variable (F : Frame H) (D : Domains H) (ht : t.1.val = 1)
include F D ht

theorem scans (r : Scan) {b : Nat}
    (site : K.site m = r.pc+6) (value : K.value m = endpoints c b) :
    Script H t K (m+1) m (loads (S.prog.env t) (words c p.ℓ) r c b) := by
  have rest : Script H t K (m+1) m
      (exchange (S.prog.env t) (r.pc+6) (endpoints c b) ::
        requestCount (words c p.ℓ) r c (b+(S.prog.env t).lane)) := by
    refine .step (.shfl site value) ?_
    unfold requestCount
    split
    · rename_i h
      exact .load (count F D ht h _) .nil
    exact .nil
  unfold loads
  dsimp only
  unfold fetch
  split
  · rename_i h
    exact .load (query F D ht h _) rest
  exact rest

theorem initial :
    Script H t (table c b j accept) 13 0
      (Tile.opening c t ++ initScan (S.prog.env t) c (words c p.ℓ) (Tile.params t)) := by
  refine Script.append (n:=6) ?_ ?_
  · unfold Tile.opening
    rw [← List.cons_append]
    refine (start H ht).append (prologue H (w:=15) ?_ ?_)
    all_goals intro i hi; interval_cases i <;> rfl
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine (scans F D ht (m:=6) (b:=0) .scheduler rfl rfl).append ?_
  refine .load (fixed H ht (.inl ⟨rfl,rfl⟩)) ?_
  exact .step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl)
    (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))))

omit F D in
theorem choice :
    Script H t (table c b j accept) (16+(if b=0 then 0 else 1)) 13
      (Tile.choices (S.prog.env t) c (Tile.params t) b) := by
  refine .step (.shfl rfl rfl) ?_
  cases b
  · exact .load (fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil))
  exact .step (.shfl rfl rfl) (.load (fixed H ht (.inr (.inr ⟨rfl,rfl⟩)))
    (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))

theorem idle :
    Script H t (table c 0 0 (fun _ => True)) 13 0 (Tile.resting c p t) := by
  unfold Tile.resting
  rw [← List.append_assoc]
  exact (initial F D ht).append (.observe .leave)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.idle
