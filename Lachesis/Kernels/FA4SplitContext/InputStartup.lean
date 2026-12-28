import Kernels.FA4SplitContext.InputFixed

/-! # Common initialization and the scan of at most four requests -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}

theorem args : Range c p t (Tile.arguments c t) := by
  intro x hx
  simp only [Tile.arguments,List.mem_cons,List.not_mem_nil,or_false] at hx
  repeat' first
    | have eq : x = _ := hx; subst x; first | exact argument (by decide) | exact pair (by decide)
    | rcases hx with hx|hx

theorem setup : Range c p t (startup c f t i) := by
  simp only [startup,firstSteps,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [append,cons,nil,args,meeting,fresh,start,init,block,and_true,true_and]

theorem fetchesAt {r}
    (hx : x ∈ Tile.loads (S.prog.env t) (words c p.ℓ) r c b) :
    Loads c p t x := by
  unfold Tile.loads at hx
  rcases List.mem_append.mp hx with h|h
  · unfold fetch at h
    split at h <;> simp at h
    subst x
    exact header (by simp) (by change _ ≤ 4*(c.batch+1); omega)
  rcases List.mem_cons.mp h with rfl|h
  · exact meeting
  unfold requestCount at h
  split at h <;> simp at h
  subst x
  exact header (by simp) (by change _ ≤ 4*c.batch; omega)

theorem roundsAt {step v} (hx : x ∈ Tile.rounds (S.prog.env t) pc step v) :
    Loads c p t x := by
  simp only [Tile.rounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact meeting



theorem fetches {r} : Range c p t (Tile.loads (S.prog.env t) (words c p.ℓ) r c b) :=
  fun _ => fetchesAt

theorem rounds {step v} : Range c p t (Tile.rounds (S.prog.env t) pc step v) :=
  fun _ => roundsAt

theorem keys {w} (ok : b ≤ c.batch) :
    Loads c p t (read pc (words c p.ℓ .cuK b) w) :=
  header (by simp) (by change _ ≤ 4*(c.batch+1); omega)

theorem p12 {w} (H : History c S p f a) (ht : t.1.val=1) :
    Loads c p t (read pc (params t 12) w) := par H ht (by decide)

theorem p16 {w} (H : History c S p f a) (ht : t.1.val=1) :
    Loads c p t (read pc (params t 16) w) := par H ht (by decide)

theorem p17 {w} (H : History c S p f a) (ht : t.1.val=1) :
    Loads c p t (read pc (params t 17) w) := par H ht (by decide)

theorem p18 {w} (H : History c S p f a) (ht : t.1.val=1) :
    Loads c p t (read pc (params t 18) w) := par H ht (by decide)

end Lachesis.FA4SplitContext.Tile.Input
