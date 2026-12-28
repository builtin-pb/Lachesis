import Kernels.FA4SplitContext.KVSync

/-! # Connecting the slot number to the global sequence of copies -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

def Exchange (R : Runner H B t) (M : Reader H B u) :=
  ∀ s, s<4 → (plan R M s).Rules H.X

theorem number : gen (k%4) (k/4) = k := by unfold gen;omega

theorem link (law : (plan R M s).Rules H.X)
    (offer : Arr R M s full j d e) (wait : Wait R M s full n q) (earlier : j<n) :
    H.X.BasePath e q := by
  apply (carried law offer wait earlier).base
  · have ob := offer.uses.2.2
    rintro ⟨_,_,_,_,bad⟩
    rw [obj,acc?,bad] at ob
    cases ob
  have ob := wait.uses.2.2
  rintro ⟨_,_,_,_,bad⟩
  rw [obj,acc?,bad] at ob
  cases ob

theorem collected (law : Exchange R M) (wait : Wait R M (k%4) true n q)
    (lt : k/4<n) (hd : d≤Loader.Index.parts k) :
    ∃ e, R.Payment k d e ∧ H.X.Before e q ∧ H.X.BasePath e q := by
  have rules := law (k%4) (by omega)
  have seen := ((rules.good H.ok q).wait (w:=true) (m:=n) wait).reached
  have room : d < (mode (k%4) true).slots := by
    rw [slots,← gen_count (m:=k/4),number];omega
  obtain ⟨e,arr,pre,_⟩ := seen (k/4) lt d room
  refine ⟨e,?_,pre,link rules arr wait lt⟩
  change Arr R M _ _ _ _ _ at arr
  cases arr with
  | fill paid => rwa [number] at paid

theorem consumed (law : Exchange R M) (hk : k<2*Soft.size B)
    (h : M.Took k q) (hd : d≤Loader.Index.parts k) :
    ∃ e, R.Payment k d e ∧ H.X.Before e q ∧ H.X.BasePath e q := by
  have wait : Wait R M (k%4) true (k/4+1) q := .use (by rwa [number]) (by rwa [number])
  exact collected law wait (Nat.lt_succ_self _) hd

theorem freed (law : Exchange R M) (lt : k<j) (slot : k%4=j%4)
    (h : R.Asked j false q) :
    ∃ e, M.Gave k e ∧ H.X.Before e q ∧ H.X.BasePath e q := by
  have wait : Wait R M (k%4) false (j/4) q := .test (by rwa [slot,number])
  have rules := law (k%4) (by omega)
  have seen := ((rules.good H.ok q).wait (w:=false) (m:=j/4) wait).reached
  obtain ⟨e,arr,pre,_⟩ := seen (k/4) (by omega) 0 (by exact Nat.zero_lt_succ _)
  refine ⟨e,?_,pre,link rules arr wait (by omega)⟩
  change Arr R M _ _ _ _ _ at arr
  cases arr with
  | give _ gave => rwa [number] at gave

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.freed
