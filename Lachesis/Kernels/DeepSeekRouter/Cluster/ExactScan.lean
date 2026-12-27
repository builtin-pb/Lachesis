import Kernels.DeepSeekRouter.Cluster.ScanValue
import Kernels.DeepSeekRouter.Cluster.ScanEvents

/-! # Correct replies force the exclusive tile prefix -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {k : KLaunch} {allow : Record → Prop}

namespace Sheet

def Sent (s : Sheet) (t : S.Thread) (V : Values k) (n : Nat) : Prop :=
  let src := source .up (tid t) (2^n) 0
  ∃ o, (s.shots n).told.ins src = some o ∧ o.arg = V.scanValue (warp t*32+src.val) n

structure Exact (s : Sheet) (t : S.Thread) (V : Values k) : Prop where
  hist : ∀ r < 8, s.hist k r = V.hist r (tid t)
  shot : ∀ n < 5, s.Sent t V n
  reads : ∀ w < 8, s.warps w = V.scanValue (w*32+31) 5

variable {s : Sheet} {V : Values A.ℓ}

private theorem source_left {x n : Nat} (hn : n < 5) (lt : x%32 < 2^n) :
    x/32*32+(source .up x (2^n) 0).val = x ∧ flag .up x (2^n) 0 = 0 := by
  have hd : 2^n < 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
  simp [source,flag,shflSrc,Nat.mod_eq_of_lt hd,not_le.mpr lt]; omega

private theorem source_both {x n : Nat} (hn : n < 5) (lt : 2^n ≤ x%32) :
    x/32*32+(source .up x (2^n) 0).val = x-2^n ∧ flag .up x (2^n) 0 = 1 := by
  have hd : 2^n < 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
  have hb : x%32 - 2^n < 32 := (Nat.sub_le _ _).trans_lt (Nat.mod_lt _ (by decide))
  simp [source,flag,shflSrc,Nat.mod_eq_of_lt hd,lt,Nat.mod_eq_of_lt hb]; omega

theorem sum_eq (H : History g S A B) (ht : t.1.val = 1)
    (hist : ∀ r < 8, s.hist A.ℓ r = V.hist r (tid t)) :
    partialSum (s.hist A.ℓ) 8 = count A.ℓ V.expert (tid t) := by
  rw [exactSums V (limits H ht).2 H.contract.tokens.2 hist le_rfl]
  exact V.total _ (limits H ht).2

theorem input_eq (H : History g S A B) (ht : t.1.val = 1)
    (hist : ∀ r < 8, s.hist A.ℓ r = V.hist r (tid t)) :
    s.input A.ℓ = tilesOf A.ℓ V.expert (tid t) := by
  rw [input,sum_eq H ht hist,rounded_exact H.contract]

theorem sweep_eq (H : History g S A B) (ht : t.1.val = 1)
    (ok : s.Good t A.ℓ allow)
    (hist : ∀ r < 8, s.hist A.ℓ r = V.hist r (tid t))
    {n : Nat} (hn : n ≤ 5) (shot : ∀ j < n, s.Sent t V j) :
    swept (s.input A.ℓ) s.shots n = V.scanValue (tid t) n := by
  induction n with
  | zero => rw [swept,input_eq H ht hist,V.scan_init]
  | succ n ih =>
    obtain ⟨o,ho,val⟩ := shot n (by omega)
    obtain ⟨word,pred⟩ := (ok.2.1 n hn).2 o ho
    rw [swept,Shot.after,pred,word,val,ih (by omega) (fun j hj => shot j (by omega))]
    unfold warp
    by_cases lt : tid t % 32 < 2^n
    · obtain ⟨a,b⟩ := source_left hn lt
      rw [a,b,ite_eq_left rfl,V.scan_left lt]
    · have ge := Nat.le_of_not_lt lt
      obtain ⟨a,b⟩ := source_both hn ge
      rw [a,b,ite_eq_right (by decide),← V.scan_both ge,
        Nat.mod_eq_of_lt (V.scan_small H.contract (limits H ht).2 _)]

theorem prefixes (H : History g S A B) (V : Values A.ℓ)
    (reads : ∀ w < 8, s.warps w = V.scanValue (w*32+31) 5) {n : Nat} (hn : n ≤ 8) :
    partialSum s.warps n = upTo A.ℓ V.expert (n*32) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lo := V.up_mono (show n*32 ≤ (n+1)*32 by omega)
    have hi := (V.up_bound (show (n+1)*32 ≤ 256 by omega)).trans (room H.contract)
    cases n with
    | zero =>
      rw [partialSum,reads 0 (by decide),V.scan_warp,show upTo A.ℓ V.expert (0*32) = 0 from rfl]
      exact Nat.sub_zero _
    | succ m =>
      rw [partialSum,reads _ hn,V.scan_warp,ih (by omega),Nat.sub_add_cancel lo,
        Nat.mod_eq_of_lt (by omega)]

theorem Exact.count (ok : s.Exact t V) (H : History g S A B) (ht : t.1.val = 1) :
    partialSum (s.hist A.ℓ) 8 = Router.count A.ℓ V.expert (tid t) := sum_eq H ht ok.hist

theorem Exact.total (ok : s.Exact t V) (H : History g S A B) :
    s.total = upTo A.ℓ V.expert 256 := prefixes H V ok.reads (n := 8) le_rfl

theorem Exact.start (ok : s.Exact t V) (H : History g S A B) (ht : t.1.val = 1)
    (good : s.Good t A.ℓ allow) : s.start t A.ℓ = upTo A.ℓ V.expert (tid t) := by
  have he := (limits H ht).2
  have le : warp t ≤ 8 := by unfold warp; omega
  have hi := (V.up_bound he.le).trans (room H.contract)
  have lo := V.up_mono (show warp t*32 ≤ tid t by unfold warp; omega)
  have pref : others t (s.input A.ℓ) (s.scanned A.ℓ) =
      upTo A.ℓ V.expert (tid t) - upTo A.ℓ V.expert (warp t*32) := by
    rw [others,scanned,sweep_eq H ht good ok.hist le_rfl ok.shot,
      V.scan_done,V.up_succ,input_eq H ht ok.hist]
    unfold warp at *
    split
    · have h : tid t/32*32 = tid t := by omega
      rw [h,Nat.sub_self]
    · unfold ofInt
      omega
  change firstTile t (s.input A.ℓ) (s.scanned A.ℓ) s.warps = _
  rw [firstTile,pref,prefixes H V ok.reads le,Nat.add_sub_of_le lo,
    Nat.mod_eq_of_lt (by omega)]

end Sheet
end Lachesis.Router.Cluster
