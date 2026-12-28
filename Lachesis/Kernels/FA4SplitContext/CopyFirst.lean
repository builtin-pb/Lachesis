import Kernels.FA4SplitContext.CopyStrips
import Kernels.FA4SplitContext.CopyOpen

/-! # The first key block of a split is its highest block -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b pair h s prev i j flag lo hi : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}

def firstKey (c : FA4SplitContext.Call) (tid x b pair h s prev i j flag lo hi : Nat) : Regs :=
  (911,c.k b+64*(hi-1))::(909,1024+24576*(j%4))::startBlock c tid x b pair h s prev i j flag lo hi

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2600000 in
theorem first_key (H : History c S p f a) (ht : t.1.val = 1)
    (pick : (S.prog.env t).elected full = some winner)
    (hb : b < c.batch) (hh : h < 16) (bound : hi ≤ 1024)
    (next : Walk (S.prog.env t) n 1087 (m+3)
      (firstKey c tid t.2.1.val b pair h s prev i j flag lo hi) tail) :
    Walk (S.prog.env t) (n+36) 1051 m
      (startBlock c tid t.2.1.val b pair h s prev i j flag lo hi)
      (keys (S.prog.env t) winner c p.ℓ t.2.1.val 1054 j (c.k b+64*(hi-1)) h ++ tail) := by
  let bank := firstKey c tid t.2.1.val b pair h s prev i j flag lo hi
  have text := Tile.text H ht
  have fu := word H ht (off:=fullOff j) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have fl : fullOff j ≤ 56 := by unfold fullOff; omega
  have len := (H.contract.prefix_mono hb.le le_rfl).2.trans H.contract.selection.2.2.2.2
  change c.k b ≤ 65536 at len
  have row : c.k b+64*(hi-1) < 2^31 := by omega
  have low : Below 912 bank := below (ks:=bank) (b:=[]) (by simp [Below]) rfl
  have under {x : Nat} (hx : 912 ≤ x) : Below x bank :=
    fun d v mem => (low d v mem).trans_le hx
  have mp : (S.prog.env t).tmap (paramGeneric + 2^18*11) = some (c.view .k c.keys) := by
    rw [Strip.params H ht]; rfl
  refine Go.alu (w:=1024+24576*(j%4)) text rfl rfl rfl rfl rfl (by rw [a_mad];omega) ?_
  refine Go.alu (w:=64*(hi-1)) text rfl rfl rfl rfl rfl (by rw [a_shl (P:=64) rfl];omega) ?_
  refine Go.alu (w:=c.k b+64*(hi-1)) text rfl rfl rfl rfl rfl (by rw [a_add];omega) ?_
  suffices rest : Walk (S.prog.env t) (n+33) 1054 m bank
      (keys (S.prog.env t) winner c p.ℓ t.2.1.val 1054 j (c.k b+64*(hi-1)) h ++ tail) by
    refine Go.sel ?_ rest
    repeat' first | exact True.intro | refine And.intro rfl ?_
  simp only [keys,List.append_assoc]
  refine choice (pc:=1054) (k:=8) (x:=912) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load H ht (key_box c j (c.k b+64*(hi-1)) hh (d:=0) (by decide)) rfl rfl
      (disp (j:=134144) rfl (by unfold slice; omega) (by unfold slice; omega))
      (addr:=paramGeneric+2^18*11) rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl
      (.inl ⟨rfl,mp⟩) fu (by omega) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1065) (k:=8) (x:=921) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load H ht (key_box c j (c.k b+64*(hi-1)) hh (d:=1) (by decide)) rfl rfl
      (disp (j:=142336) rfl (by unfold slice; omega) (by unfold slice; omega))
      (addr:=paramGeneric+2^18*11) rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl
      (.inl ⟨rfl,mp⟩) fu (by omega) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1076) (k:=8) (x:=930) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load H ht (key_box c j (c.k b+64*(hi-1)) hh (d:=2) (by decide)) rfl rfl
      (disp (j:=150528) rfl (by unfold slice; omega) (by unfold slice; omega))
      (addr:=paramGeneric+2^18*11) rfl (disp (j:=0) rfl rfl (by omega)) rfl rfl rfl
      (.inl ⟨rfl,mp⟩) fu (by omega) row ?_
    exact trim 9 low rfl rfl rest
  exact next

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.first_key
