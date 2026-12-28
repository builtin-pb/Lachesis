import Kernels.FA4SplitContext.CopyQuery

/-! # Each Q stage consists of three 64-column copies -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b pair h s prev i j flag lo hi : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}
  (H : History c S p f a) (ht : t.1.val = 1)
  (pick : (S.prog.env t).elected full = some winner)
include H ht pick

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2600000 in
theorem lower_query (hb : b < c.batch) (hp : pair < c.pairs b) (hh : h < 16)
    (next : Walk (S.prog.env t) n 1127 (m+3)
      (firstKey c tid t.2.1.val b pair h s prev i j flag lo hi) tail) :
    Walk (S.prog.env t) (n+33) 1094 m
      (firstKey c tid t.2.1.val b pair h s prev i j flag lo hi)
      (queries (S.prog.env t) winner c p.ℓ t.2.1.val 1094 0 (c.q b+pair*256) h ++ tail) := by
  let bank := firstKey c tid t.2.1.val b pair h s prev i j flag lo hi
  have text := Tile.text H ht
  have fu := word H ht (off:=0) rfl (by decide)
  have limit := hp.trans_le (H.contract.pairs_bounds hb).2
  have len := (H.contract.prefix_mono hb.le le_rfl).1.trans H.contract.queries_le
  change c.q b ≤ 1024 at len
  have row : c.q b+pair*256 < 2^31 := by omega
  have low : Below 946 bank := below (ks:=bank) (b:=[]) (by simp [Below]) rfl
  have under {x : Nat} (hx : 946 ≤ x) : Below x bank :=
    fun d v mem => (low d v mem).trans_le hx
  have mp : (S.prog.env t).tmap (paramGeneric + 2^18*10) = some (c.view .q c.queries) := by
    rw [Strip.params H ht]; rfl
  simp only [queries,List.append_assoc]
  refine choice (pc:=1094) (k:=8) (x:=946) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=paramGeneric+2^18*10) H ht
      (query_box c (c.q b+pair*256) hh (u:=0) (d:=0) (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl (.inl ⟨rfl,mp⟩) fu (by decide) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1105) (k:=8) (x:=955) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=paramGeneric+2^18*10) H ht
      (query_box c (c.q b+pair*256) hh (u:=0) (d:=1) (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl (.inl ⟨rfl,mp⟩) fu (by decide) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1116) (k:=8) (x:=964) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=paramGeneric+2^18*10) H ht
      (query_box c (c.q b+pair*256) hh (u:=0) (d:=2) (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl (.inl ⟨rfl,mp⟩) fu (by decide) row ?_
    exact trim 9 low rfl rfl rest
  exact next


set_option maxRecDepth 24000 in
set_option maxHeartbeats 2600000 in
theorem upper_query (hb : b < c.batch) (hp : pair < c.pairs b) (hh : h < 16)
    (next : Walk (S.prog.env t) n 1173 (m+3)
      (firstQuery c tid t.2.1.val b pair h s prev i j flag lo hi) tail) :
    Walk (S.prog.env t) (n+33) 1140 m
      (firstQuery c tid t.2.1.val b pair h s prev i j flag lo hi)
      (queries (S.prog.env t) winner c p.ℓ t.2.1.val 1140 1 (c.q b+pair*256+128) h ++ tail) := by
  let bank := firstQuery c tid t.2.1.val b pair h s prev i j flag lo hi
  have text := Tile.text H ht
  have fu := word H ht (off:=8) rfl (by decide)
  have limit := hp.trans_le (H.contract.pairs_bounds hb).2
  have len := (H.contract.prefix_mono hb.le le_rfl).1.trans H.contract.queries_le
  change c.q b ≤ 1024 at len
  have row : c.q b+pair*256+128 < 2^31 := by omega
  have low : Below 986 bank := below (ks:=bank) (b:=[]) (by simp [Below]) rfl
  have under {x : Nat} (hx : 986 ≤ x) : Below x bank :=
    fun d v mem => (low d v mem).trans_le hx
  have mp : (S.prog.env t).tmap (paramGeneric + 2^18*10) = some (c.view .q c.queries) := by
    rw [Strip.params H ht]; rfl
  simp only [queries,List.append_assoc]
  refine choice (pc:=1140) (k:=8) (x:=986) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=paramGeneric+2^18*10) H ht
      (query_box c (c.q b+pair*256+128) hh (u:=1) (d:=0) (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl (.inl ⟨rfl,mp⟩) fu (by decide) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1151) (k:=8) (x:=995) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=paramGeneric+2^18*10) H ht
      (query_box c (c.q b+pair*256+128) hh (u:=1) (d:=1) (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl (.inl ⟨rfl,mp⟩) fu (by decide) row ?_
    exact trim 9 low rfl rfl rest
  refine choice (pc:=1162) (k:=8) (x:=1004) text pick (under (by decide)) rfl rfl rfl rfl ?_ ?_
  rotate_left
  ·
    intro rest
    iterate 6 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine policy H ht rfl rfl rfl ?_
    refine Strip.load (addr:=paramGeneric+2^18*10) H ht
      (query_box c (c.q b+pair*256+128) hh (u:=1) (d:=2) (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl (.inl ⟨rfl,mp⟩) fu (by decide) row ?_
    exact trim 9 low rfl rfl rest
  exact next

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.lower_query
#print axioms Lachesis.FA4SplitContext.Tile.Loader.upper_query
