import Kernels.FA4SplitContext.CopyFirst

/-! # Two Q stages on a common ticket parity -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b pair h s prev i j flag lo hi : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}

def beginQ {L : Type} (e : Env Reg L) (B : Nat → Nat → List L)
    (winner : Fin 32) (pc u i : Nat) :=
  observe pc (B (16+8*u) 8) (Phase.odd .parity ((i+1)%2)) ::
  observe (pc+1) (B (8*u) 8) (Phase.odd .parity ((i+1)%2)) ::
  byWinner e winner (pc+2) (release (pc+6) (B (8*u) 8) 49152)

def firstQuery (c : FA4SplitContext.Call) (tid x b pair h s prev i j flag lo hi : Nat) : Regs :=
  (985,c.q b+pair*256+128)::(977,producer (j+1))::(975,(j+1)%4)::
  firstKey c tid x b pair h s prev i j flag lo hi

variable (H : History c S p f a) (ht : t.1.val = 1)
  (pick : (S.prog.env t).elected full = some winner)
include H ht pick

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1250000 in
theorem open_first
    (next : Walk (S.prog.env t) n 1094 (m+1)
      (firstKey c tid t.2.1.val b pair h s prev i j flag lo hi) tail) :
    Walk (S.prog.env t) (n+7) 1087 m
      (firstKey c tid t.2.1.val b pair h s prev i j flag lo hi)
      (beginQ (S.prog.env t) (shared t.2.1.val) winner 1087 0 i ++ tail) := by
  let r := firstKey c tid t.2.1.val b pair h s prev i j flag lo hi
  have text := Tile.text H ht
  have em := word H ht (off:=16) rfl (by decide)
  have fu := word H ht (off:=0) rfl (by decide)
  have low : Below 941 ((940,1)::(939,1)::r) :=
    below (ks:=((940,1)::(939,1)::r)) (b:=[]) (by simp [Below]) rfl
  simp only [beginQ,List.cons_append]
  refine wait text rfl rfl rfl em rfl ?_
  refine wait text rfl rfl rfl fu rfl ?_
  refine choice (pc:=1089) (k:=2) text pick low rfl rfl rfl rfl
    (trim 2 (cut:=939) (below (ks:=r) (b:=[]) (by simp [Below]) rfl) rfl rfl next) ?_
  intro cont
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl fu rfl rfl (by decide) fun _ => ?_
  exact trim 5 low rfl rfl cont

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
theorem open_second (hb : b < c.batch) (hp : pair < c.pairs b)
    (next : Walk (S.prog.env t) n 1140 (m+1)
      (firstQuery c tid t.2.1.val b pair h s prev i j flag lo hi) tail) :
    Walk (S.prog.env t) (n+13) 1127 m
      (firstKey c tid t.2.1.val b pair h s prev i j flag lo hi)
      (beginQ (S.prog.env t) (shared t.2.1.val) winner 1132 1 i ++ tail) := by
  let r := firstKey c tid t.2.1.val b pair h s prev i j flag lo hi
  let r' : Regs := (977,producer (j+1))::(975,(j+1)%4)::r
  have text := Tile.text H ht
  have em := (drains H ht).empty
  have fu := (drains H ht).full
  have low : Below 980 ((979,1)::(978,1)::r') :=
    below (ks:=((979,1)::(978,1)::r')) (b:=[]) (by simp [Below]) rfl
  have lt := hp.trans_le (H.contract.pairs_bounds hb).2
  have len := (H.contract.prefix_mono hb.le le_rfl).1.trans H.contract.queries_le
  change c.q b ≤ 1024 at len
  simp only [beginQ,List.cons_append]
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(j+1)%4) text rfl rfl rfl rfl rfl (rotate j).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=producer (j+1)) text rfl rfl rfl rfl rfl (rotate j).2.1 ?_
  suffices rest : Walk (S.prog.env t) (n+8) 1132 m r'
      (beginQ (S.prog.env t) (shared t.2.1.val) winner 1132 1 i ++ tail) by
    refine Go.sel ?_ rest
    repeat' first | exact True.intro | refine And.intro rfl ?_
  simp only [beginQ,List.cons_append]
  refine wait text rfl rfl rfl em rfl ?_
  refine wait text rfl rfl rfl fu rfl ?_
  refine choice (pc:=1134) (k:=2) text pick low rfl rfl rfl rfl ?_ ?_
  · refine Go.alu (w:=c.q b+pair*256+128) text rfl rfl rfl rfl rfl (by rw [a_add];omega) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro cont
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl fu rfl rfl (by decide) fun _ => ?_
  exact trim 5 low rfl rfl cont

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.open_first
#print axioms Lachesis.FA4SplitContext.Tile.Loader.open_second
