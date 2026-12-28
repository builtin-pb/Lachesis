import Kernels.FA4SplitContext.CopyLoop
import Kernels.FA4SplitContext.CopyRows
import Kernels.FA4SplitContext.CopyEnd

/-! # All loads and waits for a nonempty split -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m tid b pair h s prev lo hi : Nat} {winner : Fin 32}

def copies (e : Env Reg (Option Nat × Loc)) (winner : Fin 32) (c : FA4SplitContext.Call)
    (k fk : KLaunch) (x b pair h prev lo hi : Nat) :=
  let B := shared x
  let q := c.q b+pair*256
  let r := c.k b+64*(hi-1)
  beginKV e B winner 1043 0 24576 ++
  keys e winner c k x 1054 0 r h ++
  beginQ e B winner 1087 0 0 ++
  queries e winner c k x 1094 0 q h ++
  beginQ e B winner 1132 1 0 ++
  queries e winner c k x 1140 1 (q+128) h ++
  acquireAt c x b prev ++
  beginKV e B winner 1182 1 16384 ++
  values e winner c k x 1191 fk b 1 r h ++
  moreKeys c k fk e winner x b h (hi-2) (hi-1-lo) 2 0

def segment (e : Env Reg (Option Nat × Loc)) (winner : Fin 32) (c : FA4SplitContext.Call)
    (k fk : KLaunch) (x b pair h prev lo hi : Nat) :=
  copies e winner c k fk x b pair h prev lo hi ++
  finish c e winner x (2+2*(hi-1-lo))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1600000 in
theorem segment_path (H : History c S p f a) (ht : t.1.val = 1)
    (pick : (S.prog.env t).elected full = some winner)
    (hb : b < c.batch) (hp : pair < c.pairs b) (hh : h < 16)
    (live : lo < hi) (bound : hi ≤ 1024) :
    Walk (S.prog.env t) (64+87*(hi-1-lo)+177) 1039 m
      ((895,hi)::(893,lo)::startKeys c tid t.2.1.val b pair h s prev 0 0 (ind (b ≠ prev)))
      (segment (S.prog.env t) winner c p.ℓ f.ℓ t.2.1.val b pair h prev lo hi) := by
  simp only [segment,copies,List.append_assoc]
  refine open_keys H ht pick (by omega) bound ?_
  refine first_key H ht pick hb hh bound ?_
  refine open_first H ht pick ?_
  refine lower_query H ht pick hb hp hh ?_
  refine open_second H ht pick hb hp ?_
  refine upper_query H ht pick hb hp hh ?_
  refine changed_map H ht ?_
  refine open_value H ht pick ?_
  refine first_value H ht pick hb hh bound ?_
  refine repeat_keys (Tile.text H ht) live bound ?_ ?_
  · intro done
    rw [show hi-1-lo=0 by omega]
    exact finish_path (n:=0) H ht pick
  · intro more
    exact loop H ht pick hb hh (by omega) (by omega) (by omega)
      (by omega) (by omega) (finish_path (n:=0) H ht pick)

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.segment_path
