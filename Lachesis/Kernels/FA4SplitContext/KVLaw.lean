import Kernels.FA4SplitContext.KVReuse

/-! # Repeated use of one key or value slot -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

theorem law (hs : s<4)
    (words : ∀ b, (plan R M s).Active b → ∃ z, (plan R M s).Word H.X b z) :
    (plan R M s).Rules H.X where
  finite := H.graph.finite_noninitial
  valid b _ := by
    change (mode s b).Valid
    unfold mode
    split_ifs <;> simp [Mode.Valid]
  next _ _ := rfl
  word := words
  bounds a := Arr.bound a
  unique a b := Arr.unique a b
  seat a b := Arr.seat a b
  update h := Arr.upd h
  test h := Wait.listen hs h
  reuse h past := KV.reuse h past
  floor h _ := KV.floor h

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.law
