import Kernels.FA4SplitContext.KVPlan
import Kernels.FA4SplitContext.MatrixRingOrder

/-! # Addresses, parity and transaction amounts in a ring generation -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

theorem Arr.bound (a : Arr R M s full m d e) : d < (mode s full).slots := by
  cases a with
  | fill h =>
    have fit := h.fit
    rw [gen_count] at fit
    rw [slots]
    omega
  | give => exact Nat.zero_lt_succ _

theorem Arr.unique (a : Arr R M s full m d e) (b : Arr R M s full m d w) : e=w := by
  cases a with
  | fill x => cases b with | fill y => exact x.unique y
  | give _ x => cases b with | give _ y => exact x.unique y

theorem Arr.seat (a : Arr R M s full m d e) (b : Arr R M s full n j e) : m=n ∧ d=j := by
  cases a with
  | fill x =>
    cases b with
    | fill y =>
      obtain ⟨eq,id⟩ := x.seat y
      unfold gen at eq
      exact ⟨by omega,id⟩
  | give _ x =>
    cases b with
    | give _ y =>
      have eq := x.same y
      unfold gen at eq
      exact ⟨by omega,rfl⟩

theorem Arr.upd (a : Arr R M s full m d e) : Update H.X e ((mode s full).upd d) := by
  cases a with
  | fill h =>
    have fit := h.fit
    have p := h.at_
    rw [gen_count] at fit p
    rw [update fit]
    split_ifs at p ⊢
    · obtain ⟨i,v,pt,stage⟩ := p
      exact ⟨.thread,.release,.cta,some .ret,v,by rw [acc?,stage.event];simp,trivial⟩
    obtain ⟨_,_,v,_,_,ev,_⟩ := p
    exact ⟨.unit,.release,.cluster,none,v,by rw [acc?,ev];rfl,trivial⟩
  | give _ h =>
    obtain ⟨_,v,_,unit⟩ := h
    exact ⟨.unit,.release,.cluster,none,v,by rw [acc?,unit.event];rfl,trivial⟩

theorem Wait.listen (hs : s<4) (h : Wait R M s full m q) :
    (plan R M s).Test H.X full m q := by
  refine .inl ⟨by simp only [plan,mode];split_ifs <;> rfl,?_⟩
  cases h with
  | test got =>
    obtain ⟨_,i,v,_,act⟩ := got
    rw [gen_index hs] at act
    exact ⟨t,(t,i),1,_,.acquire,.cta,v,act.event⟩
  | use _ got =>
    obtain ⟨_,v,act⟩ := got
    have ev := act.event
    rw [consumer,Soft.wake_parity,gen_index hs] at ev
    exact ⟨u,_,1,_,.acquire,.cta,v,ev⟩

end Lachesis.FA4SplitContext.Tile.KV
