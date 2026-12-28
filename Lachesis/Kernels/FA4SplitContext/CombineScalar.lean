import Kernels.FA4SplitContext.CombineRow
import Kernels.FA4Causal.Lanes

/-! # Projecting a single output column through the packed arithmetic -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec
open FA4Causal (G Half)
open Lachesis.Float (f32)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b h e k w x y u v : Nat} {L : Type} {B : Inputs L}

theorem word_lt (H : History c S p f a) (addr : Nat) : word H addr < 2^32 := by
  rw [word]
  split
  · next pub =>
      obtain ⟨_,ls,bs,read,_⟩ := pub.choose_spec
      have len : ls.length = 4 := (mapM_getElem? bs).1.trans List.length_range
      have bits : ∀ l ∈ ls.map (none,·), (H.X.space l).bits = 8 := by
        intro l hl
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
        rw [H.graph.space]; rfl
      rcases (read _).mpr rfl with ⟨obj,_⟩|⟨⟨_,eq,fit⟩,_⟩
      · cases obj
      cases eq
      rw [width_sum bits,List.length_map,len] at fit
      exact fit
  decide

def channel (x y e : Nat) := bits (if e%4 < 2 then x else y) (32*(e%2)) 32

theorem channel_words {u : Nat → Nat} (lt : ∀ j, u j < 2^32) (e : Nat) :
    channel (halves u 0 % 2^64) (halves u 2 % 2^64) e = u (e%4) := by
  have r : e%4=0 ∨ e%4=1 ∨ e%4=2 ∨ e%4=3 := by omega
  have h0 := lt 0
  have h1 := lt 1
  have h2 := lt 2
  have h3 := lt 3
  rcases r with r|r|r|r <;>
    rw [channel,show e%2 = e%4%2 by omega,r] <;>
    norm_num [bits,halves] <;> omega

theorem PairAdd.one (hw : w < 2^32) (h : PairAdd w x u y) (hi : i < 2) :
    ∃ p, G .mul [w,bits x (32*i) 32] p ∧
      G .add [bits u (32*i) 32,p] (bits y (32*i) 32) := by
  obtain ⟨p,m,a⟩ := h
  have prod := FA4Causal.V.two m hi
  have pack : bits ((AluOp.pack 32).apply [w,w]) (32*i) 32 = w := by
    have hp := FA4Causal.V.pack_parts
      (show (AluOp.pack 32).gives [w,w] ((AluOp.pack 32).apply [w,w]) from
        (gives_apply rfl).mpr rfl)
    rw [Nat.mod_eq_of_lt hw] at hp
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact hp.1
    · exact hp.2
  simp only [List.map_cons,List.map_nil,pack] at prod
  exact ⟨_,prod,FA4Causal.V.two a hi⟩

theorem Accum.step (p : Accum B (k+1) x y) (hw : B.weight k < 2^32)
    (go : skipPair (B.weight k) = 0) (e : Nat) :
    ∃ u v t, Accum B k u v ∧ G .mul [B.weight k,channel (B.lo k) (B.hi k) e] t ∧
      G .add [channel u v e,t] (channel x y e) := by
  rw [Accum,if_pos go] at p
  obtain ⟨u,v,acc,lo,hi⟩ := p
  simp only [channel]
  split
  · obtain ⟨t,m,a⟩ := lo.one hw (Nat.mod_lt e (by decide))
    exact ⟨u,v,t,acc,m,a⟩
  obtain ⟨t,m,a⟩ := hi.one hw (Nat.mod_lt e (by decide))
  exact ⟨u,v,t,acc,m,a⟩

theorem Rounded.scalar (p : Rounded B k x y) (pos : 0 < k) (e : Nat) :
    ∃ u v, Accum B k u v ∧ Half (channel u v e) (component x y e) := by
  rw [Rounded,if_neg pos.ne'] at p
  obtain ⟨u,v,acc,lo,hi⟩ := p
  obtain ⟨l0,l1,lx⟩ := FA4Causal.V.halves lo
  obtain ⟨h0,h1,hy⟩ := FA4Causal.V.halves hi
  refine ⟨u,v,acc,?_⟩
  unfold channel component
  rcases show e%2 = 0 ∨ e%2 = 1 by omega with t|t <;> rw [t] <;> split <;>
    simp only [Nat.mod_eq_of_lt lx,Nat.mod_eq_of_lt hy]
  · exact l0
  · exact h0
  · exact l1
  · exact h1

end Lachesis.FA4SplitContext.Combine
