import Kernels.SpeculativeTree.FineMeet
import Kernels.SpeculativeTree.FineLocal

/-! # The second warp reduction on residuals

A lane without a source keeps its word. Every lane whose entire
interval lies inside the warp holds the indicated balanced sum. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base weights balanced_le residual_le sum_word)

def subtotal (r : Nat → Nat) (c : Nat) : Nat → Nat → Nat
  | 0,u => balanced r 2 (base c u)
  | i+1,u =>
    if u%32+2^i < 32 then fp .add (subtotal r c i (u+2^i)) (subtotal r c i u)
    else subtotal r c i u

theorem subtotal_le {r : Nat → Nat} (hr : ∀ z, r z ≤ 0x7f800000) (c i u : Nat) :
    subtotal r c i u ≤ 0x7f800000 := by
  induction i generalizing u with
  | zero => exact balanced_le hr _ _
  | succ i ih =>
    rw [subtotal]
    split
    · exact (sum_word (ih _) (ih _)).1
    exact ih _

theorem subtotal_exact {r : Nat → Nat} (hr : ∀ z, r z ≤ 0x7f800000) (c i u : Nat)
    (hu : u%32+2^i ≤ 32) :
    subtotal r c i u = balanced r (i+2) (base c u) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ] at hu
    have hp := Nat.two_pow_pos i
    have hc : (u+2^i)%32 = u%32+2^i := by
      rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2^i < 32),Nat.mod_eq_of_lt (by omega)]
    rw [subtotal,ite_eq_left (by omega),ih _ (by rw [hc]; omega),ih _ (by omega),
      (sum_word (balanced_le hr _ _) (balanced_le hr _ _)).2.1,
      show i+1+2=i+2+1 by omega]
    conv_rhs => rw [balanced]
    rw [show base c (u+2^i) = base c u+2^(i+2) by rw [pow_add]; unfold base; omega]

private theorem source (u k : Nat) (hk : k < 32) :
    shflSrc .down (u%32) k 31 =
      if u%32+k < 32 then (u%32+k,true) else (u%32,false) :=
  (by decide +kernel : ∀ l < 32, ∀ d < 32, shflSrc .down l d 31 =
      if l+d < 32 then (l+d,true) else (l,false)) _ (Nat.mod_lt _ (by decide)) k hk

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a dst flag delta k c : Nat} {r : Nat → Nat}

private theorem guard_add (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) finalText.line 681 0)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (some (flag,true),.alu Chunk.add dst [.reg dst,.reg a]))
    {u v f : Nat} (hv : b.lookup a = some v) (hu : b.lookup dst = some u)
    (hf : b.lookup flag = some f) (hu' : u ≤ 0x7f800000) (hv' : v ≤ 0x7f800000) :
    T.Walk i (j+1) (pc+1) m ((dst,if f=0 then u else fp .add u v)::b) rs := by
  have l := p.here.fetch h hp hc
  by_cases h0 : f = 0
  · obtain ⟨can,after⟩ := Flow.skip l (by rw [p.here.guard hf,h0]; rfl)
    obtain ⟨hr,hz⟩ := after _ _ (T.valid ⟨_,_,can⟩)
    rw [ite_eq_left h0]
    refine ⟨p.path.silent (p.live h hp) hr,?_⟩
    rw [hz]
    refine ⟨p.here.next.pc,p.here.mt,?_,trivial⟩
    intro a w hw
    rw [List.lookup_cons] at hw
    split at hw
    next he =>
      obtain rfl := beq_iff_eq.mp he
      cases hw
      exact p.here.kn hu
    exact p.here.kn hw
  · have on_ : Guard.eval (S.prog.env t) (T.state j) (some (flag,true)) = some true := by
      rw [p.here.guard hf]; simp [h0]
    have hvv : vals 0 b [.reg dst,.reg a] = some [u,v] := by simp [vals,opd,hu,hv]
    have can : Can (S.prog.env t) (T.state j) (.alu Chunk.add dst [.reg dst,.reg a]) :=
      alu_can h p.here hvv rfl (AluOp.gives_f32_apply .add .rn false false _)
    have ht := Flow.took l on_ (T.valid (can.valid l on_))
    obtain ⟨eq,w,hw,hz⟩ := alu_did h p.here hvv rfl ht
    rw [ite_eq_right h0]
    rw [(sum_word hu' hv').2.2 _ hw] at hz
    exact ⟨p.path.silent (p.live h hp) eq,hz⟩

theorem reduce (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) finalText.line 681 0)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc =
      (none,.shfl .down dst flag (.reg a) (.reg delta) (.reg 285) (.reg 286)))
    (hp' : Nat.blt (pc+1) 681 = true)
    (hc' : finalText.line (pc+1) = (some (flag,true),.alu Chunk.add dst [.reg dst,.reg a]))
    (hr : ∀ z, r z ≤ 0x7f800000) (hk : k < 5)
    (agree : OffersAt (S:=S) t m pc (fun l => subtotal r c k (32*(t.2.2.val/32)+l)) allow)
    (ha : b.lookup a = some (subtotal r c k t.2.2.val))
    (hd : b.lookup delta = some (2^k)) (hb : b.lookup 285 = some 31)
    (hm : b.lookup 286 = some full) (hne : a ≠ flag ∧ a ≠ dst ∧ dst ≠ flag) :
    ∃ u v w, T.Walk i (j+2) (pc+2) (m+1)
      ((dst,subtotal r c (k+1) t.2.2.val)::(flag,v)::(dst,w)::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc (subtotal r c k t.2.2.val) u)]) := by
  let tid := t.2.2.val
  let v := subtotal r c k tid
  let ok := decide (tid%32+2^k < 32)
  let w := if ok then subtotal r c k (tid+2^k) else v
  have bound : 2^k < 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have src : let q := shflSrc .down (tid%32) (2^k) 31
             subtotal r c k (32*(tid/32)+(q.1%32)) = w ∧ q.2 = ok := by
    rw [source _ _ bound]
    unfold w ok
    split <;> rename_i h
    · simp only [h,decide_true,↓reduceIte,Nat.mod_eq_of_lt h]
      rw [show 32*(tid/32)+(tid%32+2^k) = tid+2^k by omega]
      exact ⟨rfl,trivial⟩
    · simp only [h,decide_false,Nat.mod_mod]
      rw [show 32*(tid/32)+tid%32 = tid by omega]
      exact ⟨rfl,trivial⟩
  have hv : v ≤ 0x7f800000 := subtotal_le hr _ _ _
  have hw : w ≤ 0x7f800000 := by unfold w; split <;> exact subtotal_le hr _ _ _
  obtain ⟨u,p⟩ := shfl p h hp hc (v:=v) (delta:=2^k) (bound:=31) (ok:=ok) (w:=w)
    ha hd hb hm (hv.trans_lt (by decide)) agree src
  have p := guard_add p h hp' hc' (v:=v) (u:=w) (f:=if ok then 1 else 0)
    (by simp only [List.lookup_cons,show (a == flag) = false by simp [hne.1],
      show (a == dst) = false by simp [hne.2.1],ha]; rfl)
    (by simp only [List.lookup_cons,show (dst == flag) = false by simp [hne.2.2],
      beq_self_eq_true]) (by simp) hw hv
  have he : (if (if ok then 1 else 0 : Nat) = 0 then w else fp .add w v) =
      subtotal r c (k+1) tid := by
    rw [subtotal]
    unfold w ok
    by_cases hv : tid%32+2^k < 32 <;> simp [hv,v]
  rw [he] at p
  exact ⟨u,_,_,p⟩

end Lachesis.SpeculativeTree.Fine
