import Kernels.SparseAttention.MemoryRegion
import Kernels.SparseAttention.MemoryCell

/-! # Excluding other data sites in the probability buffer -/

namespace Lachesis.SparseAttention.Memory
open Front Layout

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {n i j w p I h z c s u g b : Nat} {e : H.E} {tick : Option MbOp} {S : Cursor}
    {r : Rec} {op : AsyncOp} {rot : Bool}

theorem Occurs.issued (at_ : Occurs H e t n r) (shape : r.own = [[.issue op]]) :
    H.X.issueOf e ≠ none := by
  cases at_ with
  | @own p j _ _ hr => rcases p with _|p <;> rcases j with _|j <;> simp [shape] at hr
  | unit he _ _ _ => rw [Exec.issueOf,he];nofun

theorem Matrix.head (a : Matrix t w p I S tick r) : ∃ op, r.own = [[.issue op]] := by
  cases a with
  | commit _ ev | load _ ev | copy _ ev | rotary _ _ ev | main _ _ _ ev | product _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    exact ⟨_,rfl⟩

theorem low (hs : s < 3) (hj : j < 64) (he : i < 576) (hy : u < 2) :
    kv s j i u < 204800 := by
  by_cases small : i < 512
  · have := main_range (s := s) hj small hy
    omega
  · exact (rotary_range hj (by omega) he hy).2

theorem key_low (hs : s < 3) (hi : i < 18) (hit : sm c z ∈ keys b s i) : z < 204800 := by
  obtain ⟨_,_,hj,_,he,_,hy,rfl,_⟩ := keys_byte hi hit
  exact low hs hj he hy

private theorem no_qk {x : Option AsyncOperand} {wr : Bool}
    (hi : i < 18) (hs : s < 3) (big : 221184 ≤ z)
    (ev : Effect none r (Tree.qk b s i .done)) (hit : Piece r (sm c z) x wr) : False := by
  obtain ⟨_,_,_,_,rfl⟩ := ev
  rcases hit.product with ⟨rect,_⟩|⟨key,_⟩|⟨dst,_⟩|⟨dst,_⟩
  · exact no_rectangle rect
  · have := key_low hs hi key;omega
  · exact no_dst dst
  · exact no_dst dst

theorem Actual.high (clock : Bank.Clock H) (a : Actual H e t n r S tick)
    (hit : H.X.In e (sm c z)) (lo : 221184 ≤ z) (hi : z < 229376) :
    Consumed H.runs t S tick r ∨
    ∃ w p I j u i, wp t=8 ∧ elected t ∧ Visit k t.1 0 0 (tasks k H.runs t.1) w p I ∧
      j < tiles k w ∧ u < 2 ∧ i < 4 ∧ S = block 229552 (I+j+1) (2*i+u) ∧
      Effect none r (Tree.pv t.1 ((I+j)%3) u i (j != 0 || i != 0) .done) ∧
      sm c z ∈ probs t.1 i ∧ UnitOf H e t n (.mma (128*u) (64,256) true) (some .src) false := by
  rcases a.site with ⟨hw,el,w,p,I,v,matrix⟩|⟨lowW,highW,_,w,p,I,_,j,_,_,g,hg,i,hi',ev⟩|
      ⟨_,hl,_,w,p,I,_,j,_,g,hg,_,ev⟩|lane
  · obtain ⟨_,shape⟩ := matrix.head
    obtain ⟨x,wr,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued shape)
    have h := mem.piece
    cases matrix with
    | @commit _ _ _ _ _ o phase _ ev =>
      obtain ⟨ht,_,_,_,rfl⟩ := ev
      obtain ⟨_,_,tag,_⟩ := clock.tag (a.here (.arrive o phase 0) ht.symm)
      have lowB : 229376 ≤ o := by
        have := tag.word.1
        simp only [MbOp.offset] at this
        omega
      obtain ⟨st,hs,b,hb,hfp,_⟩ := h
      obtain rfl := List.mem_singleton.mp hs
      obtain rfl := List.mem_singleton.mp hb
      exact (no_bar lowB hi hfp).elim
    | load hi' ev =>
      obtain ⟨_,_,_,_,rfl⟩ := ev
      rcases h.tile with ⟨src,_⟩|⟨bank,_⟩|bar|⟨pad,_⟩
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp src
        exact (host_ne_high (by omega) eq).elim
      · obtain ⟨_,_,hj,_,he,_,hy,rfl,_⟩ := bank_byte hi' bank
        have := low (s := (I+1)%3) (by omega) hj he hy
        omega
      · exact (no_bar (by unfold Box.qbar;split <;> omega) hi bar).elim
      · contradiction
    | copy hi' ev =>
      rcases h.copy ev with ⟨key,_⟩|⟨rect,_⟩
      · have := key_low (by omega) hi' key
        omega
      · exact (no_rectangle rect).elim
    | rotary _ hi' ev => exact (no_qk (by omega) (by decide) lo ev h).elim
    | main _ hu hi' ev => exact (no_qk (by omega) (by omega) lo ev h).elim
    | @product _ j _ _ hj hu hi' ev =>
      have keep := ev
      obtain ⟨_,_,_,_,rfl⟩ := ev
      rcases h.product with ⟨prob,rfl,rfl⟩|⟨value,_⟩|⟨dst,_⟩|⟨dst,_⟩
      · exact .inr ⟨_,_,_,_,_,_,hw,el,v,hj,hu,hi',rfl,keep,prob,mem.fromIssue rfl⟩
      · obtain ⟨_,_,hr,_,he,_,hy,rfl,_⟩ := value_byte hi' hu value
        have := low (s := (I+j)%3) (by omega) hr (he.trans (show 512 < 576 by decide)) hy
        omega
      · exact (no_dst dst).elim
      · exact (no_dst dst).elim
  · obtain ⟨_,_,_,_,rfl⟩ := ev
    obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
    rcases mem.piece.tile with ⟨src,_⟩|⟨dst,_⟩|bar|⟨pad,_⟩
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp src
      exact (host_ne_high (by omega) eq).elim
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp dst
      obtain ⟨_,_,hj,_,he,_,hy,rfl,_⟩ := landed_byte (by omega) hg hi' (List.mem_filter.mp hq).1 eq
      have := low (s := (I+j)%3) (by omega) hj (he.trans (show 512 < 576 by decide)) hy
      omega
    · exact (no_bar (by unfold Box.target;omega) hi bar).elim
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp pad
      obtain ⟨_,_,hj,_,he,_,hy,rfl,_⟩ := landed_byte (by omega) hg hi' (List.mem_filter.mp hq).1 eq
      have := low (s := (I+j)%3) (by omega) hj (he.trans (show 512 < 576 by decide)) hy
      omega
  · have h := ev
    obtain ⟨_,_,_,_,rfl⟩ := ev
    obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
    rcases mem.piece.rotary h with ⟨_,⟨_,_,eq⟩,_⟩|⟨dst,_⟩
    · exact (host_ne_high (by omega) eq.symm).elim
    · obtain ⟨_,_,_⟩ := rotary_byte hl hg dst;omega
  · exact .inl lane

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Actual.high
