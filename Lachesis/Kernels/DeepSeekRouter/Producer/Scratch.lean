import Kernels.DeepSeekRouter.Producer.Cuts
import Kernels.DeepSeekRouter.Producer.Count

/-! # Initializing 512 count words

Row zero clears the lower half. For a one-token call it also clears
the upper half. Otherwise row one clears the upper half. Later rows
bypass the loop. The four-way unrolled loop is never entered. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j c : Nat} {rs : Acts}

def during (t : S.Thread) (k : KLaunch) (c : Nat) : Regs :=
  (43,slot t)::(45,rows k*256)::(49,512)::(50,Arr.scratch.addr k)::inputs t (rows k) c

private theorem addressTest (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i 39 46 1 (inputs t (rows a.ℓ) c) rs) :
    W T g i 53 (if slot t < 512 then 60 else 99) 1 (during t a.ℓ c)
      (rs ++ countArgs (S := S) g a.ℓ t) := by
  obtain ⟨hr,hi⟩ := limits H ht
  have hn := H.contract.tokens.2
  have p := p.get H ht 8 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (rfl : field a.ℓ 8 8 = Arr.scratch.addr a.ℓ)
  producer_alu p 1
  have p := p.pin (pointer_ne H .scratch)
  have p := p.branch rfl site_ok rfl
  producer_alu p 2
  have p := p.pin (w := slot t) (by rw [a_mad,a_mov]; unfold slot; omega)
  producer_alu p 2
  have p := p.pin (w := rows a.ℓ*256) (by rw [a_mul,a_mov,a_mov]; omega)
  have p := p.get H ht 100 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.shape.2
  have p := p.get H ht 124 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.sharedExperts.1
  producer_alu p 4
  have p := p.pin (w := if slot t < 512 then 0 else 1) (by
    change AluOp.apply (.setp .ge 32 true) [slot t,512] = _
    rw [a_ges,toInt_small (by decide),toInt_small (by unfold slot; omega)]
    unfold ind; split_ifs <;> omega)
  have p := p.branch rfl site_ok rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append] at p
  have p := p.keep (during t a.ℓ c)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  split <;> simp_all only [↓reduceIte] <;> exact p

private theorem count (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i 53 60 1 (during t a.ℓ c) rs) (hs : slot t < 512) :
    W T g i 63 70 1 ((61,0)::(59,if rows a.ℓ = 1 then 1 else 0)::during t a.ℓ c) rs := by
  have ⟨hlo,hhi⟩ := H.contract.tokens
  obtain ⟨hr,hi⟩ := limits H ht
  producer_alu p 6
  have p := p.alu rfl site_ok rfl rfl (Count.div_unspec _ (by omega) (by omega))
  producer_alu p 1
  have p := p.pin (Count.last_rows hlo hhi hs (by unfold slot; omega))
  producer_alu p 2
  have p := p.pin (w := 0) (by
    split <;> rfl)
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def iteration (k : KLaunch) (t : S.Thread) (c ix last counter : Nat) : Regs :=
  (43,ix)::(45,rows k*256)::(50,Arr.scratch.addr k)::(59,last)::(64,counter)::inputs t (rows k) c

private theorem once (H : History g S a b) {ix last counter : Nat}
    (p : W T g i j 74 1 (iteration a.ℓ t c ix last counter) rs) (hi : ix < 512) :
    let next := AluOp.apply (.add 32) [counter,1]
    let test := AluOp.apply (.setp .ne 32 true) [next,0]
    W T g i (j+8) (if test = 0 then 82 else 74) 1
      (iteration a.ℓ t c (ix+rows a.ℓ*256) last next) (rs ++ [(j+3,clear (S := S) a.ℓ t ix)]) := by
  have hn := H.contract.tokens.2
  have hal : 4 ∣ Arr.scratch.addr a.ℓ := (H.contract.arrays .scratch).2.1
  obtain ⟨hmem,hw⟩ := H.array_bytes .scratch t (.inr rfl)
    (off:=4*ix) (by decide : 0<4)
    (Nat.mod_eq_zero_of_dvd (dvd_add hal (dvd_mul_right _ _)))
    (by change _ ≤ 4*512; omega)
  producer_alu p 3
  have p := p.store rfl site_ok (by
    exact congrArg some (show ofInt 64 ((AluOp.apply (.add 64) [Arr.scratch.addr a.ℓ,
        AluOp.apply (.mulWide 32 true) [ix,4]] : Nat) + (0 : Int)) =
        Arr.scratch.addr a.ℓ + 4 * ix by
      rw [mulWide32 true (by omega) (by decide),Nat.mul_comm ix 4,a_add,
        Nat.mod_eq_of_lt hw,disp_zero hw])) rfl hmem
  producer_alu p 1
  have p := p.pin (w := ix+rows a.ℓ*256) (by rw [a_add]; omega)
  producer_alu p 2
  have p := p.branch rfl site_ok rfl
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem leave {ix n k : Nat} (hn : n < 2)
    (p : W T g i j 82 1 (iteration a.ℓ t c ix n k) rs) :
    W T g i (j+2) 99 1 (inputs t (rows a.ℓ) c) rs := by
  producer_alu p 1
  have p := p.pin (w := 1) (by
    rw [a_ltu,ind_one]; omega)
  have p := p.branch rfl site_ok rfl
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 900000 in
theorem scratch (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i 39 46 1 (inputs t (rows a.ℓ) c) rs) :
    W T g i (afterClear a.ℓ t) 99 1 (inputs t (rows a.ℓ) c)
      ((rs ++ countArgs (S := S) g a.ℓ t) ++ stores (S := S) a.ℓ t) := by
  have p := addressTest H ht p
  by_cases hs : slot t < 512
  · rw [ite_eq_left hs] at p
    have p := count H ht p hs
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    let n := if rows a.ℓ = 1 then 1 else 0
    let k := AluOp.apply (.neg 32) [AluOp.apply (.and 32) [AluOp.apply (.add 32) [n,1],3]]
    have p := p.keep (iteration a.ℓ t c (slot t) n k)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have p := once H p hs
    unfold k n at p
    by_cases he : rows a.ℓ = 1
    · rw [ite_eq_left he] at p
      have hix : slot t+rows a.ℓ*256 < 512 := by
        have h := limits H ht
        unfold slot
        omega
      have p := once H p hix
      have q := leave (by decide) p
      simp only [stores,afterClear,hs,he,↓reduceIte,List.append_assoc,List.cons_append,List.nil_append] at q ⊢
      exact q
    · rw [ite_eq_right he] at p
      have q := leave (by decide) p
      simp only [stores,afterClear,hs,he,↓reduceIte,List.append_nil] at q ⊢
      exact q
  · rw [ite_eq_right hs] at p
    rw [afterClear,ite_eq_right hs,stores,ite_eq_right hs,List.append_nil]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.Router.Producer
