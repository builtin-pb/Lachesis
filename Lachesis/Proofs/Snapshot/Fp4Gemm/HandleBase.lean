import Proofs.Snapshot.Fp4Gemm.HandleWhere
import Proofs.Snapshot.Fp4Gemm.StallAlloc
import Proofs.Snapshot.Fp4Gemm.HandleStops

/-! # The base is 0

An even CTA's allocation waited for 512 free columns of 512, so it took column 0. An odd one's read the byte its pair's even
CTA hands over, whose every write in the view is an allocation's: 1, for base 0, or the 0 that empties it. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {t s : Thread ℓ} {k m g : Nat} {c : Slot} {r : StepOut Loc} {e : E}

/-- The record of a performing lane that waited for room has base 0. -/
theorem room_zero (v : View ℓ runs G) {b : Nat} {x : Val} (fit : x.fits b 16) (row : (runs t)[k]? = some r) (wait : r.own[2]? = some (ask t.1.val b x))
    (pos : v.name e = .own t k 2 0) : b = 0 := by
  have ev := v.index.own pos row (by rw [wait]; rfl)
  have ans := v.admitted.waitsSatisfied e _ (by rw [Exec.acc?,ev]; rfl) rfl
  exact fits_first fit (by simpa [Op.answers,Op.mapR] using ans)

/-- An allocation that writes the byte or the word is its lane 0's. -/
theorem Allots.leads (A : Allots v wins s k r) (h : Host ℓ) {l : Loc} (hit : Touch r l true) (what : (∃ u o, l = octet u o) ∨ ∃ u, l = .hand u) :
    ((v.run s).st (k+1)).fault = false ∧ s.2.val = 0 := by
  have good := heads_touch rfl A.took A.clean hit
  obtain ⟨alone,all⟩ := h.grant good A.took
  refine ⟨good,?_⟩
  rcases hit with ⟨hs,ha,m,wr⟩ | ⟨hu,_⟩
  · obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    have lane := (all (k := p) (j := j) (by rw [hp]; exact hj) wr m (by rcases what with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Warp.env_meet])).2.1
    have := A.warp; unfold kind at this; split_ifs at this <;> omega
  · rw [alone] at hu; cases hu

section
variable (R : Reach v live) (K : Kept v) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v)
include R n h won steps fetch

include K in
/-- What is ever written in a hand-over byte. -/
theorem hand_writes {u : Nat} (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (.hand u)) :
    ∃ s k st x, G.ev e = .own s (s,k) st (.acc ⟨[.hand u],.write (.strong .relaxed .cluster) x⟩) ∧ x ≤ 1 := by
  obtain ⟨s,k,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  have le : k ≤ live s := by
    by_contra! lt
    obtain ⟨_,_,_,bad⟩ := R.stray e s k _ pos lt wr at_
    cases bad
  have A := allots R n h won steps fetch le row hit (.inr ⟨u,rfl⟩)
  obtain ⟨alone,all⟩ := h.grant (A.leads h hit (.inr ⟨u,rfl⟩)).1 A.took
  obtain ⟨st,j,a,hx,wrs,mem,_,ev⟩ := staged_write v row alone pos wr at_
  obtain ⟨-,-,g⟩ := all hx wrs mem (by simp [Warp.env_meet])
  cases g with
  | cell away => exact ((away u).2.1 rfl).elim
  | set even fit wait =>
    obtain ⟨q,hq⟩ := K ev wr (by rw [Exec.strong,Exec.scope?,Exec.acc?,ev]; rfl) (k' := 2) (j' := 0) (by decide)
      (by rw [ownAt,row,Option.bind_some,wait]; rfl)
    obtain rfl := room_zero v fit row wait hq
    exact ⟨s,k,_,1,ev,le_rfl⟩
  | clear => exact ⟨s,k,_,0,ev,by decide⟩
  | save _ mem => obtain ⟨_,_,e⟩ := mem_bytes.mp mem; cases e

include K in
/-- A one-byte read of the byte that does not see 0 sees 1. -/
theorem hand_read {u st n' : Nat} {o : Strength Rd} {q : Use .thread} (ev : G.ev e = .own t (t,k) st (.acc ⟨[.hand u],.read o q (.num n')⟩))
    (pos : 0 < n') : n' = 1 := by
  have reads : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fp : G.fp e = [.hand u] := by rw [Exec.fp,ev]; rfl
  have val : G.rv e = .num n' := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total e (.hand u) reads (by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl)
  obtain ⟨wr,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  by_cases init : G.IsInit w
  · obtain ⟨fpw,_,zero⟩ := hand_init v init atW
    have := val.symm.trans (hand_value v rf fp fpw zero (by decide))
    injection this; omega
  obtain ⟨t',k',st',x,hw,le⟩ := hand_writes R K n h won steps fetch wr init atW
  have := val.symm.trans (hand_value v rf fp (by rw [Exec.fp,hw]; rfl) (by simp [Exec.wv,Exec.acc?,hw,Op.mapR]) (show x < 256 by omega))
  injection this; omega

include K in
/-- **A live allocation of a lane 0 has base 0**, and stores the address 0. -/
theorem base_zero (A : Allots v wins t k r) (row : (runs t)[k]? = some r) (lt : k < live t) (zero : t.2.val = 0)
    (good : ((v.run t).st (k+1)).fault = false) : r.own[if rank t = 0 then 7 else 3]? = some (save t.1.val 0) := by
  have lead : t.2.val % 32 = 0 := by rw [zero]
  have rk := rank_lt t
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with even | odd
  · obtain ⟨mt,b,x,_,_,_,_,cells,more,_,_,fit,rfl⟩ := h.grant0 good lead even A.took
    obtain ⟨q,hq⟩ := R.whole t k lt 2 0 _ (by rw [ownAt,row]; rfl)
    obtain rfl := room_zero v fit row rfl hq
    rw [ite_eq_left even]; rfl
  · obtain ⟨mt,b,_,_,rfl⟩ := h.grant1 good lead odd A.took
    have occ : ownAt runs t k 2 0 = some (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩) := by
      rw [ownAt,row]; rfl
    obtain ⟨q,hq⟩ := R.whole t k lt 2 0 _ occ
    have one := hand_read R K n h won steps fetch (v.index.own hq row (by simpa [ownAt,row] using occ)) (Nat.succ_pos b)
    obtain rfl : b = 0 := by omega
    rw [ite_eq_right (by omega)]; rfl

/-- A write of the word is the store of its CTA's lane 0. -/
theorem word_store {u j : Nat} (hj : j < 4) (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (word' u j)) : ∃ (s : Thread ℓ) (k st : Nat) (r : StepOut Loc) (b : Nat),
    Allots v wins s k r ∧ s.2.val = 0 ∧ s.1.val = u ∧ st = (if rank s = 0 then 7 else 3) ∧ v.name e = .own s k st 0 ∧
      G.ev e = .own s (s,k) st (.acc ⟨bytes u hand 4,.write .weak (unitCols*b)⟩) := by
  obtain ⟨s,k,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  have le : k ≤ live s := by
    by_contra! lt
    obtain ⟨o,lo,_,bad⟩ := R.stray e s k _ pos lt wr at_
    have := (octet_inj.mp bad).2
    have : hand = 104 := rfl
    omega
  have A := allots R n h won steps fetch le row hit (.inl ⟨_,j,hj,rfl,rfl⟩)
  obtain ⟨good,zero⟩ := A.leads h hit (.inl ⟨_,_,rfl⟩)
  obtain ⟨alone,all⟩ := h.grant good A.took
  obtain ⟨st,j',a,hx,wrs,mem,name,ev⟩ := staged_write v row alone pos wr at_
  obtain ⟨rfl,-,g⟩ := all hx wrs mem (by simp [Warp.env_meet])
  generalize eq : word' u j = l at g
  cases g with
  | save stage mem =>
    subst eq
    obtain rfl := (octet_mem.mp mem).1
    exact ⟨s,k,st,r,_,A,zero,rfl,stage,name,ev⟩
  | cell away => exact ((away u).2.2 _ eq.symm).elim
  | _ => cases eq

/-- **The word is written once.** -/
theorem word_write {u j : Nat} {f : E} (hj : j < 4) (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (word' u j)) (wr' : G.Writes f) (real' : ¬G.IsInit f)
    (at' : G.In f (word' u j)) : e = f := by
  obtain ⟨s,k,_,_,_,⟨⟨c,hc,spot⟩,_,_,_,_⟩,zero,cta,rfl,name,_⟩ := word_store R n h won steps fetch hj wr real at_
  obtain ⟨s',k',_,_,_,⟨⟨c',hc',spot'⟩,_,_,_,_⟩,zero',cta',rfl,name',_⟩ := word_store R n h won steps fetch hj wr' real' at'
  obtain rfl : s = s' := Prod.ext (Fin.ext (cta.trans cta'.symm)) (Fin.ext (zero.trans zero'.symm))
  obtain rfl : k = k' := (sorted_index (tape_sorted s (wins s)) hc hc').2.mp (spot.trans spot'.symm)
  exact v.index.inj (name.trans name'.symm)
end

end Lachesis.Fp4
