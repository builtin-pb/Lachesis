import Proofs.Router.Scores

/-!
# Reading back the selected experts, PCs 458–614

TopK is eight. The code takes the eight-way unrolled case, bypassing
both loops. At test n, lane n loads its own saved index and every other
lane skips the load. The first eight lanes read a sigmoid word indexed
by that saved result. Even a key carrying a NaN cannot address past
the combined shared arrays. Every other lane contributes zero.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {flag id pc n x : Nat} {b : Regs}

private def scanRegs (y : Challenge ℓ d) (flag id : Nat) : Regs :=
  (398,id)::(402,524288+4*(y.t.2.val%32))::(403,0)::(439,0)::(251,8)::routeRegs y flag

private def Recovered (y : Challenge ℓ d) (n id : Nat) : Prop :=
  id ≤ 287 ∧ if y.t.2.val%32 < n then Stored y.rs y.rs.length (localWord y.t (y.t.2.val%32)) id
    else id = 0

private theorem begin_scan (h : Point y 458 31 14 91 ((251,8)::routeRegs y flag)) :
    Point y 544 31 14 91 (scanRegs y flag 0) := by
  router_alu h 2
  have h := h.branch (q := 461) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 4
  have loc : AluOp.apply (.add 64) [524288,AluOp.apply (.mulWide 32 false) [y.t.2.val%32,4]] =
      524288+4*(y.t.2.val%32) := by
    rw [mulWide32 false (by omega) (by decide),AluOp.apply]
    omega
  have h := h.pin loc
  router_alu h 2
  have h := h.branch (q := 541) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 2
  have h := h.branch (q := 544) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem equal_lane (q : Nat) (hn : n < 8) :
    AluOp.apply (.setp .ne 32 false) [q%32,n] = 0 ↔ q%32 = n := by
  simp only [AluOp.apply,Cmp.on,Bool.false_eq_true,↓reduceIte,
    Nat.mod_eq_of_lt (show q%32 < 2^32 by omega),Nat.mod_eq_of_lt (show n < 2^32 by omega)]
  simp only [Cmp.test,bne_iff_ne]
  split <;> omega

private theorem try_slot (n : Nat) (hn : n < 8) (h : Point y pc 31 14 91 b)
    (hi : Recovered y n id)
    (hc : instruction pc = (some (x,true),.bra (pc+2)))
    (hv : b.lookup x = some (AluOp.apply (.setp .ne 32 false) [y.t.2.val%32,n]))
    (hl : instruction (pc+1) = (none,.ld .weak (.sp .local) 4 [398] (.disp 402 64 0)))
    (hp : pc+1 < 692)
    (keep : (scanRegs y flag id).foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) :
    ∃ r, Recovered y (n+1) r ∧ Point y (pc+2) 31 14 91 (scanRegs y flag r) := by
  by_cases he : y.t.2.val%32 = n
  · have hb := h.branch (q := pc+1) (ε := 91) hc hv (by omega) (by omega)
      (ite_eq_left ((equal_lane _ hn).2 he)) (by omega)
    obtain ⟨_,h402,h403,h439,h251,h5,h6,h8,h10,h13,h14,h17,h19,h20,h76,_⟩ := keep
    have loc : operand y b (.disp 402 64 0) = some (524288+4*(y.t.2.val%32)) := by
      change b.lookup 402 = some (524288+4*(y.t.2.val%32)) at h402
      simp only [operand,TState.val,h402]
      change some (ofInt 64 (↑(524288+4*(y.t.2.val%32) : Nat)+(0 : Int))) = _
      rw [Option.some.injEq,Int.add_zero,ofInt_natCast]
      omega
    obtain ⟨r,⟨hr,hs⟩,hh⟩ := hb.indexStored hl loc hp (by omega) (y.t.2.val%32) (by omega) rfl
    exact ⟨r,⟨hr,by rw [ite_eq_left (by omega)]; exact hs⟩,
      hh.keep ⟨rfl,h402,h403,h439,h251,h5,h6,h8,h10,h13,h14,h17,h19,h20,h76,trivial⟩⟩
  · have hb := h.branch (q := pc+2) (ε := 91) hc hv (by omega) (by omega)
      (ite_eq_right fun hz => he ((equal_lane _ hn).1 hz)) (by omega)
    refine ⟨id,?_,hb.keep keep⟩
    unfold Recovered at *
    simpa only [show y.t.2.val%32 < n+1 ↔ y.t.2.val%32 < n by omega] using hi


private theorem scan (h : Point y 544 31 14 91 (scanRegs y flag 0)) :
    ∃ r, Recovered y 8 r ∧ Point y 608 31 14 91 ((398,r)::(251,8)::routeRegs y flag) := by
  have hi : Recovered y 0 0 := by simp [Recovered]
  router_alu h 1
  obtain ⟨r,hi,h⟩ := try_slot (flag := flag) 0 (by decide) h hi rfl rfl rfl (by decide)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  iterate 7
    router_alu h 2
    obtain ⟨r,hi,h⟩ := try_slot (flag := flag) _ (by decide) h hi rfl rfl rfl (by decide)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  router_alu h 2
  have h := h.branch (q := 608) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  exact ⟨_,hi,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem sigmoid_load
    (h : Point y 611 31 14 91 ((398,id)::(251,8)::routeRegs y flag)) (hi : id ≤ 287) :
    ∃ v, SharedRead y id v ∧ Point y 615 31 14 91 ((472,v)::(398,id)::(251,8)::routeRegs y flag) := by
  router_alu h 3
  have ha := shared_address (base := 0) (p := id) (by omega)
  rw [Nat.zero_add] at ha
  have he := shared_bytes y.decoded y.hc.cluster y.t (p := id) (by omega)
  rw [← ha] at he
  obtain ⟨v,hv,h⟩ := h.loadWith rfl rfl (by decide) (by decide) he (P := SharedRead y id)
    (fun _ _ hw _ _ hi hv => ⟨.shared (by omega) (hw (by decide)),_,_,hi,hv⟩)
  exact ⟨v,hv,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem routed_lane (q : Nat) :
    AluOp.apply (.setp .ge 32 true) [q%32,8] = 0 ↔ q%32 < 8 := by
  rw [setp_s32 (by omega) (by decide)]
  simp only [Cmp.test,decide_eq_true_eq,Int.ofNat_le]
  split <;> omega

/-- The lane's contribution is the shared word indexed by its own
saved expert ID. Lanes outside the selected eight contribute zero. -/
theorem saved_reads (h : Point y 458 31 14 91 ((251,8)::routeRegs y flag)) :
    ∃ id v, id ≤ 287 ∧
      (if y.t.2.val%32 < 8 then
        Stored y.rs y.rs.length (localWord y.t (y.t.2.val%32)) id ∧ SharedRead y id v
       else id = 0 ∧ v = 0) ∧
      Point y 615 31 14 91 ((472,v)::(398,id)::(251,8)::routeRegs y flag) := by
  obtain ⟨id,⟨hi,hs⟩,h⟩ := scan (begin_scan h)
  router_alu h 2
  by_cases hl : y.t.2.val%32 < 8
  · have h := h.branch (q := 611) (ε := 91) rfl rfl (by decide) (by decide)
      (ite_eq_left ((routed_lane _).2 hl)) (by decide)
    obtain ⟨v,hv,h⟩ := sigmoid_load (y := y) (flag := flag)
      (h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) hi
    exact ⟨id,v,hi,by rw [ite_eq_left hl] at hs ⊢; exact ⟨hs,hv⟩,h⟩
  · have h := h.branch (q := 615) (ε := 91) rfl rfl (by decide) (by decide)
      (ite_eq_right (mt (routed_lane _).1 hl)) (by decide)
    exact ⟨id,0,hi,by rw [ite_eq_right hl] at hs ⊢; exact ⟨hs,rfl⟩,
      h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

#print axioms saved_reads

end Lachesis.Router
