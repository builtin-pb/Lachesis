import Proofs.Router.Statement

/-!
# A positive token count alone is insufficient

The histogram initializer uses signed 32-bit global thread indices even
when the logits themselves are indexed with 64 bits. For the last block
of an 8,388,609-token batch, the first count store misses the allocation.
This proof uses the same parameter and shuffle analysis as the positive
theorem, through the first instruction with no valid continuation.
-/

namespace Lachesis.Router

open Front Flow

namespace Overflow

variable {ℓ : KLaunch} {d : KDecoded}

/- At the last block the signed test passes, the scalar loop runs
and the first word is 8 GiB before the start of the count tensor
plus the thread's byte offset. Check all 256 initial indices. -/
set_option maxHeartbeats 2000000 in
private theorem arithmetic :
    ∀ i : Fin 256,
      let idx := AluOp.apply (.madLo 32) [8388608,256,i.val]
      let stride := AluOp.apply (.mulLo 32) [8388609,256]
      AluOp.apply (.setp .ge 32 true) [idx,512] = 0 ∧
      Count.last idx stride 512 = 1 ∧
      AluOp.apply (.add 64) [2^34,AluOp.apply (.mulWide 32 true) [idx,4]] = 2^33 + 4*i.val := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem negative (y : Challenge ℓ d) (hg : ℓ.grid.1 = 8388609)
    (hp : ptr ℓ .counts = 2^34) (hf : fused ℓ = 0) (hc : y.t.1.val = 8388608) :
    Point y 72 1 0 0 [(59,2^33 + 4*y.t.2.val)] := by
  obtain ⟨_,_,h⟩ := correction_exact y
  obtain ⟨test,trip,addr⟩ := arithmetic ⟨y.t.2.val,y.threads⟩
  have h := h.arg rfl rfl (by decide) (by decide) 8 rfl
    (by decide) (by decide) (by decide) (by decide)
  have h := h.pin hp
  router_alu h 1
  have h := h.branch (q := 45) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
  have h : Point y 45 1 0 0 [(2,256),(3,8388609),(5,262144),(7,y.t.2.val),(19,8388608),
      (20,256),(37,2^34)] :=
    h.keep ⟨rfl,congrArg some hg,rfl,rfl,congrArg some hc,rfl,rfl,trivial⟩
  router_alu h 4
  have h := h.arg rfl rfl (by decide) (by decide) 124 rfl
    (by decide) (by decide) (by decide) (by decide)
  have h := h.pin hf
  router_alu h 4
  have h := (h.pin test).branch (q := 55) (ε := 0) rfl rfl (by decide) (by decide)
    rfl (by decide)
  router_alu h 6
  have hdiv (x : Nat) : (AluOp.div 32 false).gives [x,2147483904]
      (AluOp.apply (.div 32 false) [x,2147483904]) := by
    simp only [AluOp.gives,Count.div_unspec x (by decide : 256 ≤ 2147483904)
      (by decide),beq_self_eq_true]
  obtain ⟨v,hv,h⟩ := h.alu rfl rfl rfl ⟨_,hdiv _⟩ (by decide) (by decide)
  have hq (x v : Nat) (h : (AluOp.div 32 false).gives [x,2147483904] v) :
      v = AluOp.apply (.div 32 false) [x,2147483904] := by
    simpa only [AluOp.gives,Count.div_unspec x (by decide : 256 ≤ 2147483904)
      (by decide),beq_iff_eq] using h
  have h := h.pin (hq _ v hv)
  router_alu h 1
  have h := h.pin trip
  router_alu h 2
  have h := h.branch (q := 66) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 6
  exact h.keep ⟨congrArg some addr,trivial⟩


/-- Every address in the offending warp falls between the compiler's
globals and the sole allocation of this particular launch. -/
private theorem outside (hd : Decoded d) (c t : Nat) (ht : t < 256) :
    oversized.locate d c t (.sp .global) 4 (2^33 + 4*t) = none := by
  have hv : (d.vars oversized.dyn).locateIn (oversized.clusters) c t (.sp .global) 4 (2^33 + 4*t) = none := by
    simp only [Vars.locateIn,d.vars_locate _ (sp := .global) (by decide)]
    exact hd.global_miss _ _ _ (by omega)
  rw [KLaunch.locate,hv]
  change oversized.allocLoc 4 (2^33 + 4*t) = none
  cases h : oversized.allocLoc 4 (2^33 + 4*t) with
  | none => rfl
  | some l =>
    obtain ⟨k,A,hA,lo,_⟩ := allocLoc_byte h
    have hmem := List.mem_of_getElem? hA
    simp only [oversized,List.mem_singleton] at hmem
    subst A
    change 2^34 ≤ 2^33 + 4*t at lo
    omega

private theorem stuck (y : Challenge oversized d) (hc : y.t.1.val = 8388608) :
    y.active y.rs.length (y.tape.st y.rs.length).meets ∧ ¬Exited y.env (y.tape.st y.rs.length) := by
  obtain ⟨s,hs,hr⟩ := negative y rfl (by decide +kernel) (by decide +kernel) hc
  obtain ⟨i,he,hi,_,ha,_⟩ := hs.position
  have hl : y.env.code[72]? = some (none,.st .weak (.sp .global) 4 (.disp 59 64 0) [.imm 0]) :=
    y.fetch (by decide) rfl
  rw [← hs.place] at hl
  have last : i = y.rs.length := by
    apply hi.eq_of_not_lt
    intro h
    have hv := y.tape.step (List.getElem?_eq_getElem h)
    rw [he] at hv
    obtain ⟨fp,_,hb,_⟩ := valid_st hl hv
    have ht := y.threads
    have hadd : s.val y.env (.disp 59 64 0) = some (2^33 + 4*y.t.2.val) := by
      apply hr.operand y
      exact congrArg some (disp_zero (by omega : 2^33 + 4*y.t.2.val < 2^64))
    have hmiss : y.env.locate (.sp .global) 4 (2^33 + 4*y.t.2.val) = none :=
      outside y.decoded _ _ ht
    rw [TState.num_of_val hadd] at hb
    rw [Env.bytes,hmiss] at hb
    contradiction
  rw [← last,he,hs.count]
  exact ⟨ha,fun hx => by rw [show y.env.code[s.pc]? = none from hx] at hl; contradiction⟩

private theorem incomplete (hd : decodeKernelText text = .ok d) (hc : Launch oversized d) :
    ¬∃ runs, (oversized.prog d).Complete runs ∧ (oversized.prog d).Runs runs ∧
      ∃ (E : Type) (G : Exec (ids (Fin oversized.nctas × Fin oversized.nthreads) Nat Nat Loc) E),
        (oversized.prog d).Executes runs G ∧ G.Admitted := by
  rintro ⟨runs,done,hr,E,G,he,ha⟩
  have a : Audit oversized d runs runs G (fun _ => True) :=
    ⟨hd,hc,hr.1,fun _ => List.prefix_refl _,hr.later,hr.2.1,he,.inl ⟨ha,fun _ => trivial⟩⟩
  let t : Fin oversized.nctas × Fin oversized.nthreads :=
    (⟨8388608,by decide +kernel⟩,⟨0,by decide +kernel⟩)
  obtain ⟨y,hy,_,_,hx⟩ := a.follow_complete done t (fun y h => (Overflow.stuck y h).1)
  exact (Overflow.stuck y (by rw [hy])).2 hx

end Overflow

/-- At 8,388,609 tokens all tensor capacities, output index bounds, launch
geometry and parameter conditions in `Launch` hold. The signed histogram
pass has no complete admitted execution. Hence the launch is unsafe. -/
theorem oversized_unsafe :
    ∃ d, decodeKernelText text = .ok d ∧ Launch oversized d ∧ ¬Contract oversized d ∧
      ¬(oversized.prog d).Safe ∧
      ¬∃ runs, (oversized.prog d).Complete runs ∧ (oversized.prog d).Runs runs ∧
        ∃ (E : Type) (G : Exec (ids (Fin oversized.nctas × Fin oversized.nthreads) Nat Nat Loc) E),
          (oversized.prog d).Executes runs G ∧ G.Admitted := by
  obtain ⟨d,hd⟩ := decodes
  obtain ⟨hc,hn⟩ := oversized_launch hd
  have h := Overflow.incomplete hd hc
  exact ⟨d,hd,hc,hn,fun hs => h (realizable_of_safe hd hc hs),h⟩

#print axioms oversized_unsafe

end Lachesis.Router
