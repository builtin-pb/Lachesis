import Proofs.Snapshot.Fp4Gemm.OutputRecords

/-! # Which calls touch the array past the mbarriers

`Host.reaches`: the ring's loads, copies of factors and multiplies; the lanes that store or read the word that holds Tensor Memory's
address; and the stores and copies of the staging ring. All but the first stay in their own CTA. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u o : Nat} {w : Bool}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- A load touches what its address reaches. -/
theorem touched_load {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {l : L} {q : Strength Rd} {sp : Win} {k : Nat} {ds : List Nat} {a : Nat}
    (hit : Touch r l w) (run : Took e s (.ld q sp k ds (.imm a)) r z) : ∃ i < ds.length, ∃ j < k, e.locate sp 1 (a + i*k + j) = some l := by
  cases at_ : e.elems sp k ds.length a with
  | none =>
    obtain ⟨c,step⟩ := run
    simp [Instr.step,loadStep,TState.val,at_] at step
  | some ls =>
    obtain ⟨cs,_,_,rfl,_⟩ := Shape.load at_ run
    rcases hit with ⟨hs,ha,m,_⟩ | ⟨hu,_⟩
    · obtain rfl := List.mem_singleton.mp hs
      obtain ⟨⟨fp,c⟩,mem,eq⟩ := List.mem_map.mp ha
      cases eq
      exact Env.elems_loc at_ (List.of_mem_zip mem).1 m
    · cases hu

section
variable (h : Host ℓ) (far : 104 ≤ o)
include h far

theorem wait_near {q : Rd} {sc : Scope} {d b n : Nat} (fits : n + 8 ≤ 104 ∧ n % 8 = 0) (hit : Touch r (octet u o) w)
    (run : Took Eₜ s (wait q sc d (place (rank t) n) b) r z) : False := by
  obtain ⟨_,_,rfl,_⟩ := Shape.wait (h.mbar .own (by omega) fits.2) run
  rcases hit with ⟨hs,ha,m,_⟩ | ⟨hu,_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> cases List.mem_singleton.mp ha <;> (have := (octet_mem.mp m).2; omega)
  · cases hu

omit far in
theorem hand_near {d : Nat} (hit : Touch r (octet u o) w) (run : Took Eₜ s (.ld .weak (.sp .shared) 4 [d] (.imm (place (rank t) hand))) r z) : u = t.1.val ∧ o < 108 := by
  obtain ⟨i,hi,j,hj,at_⟩ := touched_load hit run
  have e : hand = 104 := rfl
  simp only [List.length_cons,List.length_nil] at hi
  rw [Nat.add_assoc,place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)] at at_
  have := octet_inj.mp (Option.some.inj at_); omega

omit far in
theorem alloc_near (hit : Touch r (octet u o) w) (run : Took Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z) : u = t.1.val ∧ o < 108 := by
  have e : hand = 104 := rfl
  rcases hit.alloc run rfl with at_ | ⟨j,hj,at_⟩
  · have := octet_inj.mp (Option.some.inj ((h.located (t := t) (o := hand) (k := 4) .own (by decide) (by decide) (by decide)).symm.trans at_)); omega
  · rw [place_add] at at_
    have := octet_inj.mp (Option.some.inj ((h.located (t := t) (o := hand + j) (k := 1) .own (by omega) (Nat.mod_one _) (Nat.mod_one _)).symm.trans at_)); omega

omit far in
theorem store_near {i x y : Nat} (hi : i < 4) (hit : Touch r (octet u o) w) (run : Took Eₜ s (.cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688)
    (.imm (place (rank t) (stagedAt i))) (.tile [[.imm x,.imm y]]) none none false) r z) : u = t.1.val ∧ 1024 ≤ o ∧ o < 33792 := by
  obtain ⟨_,ls,ld,_,_,_,hd,rfl,stage⟩ := h.shipped hi run
  rcases hit with ⟨hs,ha,_,_⟩ | ⟨hu,ha,m,_⟩
  · cases List.mem_singleton.mp hs; cases List.mem_singleton.mp ha
  obtain rfl := List.mem_singleton.mp hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨j,hj,e⟩ := stage _ m
    have := octet_inj.mp e; unfold stagedAt at this; omega
  · obtain ⟨_,_,e⟩ := mapM_mem hd _ m
    obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte e; cases e

omit far in
theorem keep_near {k c : Nat} (hc : c < 4) {xs : List Nat} (four : xs.length = 4) {x : Nat → Nat} (tid : t.2.val < 128)
    (hit : Touch r (octet u o) w) (run : Took Eₜ s (keep (rank t) t.2.val (k % 4) c xs x) r z) : u = t.1.val ∧ 1024 ≤ o ∧ o < 33792 := by
  obtain ⟨_,rfl⟩ := h.stored tid hc four run
  have lane := Stage.rowAt_in (V := k) hc tid
  rcases hit with ⟨hs,ha,m,_⟩ | ⟨hu,_⟩
  · obtain rfl := List.mem_singleton.mp hs
    obtain ⟨i,hi,e⟩ := List.mem_map.mp ha
    cases e
    have := octet_mem.mp m; have := List.mem_range.mp hi; unfold stagedAt at lane; omega
  · cases hu

omit h far in
theorem create_near {d : Nat} {a : Src Nat} {l : Loc} (hit : Touch r l w) (run : Took Eₜ s (.createPolicy d a) r z) : False := by
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,rfl,_⟩ := step
  rcases hit with ⟨hs,_⟩ | ⟨hu,_⟩ <;> contradiction

/-- **Which calls touch the array past the mbarriers.** -/
theorem Host.reaches {i k p : Nat} {x : Nat → Nat} (row : p ∈ Stage.rows → t.2.val < 128) (hit : Touch r (octet u o) w)
    (run : Took Eₜ s (call ℓ (rank t) t.2.val (pair t) i k x p) r z) :
    (p ∈ ships ∨ p ∈ feeds) ∨ u = t.1.val ∧ (p ∈ [379,643,645] ∧ o < 108 ∨ (p ∈ Stage.rows ∨ p = 830) ∧ 1024 ≤ o ∧ o < 33792) := by
  have rl := rank_lt t
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have four (n : Nat) : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have aim {i : Instr Nat} {sp : Win} {a : Src Nat} {b n v : Nat} (run : Took Eₜ s i r z) (ai : aims i = some (sp,a,8)) (ha : s.val Eₜ a = some (place b n))
      (names : Names t sp b v) (fits : n + 8 ≤ 104 ∧ n % 8 = 0) : False := by
    obtain ⟨_,m,_⟩ := h.struck ai ha names ⟨by omega,fits.2⟩ run hit
    have := octet_mem.mp m; omega
  have quiet {i : Instr Nat} (run : Took Eₜ s i r z) (no : avoidsShared i = true) : False := by rw [hit.shared run] at no; cases no
  have outer {k a : Nat} {ds : List Nat} {sp : Space} (run : Took Eₜ s (.ld .weak (.sp sp) k ds (.imm a)) r z) (ne : sp ≠ .shared) : False := by
    obtain ⟨_,_,_,_,e⟩ := touched_load hit run; exact outer_byte ne e
  revert row run
  by_lines
    intro row run
    first
      | exact .inl (by decide)
      | exact (quiet run rfl).elim
      | exact (outer run (by decide)).elim
      | exact (create_near hit run).elim
      | exact (wait_near h far (by first | decide | (unfold full'; omega) | (unfold empty'; omega)) hit run).elim
      | exact (aim run rfl rfl .own (by first | decide | (unfold full'; omega))).elim
      | exact (aim run rfl rfl (.pair _ (by omega)) (by first | decide | (unfold empty'; omega))).elim
      | exact have ⟨a,b⟩ := hand_near h hit run; .inr ⟨a,.inl ⟨by decide,b⟩⟩
      | exact have ⟨a,b⟩ := alloc_near h hit run; .inr ⟨a,.inl ⟨by decide,b⟩⟩
      | exact have ⟨a,b⟩ := store_near h (four _) hit run; .inr ⟨a,.inr ⟨.inr rfl,b⟩⟩
      | exact have ⟨a,b⟩ := keep_near h (by decide) rfl (row (by decide)) hit run; .inr ⟨a,.inr ⟨.inl (by decide),b⟩⟩

end
end Lachesis.Fp4
