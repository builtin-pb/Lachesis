import Proofs.Router.Trace

/-!
# Addresses used by the router

The three shared arrays occupy successive word ranges. A computed
index is bounded in the combined range before lookup decides which
array it names. For global memory the compiled module also declares
globals. Their addresses are below all generic windows, where the
launch already requires every allocation to miss those globals.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}

private theorem four_bytes {env : Env Reg Loc} {w : Win} {n : Nat} {f : Nat → Loc}
    (h : ∀ b < 4, ∀ al, al = 1 ∨ (al = 4 ∧ b = 0) → env.locate w al (n+b) = some (f b)) :
    env.bytes w 4 4 n = some ((List.range 4).map f) := by
  have h0 := h 0 (by decide) 4 (.inr ⟨rfl,rfl⟩)
  have hb : ∀ b ∈ List.range 4, env.locate w 1 (n+b) = some (f b) :=
    fun b hb => h b (List.mem_range.1 hb) _ (.inl rfl)
  rw [Nat.add_zero] at h0
  simp [Env.bytes,h0,mapM_some hb]

theorem local_bytes (hd : Decoded d) (t : Fin ℓ.nctas × Fin ℓ.nthreads) {p} (hp : p < 8) :
    ((ℓ.prog d).env t).bytes (.sp .local) 4 4 (524288+4*p) = some (localWord t p) := by
  have h := hd.2.2.2.2.1
  apply four_bytes
  intro b hb al ha
  change (d.vars ℓ.dyn).locate t.1 t.2 .local al (524288+4*p+b) = _
  rw [KDecoded.vars_none h.2.1,Vars.locate,h.2.2.1]
  rcases ha with rfl | ⟨rfl,rfl⟩
  all_goals
    simp only [List.findSome?_cons,depot,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.mod_one,and_true]
    split_ifs <;> simp <;> omega

theorem shared_bytes (hd : Decoded d) (single : ℓ.cluster = (1, 1, 1)) (t : Fin ℓ.nctas × Fin ℓ.nthreads) {p}
    (hp : p < 520) :
    ((ℓ.prog d).env t).bytes (.sp .shared) 4 4 (1024+4*p) = some (sharedWord t.1 p) := by
  have h := hd.2.2.2.2.1
  have locate (b : Nat) (hb : b < 4) (al : Nat) :
      ((ℓ.prog d).env t).locate (.sp .shared) al (1024+4*p+b) =
      d.V.locate t.1 t.2 .shared al (1024+4*p+b) := by
    have hw : 1024+4*p+b < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
    have rank : (ℓ.clusters).rank t.1 = 0 := by rw [KLaunch.clusters, single, Clusters.rank_one]
    change (d.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 (.sp .shared) al (1024+4*p+b) = _
    simp only [Vars.locateIn,rank,Nat.div_eq_of_lt hw,Nat.mod_eq_of_lt hw,↓reduceIte,
      KDecoded.vars_none h.2.1]
  unfold sharedWord
  split_ifs <;> apply four_bytes <;> intro b hb al ha
  all_goals
    rw [locate b hb,Vars.locate,h.2.2.2.1]
    rcases ha with rfl | ⟨rfl,rfl⟩
  all_goals
    simp only [List.findSome?_cons,sigmoid,biased,groups,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.mod_one,and_true]
    split_ifs <;> simp <;> omega

/-- A miss in the launch's generic allocation range excludes even the
module's explicit globals, at any access alignment. -/
private theorem global_clear (hd : Decoded d) (c t n al : Nat)
    (hm : (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t .generic 1 n = none) :
    (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .global) al n = none := by
  have h := hd.2.2.2.2.1
  rw [KDecoded.vars_none h.2.1] at hm ⊢
  change d.V.locate c t .global al n = none
  apply List.findSome?_eq_none_iff.2
  intro v hv
  split
  · rename_i hv'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv'
    have hbound := h.2.2.2.2.2 v (List.mem_filter.1 hv).1 (of_decide_eq_true (by
      simpa using (List.mem_filter.1 hv).2))
    have hs : ¬ sharedGeneric ≤ n := by unfold sharedGeneric; omega
    have hl : ¬ localGeneric ≤ n := by unfold localGeneric; omega
    simp only [Vars.locateIn_generic,hs,hl,false_and,↓reduceIte,Vars.locate] at hm
    have := List.findSome?_eq_none_iff.1 hm v hv
    simp [hv'.1.1.1,hv'.1.1.2,Nat.mod_one] at this
  · rfl

theorem global_bytes (hd : Decoded d) (hc : Launch ℓ d) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    (x : Tensor) {off k : Nat} (hn : ptr ℓ x ≠ 0) (hk : 0 < k) (ha : width ℓ x % k = 0)
    (ho : off % k = 0) (hb : off + k ≤ bytes ℓ x) :
    ∃ fp, ((ℓ.prog d).env t).bytes (.sp .global) k k (ptr ℓ x + off) = some fp ∧
      InBuffer ℓ x off k fp := by
  obtain ⟨hal,A,hA,hlo,hhi⟩ := hc.buffers x hn
  obtain ⟨a,hidx⟩ := List.mem_iff_getElem?.1 hA
  obtain ⟨-,-,-,-,-,hdis,hvar,-⟩ := hc.admits
  have dis (b : Nat) (B : Alloc) (hB : ℓ.allocs[b]? = some B) (hne : b ≠ a) :=
    hdis b a B A hB hidx hne
  have align : (ptr ℓ x + off) % k = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_add (dvd_trans (Nat.dvd_of_mod_eq_zero ha)
      (Nat.dvd_of_mod_eq_zero hal)) (Nat.dvd_of_mod_eq_zero ho))
  refine ⟨_,bytes_alloc ℓ d t.1 t.2 hidx (by omega) (by omega) align hk dis
    (fun al j hj => global_clear hd _ _ _ al (hvar A hA _ _ _ (by omega) (by omega))),
    hn,hb,by simp,?_⟩
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hl
  have hj := List.mem_range.1 hj
  refine ⟨j,hj,?_⟩
  rw [allocLoc_eq ℓ hidx (by omega) (by omega) (Nat.mod_one _) Nat.one_pos dis]
  congr 2
  omega

/-- Within a host buffer, byte j really is at the argument pointer plus
the offset plus j, in the same order as the PTX access. -/
theorem global_order (hd : Decoded d) (hc : Launch ℓ d) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    {x : Tensor} {off k : Nat} {fp : List Loc}
    (he : ((ℓ.prog d).env t).bytes (.sp .global) k k (ptr ℓ x + off) = some fp)
    (hb : InBuffer ℓ x off k fp) :
    (List.range k).mapM (fun j => ℓ.allocLoc 1 (ptr ℓ x + off + j)) = some fp := by
  obtain ⟨_,A,hA,hlo,hhi⟩ := hc.buffers x hb.present
  have hbound := hb.bound
  obtain ⟨-,-,-,-,-,-,hvar,-⟩ := hc.admits
  have loc (j : Nat) (hj : j < k) :
      ((ℓ.prog d).env t).locate (.sp .global) 1 (ptr ℓ x + off + j) =
        ℓ.allocLoc 1 (ptr ℓ x + off + j) := by
    have hn : (d.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 (.sp .global) 1 (ptr ℓ x + off + j) = none :=
      global_clear hd _ _ _ 1 (hvar A hA _ _ _ (by omega) (by omega))
    change ℓ.locate d t.1 t.2 (.sp .global) 1 (ptr ℓ x + off + j) = _
    simp only [KLaunch.locate,hn]
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
  obtain ⟨_,_,he⟩ := he
  rw [← he]
  have hk : ∀ j ∈ List.range k, j < k := fun _ => List.mem_range.mp
  clear he
  generalize List.range k = js at hk ⊢
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.mapM_cons,List.mapM_cons,loc j (hk j (.head _)),ih (fun i hi => hk i (.tail _ hi))]

#print axioms global_order
#print axioms local_bytes
#print axioms shared_bytes
#print axioms global_bytes

end Lachesis.Router
