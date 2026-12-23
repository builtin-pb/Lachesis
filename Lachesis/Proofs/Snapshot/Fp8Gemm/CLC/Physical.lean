import Proofs.Snapshot.Fp8Gemm.CLC.Classify

/-! # Recover the cluster, channel and slot from a single byte -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {x : Actor} {n i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E} {s : Fin 2} {w : Key} {z : Member}

open Traffic

theorem home_id {base : Fin ℓ.nctas} {r' : Fin 4}
    (eq : ℓ.clusters.cta base r' = ℓ.clusters.cta u r) :
    place h base = place h u ∧ r' = r := by
  have src := h.member base.isLt r'.isLt
  have dst := h.member u.isLt r.isLt
  rw [eq] at src
  have same := src.2.2.symm.trans dst.2.2
  refine ⟨funext fun x => Prod.ext (Fin.ext (region_eq h same x.1.1.isLt)) rfl,
    Fin.ext (src.2.1.symm.trans dst.2.1)⟩

theorem location_byte {p : Loc} (hit : p ∈ location ℓ u w) :
    ∃ j, p = octet (ℓ.clusters.cta u (atRank w.1)) j ∧ 208 ≤ j ∧ j < 240 ∧
      offset w.1 + 8*w.2.val ≤ j ∧ j < offset w.1 + 8*w.2.val + 8 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
  have lt := List.mem_range.mp hj
  have lo : 208 ≤ offset w.1 ∧ offset w.1 ≤ 224 := by cases w.1 <;> simp [offset]
  refine ⟨_,rfl,?_⟩
  omega

theorem edited (has : (ledger v u).Edit w e) : G.fp e = location ℓ u w := by
  obtain ⟨n,z,p⟩ := has
  exact (pays v u p).choose_spec.choose_spec.2.2.2.1

theorem data_cover {p : Loc} (wr : G.Writes e) (real : ¬G.IsInit e)
    (inData : p ∈ dataBytes ℓ u r i) (point : G.In e p) :
    ∃ j, slot j = slot i ∧ deposits v u r j e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inData
  have lt := List.mem_range.mp hj
  have range : 352 ≤ Scheduler.payload i+j ∧ Scheduler.payload i+j < 384 := by unfold Scheduler.payload slot; omega
  have late : ¬early v e := by
    obtain ⟨t,k,out,pos,_,source⟩ := source_event h v.run v.start v.index.atName wr point real
    obtain ⟨_,_,_,_,_,_,_,pc,_⟩ := source.payload range.1 range.2
    rintro ⟨t',k',pos',early⟩
    cases Option.some.inj (pos.symm.trans pos')
    omega
  rcases (classify_source v wr point real (.inr range)).resolve_left late with
    ⟨base,⟨w',edit⟩|⟨r',k,put⟩⟩
  · rw [Exec.In,edited v base edit] at point
    obtain ⟨k,eq,_,bound,_⟩ := location_byte base point
    have := (Loc.byte.inj eq).2.2
    omega
  obtain ⟨_,_,_,_,he⟩ := data_event v base put
  rw [Exec.In,Exec.fp,he] at point
  obtain ⟨eq,lo,hi⟩ := Traffic.within point
  obtain ⟨places,rfl⟩ := home_id (h := h) u eq.symm
  refine ⟨k,?_,?_⟩
  · unfold Scheduler.payload at *
    omega
  simpa only [deposits,begin,places] using put

end Lachesis.Gemm.CLC
