import Kernels.SparseAttention.BankBoxes
import Kernels.SparseAttention.BankMeet
import Kernels.SparseAttention.TCore

/-! # Shared reads and accumulator cells of the two Tensor Core products -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {m n c s u i : Nat} {acc : Bool}

theorem Clean.rows16 {f : Nat → Nat → Nat → Nat}
    (h : ∀ r < m, ∀ z < 16, ∀ y < 2, Safe (sm c (f r z y)) true) :
    Clean (Layout.rows16 c m f) := by
  intro l hl
  obtain ⟨r,hr,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨z,hz,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
  exact h _ (List.mem_range.mp hr) _ (List.mem_range.mp hz) _ (List.mem_range.mp hy)

theorem Clean.keys (hs : s < 3) (hi : i < 18) : Clean (Layout.keys c s i) := by
  apply rows16
  intro r hr z hz y hy
  exact Safe.kv hs (by omega) (Layout.feature_lt (by omega) hi hz) hy

theorem Clean.probs (hi : i < 4) : Clean (Layout.probs c i) := by
  apply rows16
  intro r hr z hz y hy
  exact Safe.shared (.inr (Layout.p_range hr (by omega) hy))

theorem Clean.vals (hs : s < 3) (hu : u < 2) (hi : i < 4) : Clean (Layout.vals c s u i) := by
  apply rows16
  intro r hr z hz y hy
  exact Safe.kv hs (by omega) (by omega) hy

theorem Clean.dst : Clean (Layout.dst c i n) := by
  intro l hl
  obtain ⟨r,_,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  exact Safe.other (by intro _ _; unfold sm; nofun)

private theorem Clean.inputs {as bs ds fp : List Loc} {b : Bool} {x : AsyncOperand}
    (ha : Clean as) (hb : Clean bs) (hd : Clean ds)
    (h : (fp,x) ∈ inputFP b acc as bs ds) : Clean fp := by
  simp only [inputFP,List.mem_cons,Prod.mk.injEq] at h
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|h
  · exact ha
  · exact hb
  split at h
  · cases List.mem_singleton.mp h
    exact hd
  · cases h

theorem Quiet.product {as bs ds : List Loc} {w : Told} {v : Pick} {x : Lachesis.Mma}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (ha : Clean as) (hb : Clean bs) (hd : Clean ds) :
    Quiet boot (Layout.record x f as bs ds w v) := by
  refine ⟨by simp [Stages,Layout.record],?_⟩
  intro st hs a hx l hl
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨⟨⟨fp,op⟩,j⟩,hj,rfl⟩ := List.mem_map.mp hx
    exact (Clean.inputs ha hb hd (List.fst_mem_of_mem_zipIdx hj) _ hl).weaken
  · obtain rfl := List.mem_singleton.mp hx
    exact (hd _ hl).weaken

namespace Checks

theorem cp (hs : s < 3) (hi : i < 18) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.cp t.1 s i q) := by
  refine bare rfl ?_ (fun _ _ => more)
  rintro m w v _ rfl
  refine .idle ⟨by simp [Stages],?_⟩
  intro st hst a ha l hl
  obtain rfl := List.mem_singleton.mp hst
  rcases List.mem_cons.mp ha with he|he
  · subst a
    exact (Clean.keys hs hi _ hl).weaken
  · obtain rfl := List.mem_singleton.mp he
    exact (Clean.rect _ hl).weaken

theorem qk (hs : s < 3) (hi : i < 18) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.qk t.1 s i q) := by
  refine bare rfl ?_ (fun _ _ => more)
  rintro m w v _ rfl
  exact .idle (.product Clean.rect (.keys hs hi) Clean.dst)

theorem pv (hs : s < 3) (hu : u < 2) (hi : i < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.pv t.1 s u i acc q) := by
  refine bare rfl ?_ (fun _ _ => more)
  rintro m w v _ rfl
  exact .idle (.product (.probs hi) (.vals hs hu hi) Clean.dst)

theorem commit {o : Nat} (ho : Word o) (box : 229416 ≤ o ∧ o < 229488)
    (more : Checks boot runs t q) : Checks boot runs t (Tree.commit t.1 o n q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m w v _ rfl
  refine ⟨.tick (.commit ho box),?_⟩
  intro o' n' i' eq _ hi
  cases eq
  omega

end Checks
end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Checks.qk
