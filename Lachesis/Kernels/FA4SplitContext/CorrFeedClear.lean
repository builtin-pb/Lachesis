import Kernels.FA4SplitContext.SoftFeedSite
import Kernels.FA4SplitContext.CorrNamedOrder

/-! # Only the empty-accumulator and rescale releases can feed the product -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Feed
open Front Flow Prepare Tile
open Soft.Feed (Clear Contact release_site)
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {B : Block c} {k : KLaunch} {e : Env Reg Location} {x y z w : List Location}
  {j u i d b r q v tid pc n : Nat}

theorem high {s} (far : 136<n) : Clear (release pc (shared s n 8)) := by
  intro m record k o shape hit
  obtain ⟨_,rfl,h⟩ := release_site shape hit
  omega

theorem packed {vec} : Clear (rescaled e pc q x vec v) := by
  rintro _ _ _ _ ⟨_,_,shape⟩
  exact Clear.tc shape

theorem quad : Clear (read4 pc x y z w q v r d) := by
  rintro _ _ _ _ ⟨_,_,_,_,rfl⟩ h; cases h <;> simp at *

theorem pair : Clear (pairOut pc x y q v) := by
  rintro _ _ _ _ rfl h; cases h <;> simp at *

theorem log {allow} : Clear (Combine.store pc x allow) := by
  rintro _ _ _ _ ⟨_,_,rfl⟩ h; cases h <;> simp at *

theorem four {fs allow} : Clear (write4 pc fs allow) := by
  rintro _ _ _ off ⟨vs,_,rfl⟩ h
  cases h with
  | score => simp at *
  | signal x o n tx v _ hit =>
    have mem : Ev.acc ⟨shared x off 8,.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩ ∈
        ((fs.zip vs).map fun (l,x) => Ev.acc ⟨l,.write .weak (x % 2^32)⟩) := by
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      rw [hit]
      exact List.mem_cons_self
    obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
    cases eq

attribute [local simp] Clear.load Clear.twin Clear.meeting Clear.wg Clear.named Clear.barrier
  Clear.endStep Clear.start Clear.fence Clear.tc Clear.tcDone quad packed pair log four
  List.forall_mem_append

theorem choices_clear : ∀ x ∈ choices (S.prog.env t) c (params t) b, Clear x := by
  unfold choices Fix.prior
  split <;> simp

theorem rest_clear : ∀ x ∈ loads (S.prog.env t) (words c p.ℓ) (.correction t.2.2.val) c 0 ++
    read 3358 (params t 16) 16 :: Tile.rounds (S.prog.env t) 3360 4 (c.contribution 0), Clear x := by
  simp only [loads,fetch,requestCount,Tile.rounds]
  split_ifs <;> simp

theorem sizes_clear : ∀ x ∈ sizes (words c p.ℓ) c b ++
    beginBars (S.prog.env t) t.2.2.val (shared t.2.1.val), Clear x := by
  simp (disch := decide) [sizes,beginBars,high]

theorem stage_clear {F} : ∀ x ∈ stage e (shared r) r tid u F, Clear x := by
  unfold stage
  split
  · simp
  simp [sweep,slab,tcRead]

theorem publish_clear {F} : ∀ x ∈ publish t u F, Clear x := by
  refine List.forall_mem_append.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hx
    simp only [transfer,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> first | exact Clear.tc | exact four
  simp

theorem handoff_clear {winner} : ∀ x ∈ handoff e (shared r) winner b, Clear x := by
  unfold handoff pickup closing
  split <;> simp (disch := decide) [high,Clear.far]

open Block

theorem log_clear {F} : ∀ x ∈ B.putLog k tid u F, Clear x := by
  unfold putLog
  split <;> simp

private theorem clear_emit {Z} : ∀ x ∈ B.emit k tid u j Z, Clear x := by
  simp [Block.emit,Block.stripe]

private theorem clear_later {Z} : ∀ x ∈ B.later k tid u j Z, Clear x := by
  unfold Block.later
  split
  · exact clear_emit
  simp

theorem distribution_clear {Z} : ∀ x ∈ B.distribution k r tid u Z, Clear x := by
  simp only [distribution,List.forall_mem_append]
  iterate 7 refine And.intro ?_ clear_later
  constructor
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact .twin
  rw [firstRow]
  split
  · refine List.forall_mem_append.mpr ⟨?_,clear_emit⟩
    simp [deferred,pickUp]
  simp

end Lachesis.FA4SplitContext.Corr.Fix.Feed
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Feed.stage_clear
