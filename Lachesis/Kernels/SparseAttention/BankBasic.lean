import Kernels.SparseAttention.Required
import Kernels.SparseAttention.BankPacket
import Kernels.SparseAttention.Input
import Kernels.SparseAttention.Cancel

/-! # Local rules for the barrier and exchange footprints -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {o n w c i tx : Nat} {wr : Bool} {l : Loc} {q : Tree}

theorem Safe.other (h : ∀ c o, l ≠ sm c o) : Safe l wr boot :=
  fun c o eq => (h _ _ eq).elim

theorem Safe.shared (h : o < 204800 ∨ 221184 ≤ o ∧ o < 229376) : Safe (sm c o) wr boot := by
  intro b p he
  unfold sm at he
  cases he
  unfold Cell Slot Mask Soft.PeerByte
  omega

theorem Safe.reader (h : 230688 ≤ o ∧ o < 230704) : Safe (sm c o) false boot := by
  intro b p he
  unfold sm at he
  cases he
  exact ⟨by unfold Cell; omega,nofun,.inr (.inr (.inr ⟨rfl,h⟩))⟩

theorem Safe.host {a : Nat} : Safe (Box.hostAt k a) wr := by
  unfold Box.hostAt
  cases hx : k.allocLoc 1 a with
  | none => exact shared (.inl (by decide))
  | some l =>
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hx
    exact other (by intro b p; unfold sm; nofun)

theorem Safe.weaken (h : Safe l true) : Safe l wr boot := by
  intro c o e
  obtain ⟨hc,hs,z⟩ := h c o e
  refine ⟨hc,fun _ => hs rfl,?_⟩
  rcases z with z|z|⟨no,_⟩|⟨no,_⟩
  exacts [.inl z,.inr (.inl z),no.elim,by contradiction]

theorem Clean.shared (h : ∀ j < n, Safe (sm c (o+j)) true) : Clean (smBytesAt c o n) := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact h _ (List.mem_range.mp hj)

theorem Clean.words {a : Nat} {ls : List Loc} (h : ls ∈ wordsAt k a w n) : Clean ls := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  intro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact Safe.host


/-- Positive seats of the gather barriers. A skipped quarter is
completed by the thread, a transfer by its unit. -/
def Origin (runs : Thread k → List Rec) (c : Fin k.nctas) (tick : Option MbOp) (r : Rec) : Prop :=
  ∀ o n i, tick = some (.arrive o n i) → 229488 ≤ o ∧ o < 229536 → i > 0 →
    ∃ a j, AtTile k runs c (3*n+(o-229488)/16) a j ∧
      skipped k a j ((i-1)/16) = r.unit.isEmpty

/-- The property is checked at the current action even if its reply
has not been validated. -/
inductive Checks (boot : Prop) (runs : Thread k → List Rec) (t : Thread k) : Tree → Prop
  | done : Checks boot runs t .done
  | step {a : Action} {next : Told → Pick → Tree}
      (site : ∀ m u v r, a.effect m u v r → Packet boot t a.tick r ∧ Origin runs t.1 a.tick r)
      (rest : ∀ u v, Checks boot runs t (next u v)) : Checks boot runs t (.ask a next)

namespace Checks

theorem batch {f : Nat → Tree → Tree}
    (step : ∀ j < n, ∀ q, Checks boot runs t q → Checks boot runs t (f j q))
    (more : Checks boot runs t q) : Checks boot runs t ((List.range n).foldr f q) := by
  suffices ∀ xs : List Nat, (∀ j ∈ xs, j < n) → Checks boot runs t (xs.foldr f q) from
    this _ fun _ hj => List.mem_range.mp hj
  intro xs
  induction xs with
  | nil => exact fun _ => more
  | cons j xs ih =>
    intro all
    exact step j (all _ (.head _)) _ (ih fun l hl => all l (.tail _ hl))

theorem bare {a : Action} {next : Told → Pick → Tree}
    (ht : a.tick = none) (pkt : ∀ m u v r, a.effect m u v r → Packet boot t none r)
    (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask a next) := by
  refine .step ?_ more
  intro m u v r h
  rw [ht]
  exact ⟨pkt _ _ _ _ h,by simp [Origin]⟩

theorem marked {tick : Option MbOp} {f : Told → Rec}
    (pkt : ∀ u, Packet boot t tick (f u) ∧ Origin runs t.1 tick (f u)) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.record tick f q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m u v _ rfl
  exact pkt u

theorem record {f : Told → Rec}
    (pkt : ∀ u, Packet boot t none (f u)) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.record none f q) := by
  refine bare rfl ?_ (fun _ _ => more)
  rintro m u v _ rfl
  exact pkt u

theorem wait (ho : Word o) (more : Checks boot runs t q) : Checks boot runs t (Tree.wait t.1 o n q) :=
  marked (fun _ => ⟨.tick (.wait ho),by simp [Origin]⟩) more

theorem arrive (ho : Word o) (ht : tx % 2^32 = pledge o) (hi : pledge o ≠ 0 → i = 0)
    (more : Checks boot runs t q) : Checks boot runs t (Tree.arrive t.1 o n i tx q) := by
  refine marked ?_ more
  intro u
  rw [ht]
  refine ⟨.tick (.arrive ho hi),?_⟩
  intro o' n' i' h box seat
  cases h
  have := hi (by unfold pledge; split_ifs <;> omega)
  omega

theorem plain (ho : Word o) (ht : pledge o = 0)
    (more : Checks boot runs t q) : Checks boot runs t (Tree.arrive t.1 o n i 0 q) :=
  arrive ho ht.symm (fun h => (h ht).elim) more

theorem fence {f : Fence} (more : Checks boot runs t q) : Checks boot runs t (Tree.fence f q) :=
  record (fun _ => .idle ⟨by simp [Stages],by simp⟩) more

theorem exit : Checks boot runs t Tree.exit :=
  record (fun _ => .idle ⟨by simp [Stages],by simp⟩) .done

theorem read {ls : List (List Loc)} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (safe : ∀ fp ∈ ls, ∀ l ∈ fp, Safe l false boot)
    (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask (Tree.read ls check) next) := by
  refine bare rfl ?_ more
  rintro m u v _ rfl
  refine .idle ⟨?_,by simp⟩
  intro st hst a ha l hl
  obtain rfl := List.mem_singleton.mp hst
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp ha
  cases eq
  exact safe _ (List.fst_mem_of_mem_zipIdx hj) _ hl

theorem store {ls : List (List Loc)} {vs : List Nat}
    (safe : ∀ fp ∈ ls, Clean fp) (more : Checks boot runs t q) : Checks boot runs t (Tree.store w ls vs q) := by
  refine record ?_ more
  intro u
  refine .idle ⟨?_,by simp⟩
  intro st hst a ha l hl
  obtain rfl := List.mem_singleton.mp hst
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp ha
  cases eq
  exact (safe _ (List.of_mem_zip hj).1 _ hl).weaken

theorem param (more : Checks boot runs t q) : Checks boot runs t (Tree.param k o w q) := by
  refine read ?_ (fun _ _ => more)
  intro fp h l hl
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  exact Safe.other (by simp [sm])

theorem nc {a : Nat} {xs : Nat → Nat} (more : Checks boot runs t q) :
    Checks boot runs t (Tree.nc w (wordsAt k a w n) xs q) := by
  refine bare rfl ?_ (fun _ _ => more)
  rintro m u v _ rfl
  refine .idle ⟨?_,by simp⟩
  intro st hst y hy l hl
  obtain rfl := List.mem_singleton.mp hst
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp hy
  cases eq
  exact (Clean.words (List.fst_mem_of_mem_zipIdx hj) _ hl).weaken

theorem response {raw : Nat} (more : Checks boot runs t q) : Checks boot runs t (Tree.response t.1 n i raw q) := by
  refine wait (by unfold Word; decide) (read ?_
    (fun _ _ => plain (by unfold Word; decide) rfl more))
  intro fp h l hl
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hj
  exact Safe.reader (by omega)

end Checks
end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Checks.response
