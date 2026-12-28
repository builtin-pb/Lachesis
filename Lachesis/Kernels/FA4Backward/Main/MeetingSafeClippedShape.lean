import Kernels.FA4Backward.Main.MeetingSafeEmpty
import Kernels.FA4Backward.Main.ReductionLocate
import Kernels.FA4Backward.Main.Once
import Kernels.FA4Backward.Pre.SafeWait

/-! # Which main accesses can have no bytes?

Bulk reductions always have four destination bytes. A clipped TMA
transfer may have an empty copy, in which case its own source read
is also empty. This last implication matters for the copied value in
a partial execution. Follow the case split of FA4Causal.Right.empties. -/

namespace Lachesis.Backward.Main.Clipped
open Front Setup Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
    {r : Record} {a : Act} {m k p i : Nat} {u : Told}

/-- Identify a copy's source by its ordinal in this very same unit. -/
def Payload (xs : List (Lachesis.Access Place Nat .unit)) (op : Op Nat .unit) : Prop :=
    (∃ tag v, op = .read .weak (.feed tag) v) ∨ (∃ n, op = .write .weak n) ∨
    ∃ j v, op = .copy j ∧ xs[j]? = some ⟨[],.read .weak (.feed .src) v⟩

structure Shape (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp = [] → Direct (.acc b)
  unit : ∀ xs ∈ r.unit, ∀ b ∈ xs, b.fp = [] → Payload xs b.op

private theorem shared (c p : Nat) : sharedBytes c p 8 ≠ [] := by
  have : (sharedBytes c p 8).length = 8 := by simp [sharedBytes]
  intro h
  rw [h] at this; cases this

private theorem collective (n : Meeting.NonemptyFP r) : Shape r :=
  ⟨fun _ hs _ hb eq => (n.own _ hs _ hb eq).elim,
    fun _ hs _ hb eq => (n.unit _ hs _ hb eq).elim⟩

private theorem transfer {ls ld lm lf : List Place} {v w : Val}
    (joint : ld = [] → ls = []) (signal : lm ≠ []) :
    Shape (tileRec ls ld lm lf k v w) := by
  refine ⟨by simp [tileRec],?_⟩
  intro xs hx b hb empty
  obtain rfl := List.mem_singleton.mp hx
  rcases List.mem_append.mp hb with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact .inl ⟨_,_,rfl⟩
    · have src := joint empty
      subst ls
      exact .inr (.inr ⟨0,v,rfl,rfl⟩)
    exact (signal empty).elim
  split at h
  · cases h
  obtain rfl := List.mem_singleton.mp h
  exact .inr (.inl ⟨_,rfl⟩)

private theorem product {p : Product t} {v : Pick} : Shape (p.record u v) := by
  refine ⟨by simp [Product.record],?_⟩
  have part (j : Nat) : ∀ b ∈ p.unit j u v, b.fp = [] → Payload (p.unit j u v) b.op := by
    intro b hb _
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp h
      exact .inl ⟨_,_,rfl⟩
    obtain rfl := List.mem_singleton.mp h
    exact .inr (.inl ⟨_,rfl⟩)
  intro xs hx
  change xs ∈ [p.unit 0 u v,p.unit 1 u v] at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact part 0
  obtain rfl := List.mem_singleton.mp hx
  exact part 1

private theorem reduced {z : Reduction.Site} (h : Active D t)
    (s : Reduction.Sends D t z a) (hr : shape t a m r) : Shape r := by
  obtain ⟨_,p,k,u,strip,rfl⟩ := s.resolve h hr
  refine ⟨by simp [Reduce.bulk,Bulk.record],?_⟩
  intro xs hx b hb empty
  obtain rfl := List.mem_singleton.mp hx
  rcases List.mem_cons.mp hb with rfl|mem
  · exact .inl ⟨_,_,rfl⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ws,bytes,word⟩ := strip.window (List.mem_range.mp hj)
  have len : ws.length = 4 := (mapM_getElem? bytes).1.trans List.length_range
  change Bulk.word (D.localBytes t _ (4*k)) j = [] at empty
  rw [word] at empty
  have size := congrArg List.length empty
  rw [List.length_map,len] at size
  cases size

private theorem local_ok {xs : List (List (Ev Place))}
    (access : ∀ y ∈ xs.flatten, Direct y) : Shape ⟨xs,[]⟩ :=
  ⟨fun _ hs _ hb _ => access _ (List.mem_flatten.mpr ⟨_,hs,hb⟩),by simp⟩

private theorem absent {pc x body} (s : shape t (.check pc x body) m r)
    (no : ¬∃ l o ins, MeetR r l o ins) : Shape r := by
  obtain ⟨_,met⟩ := s.2.head
  exact (no ⟨_,_,_,met⟩).elim

private theorem basic (act : Basic D t a) (sh : shape t a m r)
    (no : ¬∃ l o ins, MeetR r l o ins) : Shape r := by
  cases act with
  | elect | send | recv | first | bar | tcWait | warpBarrier | tcLoad | tcStore =>
    exact absent sh no
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    exact (no ⟨_,_,_,0,0,shuffle_head⟩).elim
  | start | exit | fence | commit | wait =>
    obtain ⟨rfl,_⟩ := sh
    constructor <;> simp [Entry.start,exitRecord,Reduce.commit,Reduce.wait]
  | seed =>
    obtain ⟨rfl,_⟩ := sh
    constructor <;> simp [Main.seed,shared]
  | signal | poll =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    constructor <;> simp [signalRecord,pollRecord,shared]
  | report =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    constructor <;> simp [reported,Lachesis.Access.signal,shared]
  | store4 =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact local_ok (fun _ hy => Direct.write hy)
  | stats =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact local_ok (fun _ hy => Direct.read hy)
  | score | kv | dq =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
    exact product
  | tile =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    refine transfer ?_ (shared _ _)
    simp [Tile.copied,Tile.sources]
  | peer | bulk =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    refine transfer ?_ (shared _ _)
    intro empty
    have len := congrArg List.length empty
    simp [sharedBytes] at len

private theorem other (act : Reduction.Other D t a) (sh : shape t a m r)
    (no : ¬∃ l o ins, MeetR r l o ins) : Shape r := by
  cases act with
  | basic q => exact basic q sh no
  | gate | take | stop | give => exact absent sh no
  | load =>
    obtain ⟨_,rfl⟩ := sh
    apply local_ok
    intro y hy
    simp at hy
    subst y
    intro a eq
    cases eq
    exact .inl ⟨_,rfl⟩

theorem record (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i) : Shape r := by
  by_cases has : ∃ l o ins, MeetR r l o ins
  · obtain ⟨_,_,_,met⟩ := has
    exact collective (Meeting.NonemptyFP.from_site h ok hr pe met)
  obtain ⟨_,path⟩ := Reduction.classify h ok
  rcases path hr pe with q | ⟨_,_,a,s⟩ | ⟨_,_,_,_,a,s⟩
  · refine ⟨fun _ hs _ hb _ => Direct.quiet q
      (List.mem_flatten.mpr ⟨_,hs,hb⟩),?_⟩
    rw [Internal.quiet q]
    simp
  · exact other a s has
  exact reduced h a s

end Lachesis.Backward.Main.Clipped
#print axioms Lachesis.Backward.Main.Clipped.record
