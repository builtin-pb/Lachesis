import Kernels.AllReduce.CountShape
import Proofs.Kit.Flow.Arith

/-! # The three operations on the counter

A reduction is performed by the unit that its instruction issued. On these global bytes its scope is the device of that instruction. Both the unit and the spin use the generic proxy at the rank's own address. -/

namespace Lachesis.AllReduce.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {r j b : Nat} {x y : H.E}

theorem count_test {n v : Nat} (hn : n < 2^32) (hv : v < 2^32) :
    (Cond.cmp .lt 32 false n true).eval (.num v) = some (decide (n ≤ v)) := by
  change some ((AluOp.apply (.setp .lt 32 false) [v,n] != 0) != true) = _
  rw [Flow.a_ltu, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hv]
  by_cases h : v < n
  · simp [Flow.ind, h, Nat.not_le.mpr h]
  · simp [Flow.ind, h, Nat.le_of_not_lt h]

theorem words_region (H : History S C) {κ : Fin S.launches.length} (hr : κ.val % 8 = r) :
    Region S.launches[κ] 8 (8+r) (C.place (8+r)) 36 := by
  subst r
  exact (H.contract.call κ).words_at (H.admits κ)

theorem heap_cta (H : History S C) {x i : H.E} {t q k e a o n op}
    (hi : H.X.ev i = .own t q k e)
    (hx : H.X.ev x = .unit i ⟨heapBytes t.1.val a o n,op⟩) : H.X.ctaOf x = H.X.cta t := by
  have sp (b : Nat) : H.X.space (some t.1.val, .heap a b) = .global := by
    rw [H.graph.space]
    simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem t.1.isLt, Option.elim_some]
    rfl
  have f (l : List Nat) :
      (l.map (fun d => (some t.1.val, Loc.heap a (o+d)))).find? (H.X.space · = .shared) = none := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [sp,ih]
  simp [ctaOf,thOf,hx,hi,heapBytes,f]

namespace Counter

variable (B : H.Counter r)

/-- Increment, completed spin or reset. -/
def tag (j : Nat) (x : H.E) : Prop := (∃ b, B.inc j b x) ∨ B.poll j x ∨ B.reset j x

structure Where (H : History S C) (r j : Nat) (x : H.E) : Prop where
  thread : ∃ t : S.Thread, H.X.thOf x = some t ∧ t.1.val = norm j r
  fp : H.X.fp x = globalBytes (8+r) 32 4
  address : H.X.address x = some (C.place (8+r))
  generic : H.X.proxy x = .generic
  plain : H.X.Plain x
  device : H.X.deviceOf x = r

theorem place (hx : B.tag j x) : Where H r j x := by
  have hr := B.rank
  rcases hx with ⟨b,h⟩ | h | h
  · obtain ⟨t,i,q,k,v,eq,_,hi,he⟩ := B.adds h
    unfold norm at eq
    have rank : t.1.val % 8 = r := by omega
    have hw := H.words_region rank
    refine ⟨⟨t, by simp [thOf,he,hi],eq⟩, H.heap_unit he hw.memory,?_,?_,?_,?_⟩
    · rw [address_unit he]; exact heapBytes.address hw (by decide)
    · simp only [proxy, he, Op.operand?]
      rw [asyncOp,hi]
      rfl
    · refine ⟨by rw [tcgen05,he], fun p hp => ?_⟩
      obtain rfl : i = p := by simpa [issueOf,he] using hp
      rw [tcgen05, hi, obj, acc?, he]
      exact ⟨rfl,rfl⟩
    · have eq' : H.X.deviceOf x = H.X.deviceOf i := by
        simp only [deviceOf, launchAt, cluOf, H.heap_cta hi he, ctaOf_own hi]
      rw [eq', H.own_device hi, rank]
  · obtain ⟨t,q,k,v,eq,he⟩ := B.polls h
    unfold norm at eq
    have rank : t.1.val % 8 = r := by omega
    have hw := H.words_region rank
    refine ⟨⟨t, by simp [thOf,he],eq⟩, H.heap_own he hw.memory,?_,?_,?_, (H.own_device he).trans rank⟩
    · rw [address_own he]; exact heapBytes.address hw (by decide)
    · rw [proxy, he]
    · simp [Plain,tcgen05,issueOf,he]
  · obtain ⟨t,q,k,eq,he⟩ := B.resets h
    unfold norm at eq
    have rank : t.1.val % 8 = r := by omega
    have hw := H.words_region rank
    refine ⟨⟨t, by simp [thOf,he],eq⟩, H.heap_own he hw.memory,?_,?_,?_, (H.own_device he).trans rank⟩
    · rw [address_own he]; exact heapBytes.address hw (by decide)
    · rw [proxy, he]
    · simp [Plain,tcgen05,issueOf,he]

theorem same_call {i : Nat} (hx : B.tag i x) (hx' : B.tag j x) : i = j := by
  obtain ⟨t,ht,eq⟩ := (B.place hx).thread
  obtain ⟨u,hu,eq'⟩ := (B.place hx').thread
  obtain rfl := Option.some.inj (ht.symm.trans hu)
  unfold norm at eq eq'
  omega

theorem ordered {i : Nat} (hx : B.tag i x) (hy : B.tag j y) (lt : i < j) :
    H.X.ProxyPreserved x y := by
  obtain ⟨⟨t,ht,eq⟩,_,_,gx,_⟩ := B.place hx
  obtain ⟨⟨u,hu,eq'⟩,_,_,gy,plain,_⟩ := B.place hy
  have := B.rank
  unfold norm at eq eq'
  exact H.norm_proxy B.released ht hu (by omega) (by omega) (by omega) plain gx gy

theorem add_mem (ha : B.inc j b x) :
    H.X.Reads x ∧ H.X.Writes x ∧ H.X.scope? x = some .gpu ∧ H.X.rel x := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := B.adds ha
  simp only [Reads,Writes,scope?,rel,acc?,he]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem add_value (ha : B.inc j b x) {n : Nat} (hn : H.X.rv x = .num n) :
    H.X.wv x = .num ((n+1) % 2^32) := by
  obtain ⟨_,_,_,_,v,_,_,_,he⟩ := B.adds ha
  obtain rfl : v = .num n := by simpa [rv, acc?, he] using hn
  simp only [wv, he, acc?, Upd.eval, AtomOp.apply, AluOp.apply, Option.getD_some]
  simp [Nat.add_mod]

theorem poll_mem (hp : B.poll j x) :
    H.X.Reads x ∧ ¬H.X.Writes x ∧ H.X.scope? x = some .sys ∧ H.X.blocks x := by
  obtain ⟨_,_,_,_,_,he⟩ := B.polls hp
  simp only [Reads,Writes,scope?,blocks,acc?,he]
  exact ⟨rfl, Bool.false_ne_true,rfl,rfl⟩

theorem reset_mem (hz : B.reset j x) :
    H.X.Writes x ∧ ¬H.X.Reads x ∧ ¬H.X.IsInit x ∧ H.X.wv x = .num 0 := by
  obtain ⟨_,_,_,_,he⟩ := B.resets hz
  refine ⟨?_,?_,not_init_own he,?_⟩
  · rw [Writes, acc?, he]; rfl
  · rw [Reads, acc?, he]; exact Bool.false_ne_true
  · rw [wv, acc?, he]; rfl

end Counter
end Lachesis.AllReduce.History
