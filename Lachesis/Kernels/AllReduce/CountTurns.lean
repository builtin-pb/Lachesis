import Kernels.AllReduce.Count
import Kernels.AllReduce.Ring.Prior

/-! # The first eight words on one rank

Only the rewrite depends on the turn it read. Its trace gives the new values assuming that the entering reads were right. The order of operations on the words, including each block's barrier before the increment, must already hold in a partial history. -/

namespace Lachesis.AllReduce.History.Counter
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {r : Nat}

structure Turns (B : H.Counter r) where
  read : Nat → Nat → H.E → Prop
  write : Nat → Nat → H.E → Prop
  loads : ∀ {j i x}, read j i x → i < 8 ∧ ∃ t : S.Thread, ∃ q k v,
    H.X.ev x = .own t q k (.acc ⟨heapBytes t.1.val 8 (4*i) 4,.read .weak .ret v⟩) ∧
    ((t.1.val = push j r ∧ H.PastGrid x) ∨
      (t.1.val = norm j r ∧ ∀ a, B.inc j t.2.1.val a → H.X.BasePath x a))
  stores : ∀ {j i w}, write j i w → i < 8 ∧ ∃ t : S.Thread, ∃ q k v,
    t.1.val = norm j r ∧ H.X.ev w = .own t q k (.acc ⟨heapBytes t.1.val 8 (4*i) 4,.write .weak v⟩) ∧
    H.PastGrid w ∧ ∃ p f q' k', B.poll j p ∧ H.X.po p f ∧
      H.X.ev f = .own t q' k' (.fence (.thread .acquire .gpu)) ∧ H.X.po f w
  once : ∀ {j i w w'}, write j i w → write j i w' → w = w'
  writes : ∀ {i w l}, i < 8 → l ∈ globalBytes (8+r) (4*i) 4 → H.X.Writes w → H.X.In w l →
    H.X.IsInit w ∨ ∃ j, write j i w
  done : ∀ {j} {t : S.Thread} {e q k}, t.1.val = norm j r → t.2.1.val = 0 → t.2.2.val = 0 →
    H.X.ev e = .own t q k .exit → ∀ i < 8, ∃ w, write j i w
  update : ∀ {j i w}, write j i w →
    (∀ k x, read j k x → H.X.rv x = .num ((words (C.prior j)).getD k 0 % 2^32)) →
    H.X.wv w = .num ((words (C.prior (j+1))).getD i 0 % 2^32)

namespace Turns
variable {B : H.Counter r} (T : B.Turns) {j i m : Nat} {x w z : H.E}

theorem load (h : T.read j i x) :
    H.X.Reads x ∧ ¬H.X.Writes x ∧ H.X.fp x = globalBytes (8+r) (4*i) 4 ∧
    H.X.address x = some (C.place (8+r)) ∧ H.X.proxy x = .generic ∧ H.X.Plain x := by
  have rank := B.rank
  obtain ⟨_,t,_,_,_,he,p⟩ := T.loads h
  have reg := H.words_region (κ := t.1) (r := r) (by
    rcases p with ⟨eq,_⟩|⟨eq,_⟩ <;> simp only [push,norm] at eq <;> omega)
  refine ⟨?_,?_,H.heap_own he reg.memory,?_,?_,?_⟩
  · rw [Exec.Reads,acc?,he]; rfl
  · rw [Exec.Writes,acc?,he]; exact Bool.false_ne_true
  · rw [address_own he]; exact heapBytes.address reg (by decide)
  · rw [proxy,he]
  · simp [Plain,tcgen05,issueOf,he]

theorem store (h : T.write j i w) :
    H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.fp w = globalBytes (8+r) (4*i) 4 ∧
    H.X.address w = some (C.place (8+r)) ∧ H.X.proxy w = .generic ∧ H.X.Plain w := by
  have rank := B.rank
  obtain ⟨_,t,_,_,_,eq,he,_⟩ := T.stores h
  unfold norm at eq
  have reg := H.words_region (κ := t.1) (r := r) (by omega)
  refine ⟨?_,not_init_own he,H.heap_own he reg.memory,?_,?_,?_⟩
  · rw [Exec.Writes,acc?,he]; rfl
  · rw [address_own he]; exact heapBytes.address reg (by decide)
  · rw [proxy,he]
  · simp [Plain,tcgen05,issueOf,he]

theorem ordered (hw : T.write j i w) (hz : T.write m i z) (lt : j < m) :
    w ≠ z ∧ H.X.Cause w z := by
  obtain ⟨_,t,_,_,_,eq,he,_⟩ := T.stores hw
  obtain ⟨_,u,_,_,_,eq',he',past,_⟩ := T.stores hz
  have tw : H.X.thOf w = some t := by simp [thOf,he]
  have tz : H.X.thOf z = some u := by simp [thOf,he']
  have hr := B.rank
  unfold norm at eq eq'
  obtain ⟨_,_,_,_,gz,pz⟩ := T.store hz
  exact ⟨H.prior_ne tw tz (by omega),
    H.grid_cause tw tz past (by omega) (by omega) pz gz (H.own_launch he')⟩

theorem co (hw : T.write j i w) (hz : T.write m i z) (lt : j < m) : H.X.co w z := by
  obtain ⟨ww,_,fw,_⟩ := T.store hw
  obtain ⟨wz,_,fz,_⟩ := T.store hz
  obtain ⟨ne,cause⟩ := T.ordered hw hz lt
  refine H.ok.co_of_cause ww wz ?_ ne cause
  refine ⟨(none,Loc.heap (8+r) (4*i+0)),?_⟩
  rw [In,In,fw,fz]
  exact ⟨List.Mem.head _,List.Mem.head _⟩

/-- A rewrite is visible to every later push and norm, even before the norm's grid wait. -/
theorem written (hw : T.write j i w) (hx : T.read m i x) (lt : j < m) : H.X.Cause w x := by
  obtain ⟨_,t,_,_,_,eq,he,_⟩ := T.stores hw
  obtain ⟨_,u,_,_,_,hx',branches⟩ := T.loads hx
  have tw : H.X.thOf w = some t := by simp [thOf,he]
  have tx : H.X.thOf x = some u := by simp [thOf,hx']
  have hr := B.rank
  unfold norm at eq
  obtain ⟨_,_,_,_,gw,_⟩ := T.store hw
  obtain ⟨_,_,_,_,gx,px⟩ := T.load hx
  rcases branches with ⟨eu,past⟩ | ⟨eu,_⟩
  · unfold push at eu
    exact H.grid_cause tw tx past (by omega) (by omega) px gx (H.own_launch hx')
  · unfold norm at eu
    exact .inl (H.norm_proxy B.released tw tx (by omega) (by omega) (by omega) px gw gx)

/-- In the same norm, a read reaches its block's release through barrier 1. The acquire after the count then carries it into the rewrite. -/
theorem reading (hx : T.read m i x) (hw : T.write j i w) (le : m ≤ j) : H.X.Cause x w := by
  obtain ⟨_,t,_,_,_,eq,he,past,p,f,_,_,hp,pf,hf,fw⟩ := T.stores hw
  obtain ⟨_,u,_,_,_,hx',branches⟩ := T.loads hx
  have tw : H.X.thOf w = some t := by simp [thOf,he]
  have tx : H.X.thOf x = some u := by simp [thOf,hx']
  have hr := B.rank
  unfold norm at eq
  obtain ⟨_,_,_,aw,gw,pw⟩ := T.store hw
  have prior (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8) :=
    H.grid_cause tx tw past lt rank pw gw (H.own_launch he)
  rcases branches with ⟨eu,_⟩ | ⟨eu,path⟩
  · unfold push at eu
    exact prior (by omega) (by omega)
  unfold norm at eu
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact prior (by omega) (by omega)
  have hc : u.2.1.val < PTX.vol S.launches[u.1].ℓ.grid := u.2.1.isLt
  rw [(H.contract.norming u.1 (by omega)).2.2.1,show u.1.val / 16 = m by omega] at hc
  obtain ⟨a,ha⟩ := B.complete hp u.2.1.val (by simpa [PTX.vol] using hc)
  obtain ⟨_,_,_,ax,gx,_⟩ := T.load hx
  have p1 := (path _ ha).tail (B.acquired hp ha hf pf)
  have p2 := CausalPo.ordinary fw (by simp [tcgen05,hf]) pw.1
  exact H.ok.base_cause (p1.trans p2.base) gx gw (ax.trans aw.symm)

end Turns
end Lachesis.AllReduce.History.Counter
