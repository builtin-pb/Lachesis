import Proofs.Kit.Facts

/-!
# One physical word through the three buffers

Fix a word in one rank's memory. A call can send it or leave it unused.
Either half of the buffer has just one sender for that word, regardless
of the row count. The owner polls its own copy and clears it in the
following call. All three kinds of events are indexed by the call they
occur in, so the first call can clear what was already dirty at entry.
-/

namespace Lachesis.AllReduce
open Exec

structure Word (L E : Type) where
  fp : List L
  /-- The calls that fill this buffer are congruent to this number modulo three. -/
  phase : Nat
  push : Nat → E → Prop
  clear : Nat → E → Prop
  read : Nat → E → Prop

namespace Word

def Store {L E : Type} (W : Word L E) (i : Nat) (x : E) : Prop := W.push i x ∨ W.clear i x

def Use {L E : Type} (W : Word L E) (x : E) : Prop := ∃ i, W.Store i x ∨ W.read i x

variable {I : Ids} {E : Type} (W : Word I.Loc E) (X : Exec I E)

/-- Facts local to the two texts and their launches, including executions
stopped part way through a call. An earlier use followed by a clear entails
one successful test per word, even before we know that the reload after it
is full. No order between a clear and a peer's store is assumed. -/
structure Good : Prop where
  length : W.fp.length = 4
  bytes : ∀ l ∈ W.fp, (X.space l).bits = 8
  writes : ∀ e l, l ∈ W.fp → X.Writes e → X.In e l → ¬X.IsInit e → ∃ i, W.Store i e
  pushes : ∀ i p, W.push i p → X.Writes p ∧ ¬X.IsInit p ∧ X.fp p = W.fp ∧
    ∃ n < 2^32, X.wv p = .num n ∧ n ≠ 2^31
  clears : ∀ i c, W.clear i c → X.Writes c ∧ X.Reads c ∧ X.fp c = W.fp ∧ X.wv c = .num (2^31)
  reads : ∀ i r, W.read i r → X.Reads r ∧ ¬X.Writes r ∧ X.fp r = W.fp
  strong : ∀ a b, W.Use a → W.Use b → X.MorallyStrong a b
  fill : ∀ i a, W.push i a ∨ W.read i a → i % 3 = W.phase
  erase : ∀ i c, W.clear i c → i % 3 = (W.phase + 1) % 3
  push_once : ∀ i p q, W.push i p → W.push i q → p = q
  clear_once : ∀ i c d, W.clear i c → W.clear i d → c = d
  sender : ∀ i j p q, W.push i p → W.push j q → i < j → p ≠ q ∧ X.Cause p q
  owner : ∀ i j c d, W.clear i c → W.clear j d → i < j → c ≠ d ∧ X.Cause c d
  read_clear : ∀ i j r c, W.read i r → W.clear j c → i < j → X.ProxyPreserved r c
  clear_read : ∀ i j c r, W.clear i c → W.read j r → i < j → X.Cause c r
  /-- The word starts empty or the first push has cleared it before use. -/
  first : ∀ i r, W.read i r →
    ((∀ l ∈ W.fp, ∃ w, X.IsInit w ∧ X.rf w l r) → X.rv r = .num (2^31)) ∨
      ∃ c, W.clear 0 c ∧ 0 < i
  /-- The owner must have passed a test on this word before clearing it. -/
  used : ∀ i j p c, W.push i p → W.clear j c → i < j → ∃ r, W.read i r ∧ X.rv r ≠ .num (2^31)
  /-- An earlier use has its clear by the time the owner polls again. -/
  cleaned : ∀ i j p r, W.push i p → W.read j r → i < j → ∃ c, W.clear (i+1) c

/-- The only order needed between ranks. We will get it from a sum in
the previous norm, after ruling out older values for such a sum. -/
def Drift : Prop := ∀ i j e p, W.read i e ∨ W.clear i e → W.push j p → i+2 ≤ j → X.Before e p

namespace Good

variable {W X} (g : W.Good X) (h : X.Admitted)
    {i j : Nat} {p q c d r w : E} {l : I.Loc}

include g

theorem some_byte : ∃ l, l ∈ W.fp := List.exists_mem_of_ne_nil _ fun f => by
  have := g.length
  simp [f] at this

theorem store (hw : W.Store i w) :
    X.Writes w ∧ ¬X.IsInit w ∧ X.fp w = W.fp ∧ ∃ n < 2^32, X.wv w = .num n := by
  rcases hw with hp | hc
  · obtain ⟨a,b,f,n,hn,v,-⟩ := g.pushes i w hp
    exact ⟨a,b,f,n,hn,v⟩
  · obtain ⟨a,b,f,v⟩ := g.clears i w hc
    exact ⟨a,b.not_init,f,2^31,by decide,v⟩

theorem hit (hw : W.Store i w) (hl : l ∈ W.fp) : X.In w l := by
  rwa [In, (g.store hw).2.2.1]

theorem overlap (hp : W.Store i p) (hq : W.Store j q) : X.Overlap p q := by
  obtain ⟨l, hl⟩ := g.some_byte
  exact ⟨l, g.hit hp hl, g.hit hq hl⟩

theorem apart (hp : W.push i p) (hc : W.clear j c) : p ≠ c := by
  rintro rfl
  obtain ⟨-, -, -, _, _, hv, hne⟩ := g.pushes _ _ hp
  exact hne (Val.num.inj (hv.symm.trans (g.clears _ _ hc).2.2.2))

include h

theorem co_push (hp : W.push i p) (hq : W.push j q) (ij : i < j) : X.co p q :=
  let e := g.sender _ _ _ _ hp hq ij
  h.co_of_cause (g.pushes _ _ hp).1 (g.pushes _ _ hq).1
    (g.overlap (.inl hp) (.inl hq)) e.1 e.2

theorem co_clear (hc : W.clear i c) (hd : W.clear j d) (ij : i < j) : X.co c d :=
  let e := g.owner _ _ _ _ hc hd ij
  h.co_of_cause (g.clears _ _ hc).1 (g.clears _ _ hd).1
    (g.overlap (.inr hc) (.inr hd)) e.1 e.2

/-- A byte from a store supplies all four bytes, with the store's bits. -/
theorem whole (hr : W.read i r) (hw : W.Store j w) (rf : X.rf w l r) :
    X.ReadsFrom w r ∧ X.rv r = X.wv w := by
  obtain ⟨rd, -, fr⟩ := g.reads _ _ hr
  obtain ⟨-, -, fw, n, small, val⟩ := g.store hw
  have src : X.ReadsFrom w r := by
    refine h.readsFrom rf (g.strong _ _ ⟨_, .inl hw⟩ ⟨_, .inr hr⟩).atomic ?_
    intro z b hz
    by_cases ini : X.IsInit z
    · exact .inl ini
    obtain ⟨wz, -, lz, lr⟩ := h.wf.rf_wf _ _ _ hz
    rw [In, fr] at lr
    obtain ⟨k, hk⟩ := g.writes _ _ lr wz lz ini
    exact .inr (.inl (g.strong _ _ ⟨k, .inl hk⟩ ⟨_, .inr hr⟩).atomic)
  exact ⟨src, h.rv_eq rd src.2 (fw.trans fr.symm)
    (.inr ⟨n, 8, val, by rw [fr]; exact g.bytes, by rw [fr, g.length]; exact small⟩)⟩

/-- Nonempty words must come from payloads. The call number is still unknown. -/
theorem source (hr : W.read i r) (full : X.rv r ≠ .num (2^31)) :
    ∃ j p, W.push j p ∧ X.ReadsFrom p r ∧ X.rv r = X.wv p := by
  obtain ⟨rd, nw, fr⟩ := g.reads _ _ hr
  by_cases init : ∀ l ∈ W.fp, ∃ w, X.IsInit w ∧ X.rf w l r
  · rcases g.first _ _ hr with h0 | ⟨c, hc, pos⟩
    · exact (full (h0 init)).elim
    obtain ⟨l, hl⟩ := g.some_byte
    obtain ⟨w, ini, rf⟩ := init l hl
    obtain ⟨wc, ic, -⟩ := g.store (.inr hc)
    exact (h.no_read_init rf ini wc (g.hit (.inr hc) hl) ic
      (fun eq => nw (eq ▸ wc)) (g.clear_read _ _ _ _ hc hr pos)).elim
  push Not at init
  obtain ⟨l, hl, ne⟩ := init
  obtain ⟨w, rf⟩ := h.wf.rf_total r l rd (by rwa [In,fr])
  obtain ⟨wr, -, wr_l, -⟩ := h.wf.rf_wf _ _ _ rf
  obtain ⟨j, hw⟩ := g.writes _ _ hl wr wr_l (fun hi => ne w hi rf)
  obtain ⟨all, v⟩ := g.whole h hr hw rf
  rcases hw with hp | hc
  · exact ⟨j, w, hp, all, v⟩
  · exact (full (v.trans (g.clears _ _ hc).2.2.2)).elim

end Good
end Word
end Lachesis.AllReduce
