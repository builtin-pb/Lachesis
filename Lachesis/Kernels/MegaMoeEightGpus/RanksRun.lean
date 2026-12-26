import Kernels.MegaMoeEightGpus.OrderTouch
import Kernels.MegaMoeEightGpus.Ranks.Ways

/-!
# A run's events on the ranks' buffers

What the theory of the ranks' words (`Ranks/`) asks of any run: its events are finitely many, nothing precedes itself in time, a buffer's bytes start as the contract says, and a rank names each buffer at one address. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- The `n` bytes from `off` of memory `m`. -/
def wordAt (m off n : Nat) : List Loc := (List.range n).map fun b => (none, .heap m (off + b))

theorem mem_word {m off n : Nat} {l : Loc} : l ∈ wordAt m off n ↔ ∃ b < n, l = (none, .heap m (off + b)) := by
  simp only [wordAt, List.mem_map, List.mem_range, eq_comm]
theorem word_length {m off n : Nat} : (wordAt m off n).length = n := by simp [wordAt]
theorem word_ne {m off n : Nat} (h : 0 < n) : wordAt m off n ≠ [] := by intro e; have := congrArg List.length e; simp [wordAt] at this; omega
theorem word_get {m off n i : Nat} {l : Loc} (h : (wordAt m off n)[i]? = some l) : i < n ∧ l = (none, .heap m (off + i)) := by
  simp only [wordAt, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff] at h
  obtain ⟨b, ⟨h1, h2⟩, rfl⟩ := h
  simp at h1 h2; subst h2; exact ⟨h1, rfl⟩

namespace Run
variable {S : Launches} {C : Calls} (X : Run S C)

/-- What a thread's access names is its launch's. -/
theorem names_own {x : X.E} {t : Threads S} {q k b} (h : X.H.ev x = .own t q k (.acc b)) : ∀ l ∈ b.fp, Names t.1.val S.launches[t.1].ℓ.allocs.length l := by
  obtain ⟨n, j, rfl, hj⟩ := X.own_at h
  simp only [ownAt, Option.bind_eq_some_iff] at hj
  obtain ⟨r, hr, st, hs, hj⟩ := hj
  obtain ⟨z, hz⟩ := X.issues t
  obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
  exact (next_within (env_within ⟨S, t.1⟩ t.2 (X.plain t.1)) h2).2 st (List.mem_of_getElem? hs) b (List.mem_of_getElem? hj)

theorem fin : Set.Finite {e | ¬X.H.IsInit e} := by
  obtain ⟨name, inj, -, hn, -⟩ := X.he
  let own (t : Threads S) : List (Name (Threads S) Loc) := (X.all t).zipIdx.flatMap fun (r, i) => r.own.zipIdx.flatMap fun (xs, k) => xs.zipIdx.map fun (_, j) => .own t i k j
  let units (t : Threads S) : List (Name (Threads S) Loc) := (X.all t).zipIdx.flatMap fun (r, i) => r.unit.zipIdx.flatMap fun (xs, u) => xs.zipIdx.map fun (_, j) => .unit t i u j
  have hu : (⋃ t, {n | n ∈ own t ++ units t}).Finite := Set.finite_iUnion fun _ => List.finite_toSet _
  refine (hu.preimage inj.injOn).subset fun e he => ?_
  have h := hn e
  refine Set.mem_iUnion.2 ?_
  show ∃ t, name e ∈ own t ++ units t
  cases hs : name e with
  | init l =>
    rw [hs] at h
    refine (he ?_).elim
    cases hv : X.H.ev e with
    | init l v => exact ⟨l, v, hv⟩
    | _ => rw [hv] at h; simp [Prog.evAt, Event.mapE] at h
  | own t i k j =>
    rw [hs] at h
    simp only [Prog.evAt, ownAt, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, ⟨r, hr, xs, hx, hj⟩, -⟩ := h
    exact ⟨t, List.mem_append_left _ (List.mem_flatMap.2 ⟨(r, i), mem_zipIdx_of_getElem? hr, List.mem_flatMap.2 ⟨(xs, k), mem_zipIdx_of_getElem? hx, List.mem_map.2 ⟨(x, j), mem_zipIdx_of_getElem? hj, rfl⟩⟩⟩)⟩
  | unit t i u j =>
    rw [hs] at h
    simp only [Prog.evAt, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, b, ⟨xs, hx, hj⟩, -⟩ := h
    exact ⟨t, List.mem_append_right _ (List.mem_flatMap.2 ⟨(r, i), mem_zipIdx_of_getElem? hr, List.mem_flatMap.2 ⟨(xs, u), mem_zipIdx_of_getElem? hx, List.mem_map.2 ⟨(b, j), mem_zipIdx_of_getElem? hj, rfl⟩⟩⟩)⟩

theorem timely (x : X.E) : ¬X.H.InTime x x := by
  refine InTime.irrefl X.ha X.po_trans ?_ x
  let f : X.E → Nat × Nat := fun e => match X.H.ev e with | .own _ r k _ => (r.2, k) | _ => (0, 0)
  have hf {e t r k x} (h : X.H.ev e = .own t r k x) : f e = (r.2, k) := by simp only [f, h]
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) f) (fun {a b} h => ?_) (InvImage.wf f (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  obtain ⟨t, r, r', k, k', _, _, ha, hb, h⟩ := h
  rw [X.ro] at h
  show Prod.Lex _ _ (f a) (f b)
  rw [hf ha, hf hb]
  rcases h with ⟨-, h⟩ | ⟨rfl, h⟩
  exacts [.left _ _ h, .right _ h]

theorem init_ev {w : X.E} {l v} (h : X.H.ev w = .init l v) : v = S.prog.init l := by
  obtain ⟨name, hn⟩ := X.names
  have h' := hn w
  rw [h] at h'
  cases e : name w with
  | init l' => rw [e] at h'; simp [Prog.evAt, Event.mapE] at h'; obtain ⟨rfl, rfl⟩ := h'; rfl
  | own => rw [e] at h'; simp [Prog.evAt, Event.mapE] at h'
  | unit =>
    rw [e] at h'
    simp only [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
    obtain ⟨_, -, _, -, h'⟩ := h'; cases h'

/-- **A rank names a buffer at one address**: where its process has mapped it. -/
theorem address_word {x : X.E} {t : Threads S} {j r d off n : Nat} (hr : r < 8) (hd : d < 8) (hn : 0 < n) (ht : t.1.val = kernel j r) {q k b} (h : X.H.ev x = .own t q k (.acc b)) (hf : X.H.fp x = wordAt d off n) :
    X.H.address x = some (C.buffer r d) := by
  have hN := X.names_own h
  obtain ⟨-, -, ⟨e, -⟩ | ⟨-, m, hR⟩⟩ := X.launches t.1
  · have := kernel_call (j := j) hr; unfold writer kernel callOf rankOf at *; omega
  have hc := kernel_call (j := j) hr
  rw [← ht] at hc
  simp only [hc.1, hc.2] at hR
  obtain ⟨fp, op⟩ := b
  have hf' : fp.map (fun l => ((S.host.mapped.get rfl) l).1) = wordAt d off n := by rw [← hf]; simp only [Exec.fp, h]; rfl
  cases fp with
  | nil => exact (word_ne (m := d) (off := off) hn hf'.symm).elim
  | cons l fp =>
    obtain ⟨h1, h2⟩ := hN l (.head _)
    have hl : ((S.host.mapped.get rfl) l).1 = (none, .heap d (off + 0)) := by
      have := congrArg (·[0]?) hf'
      simp only [List.map_cons, List.getElem?_cons_zero] at this
      exact (word_get this.symm).2
    have ha : X.H.address x = some ((S.host.mapped.get rfl) l).2 := by simp only [Exec.address, h]; rfl
    rw [ha]
    obtain ⟨o, l⟩ := l
    obtain rfl : o = some t.1.val := h1
    have hg : (some t.1.val : Option Nat).bind (S.launches[·]?) = some S.launches[t.1] := List.getElem?_eq_getElem t.1.isLt
    cases l with
    | heap i o =>
      replace hl : (match (some t.1.val : Option Nat).bind (S.launches[·]?) with | some g => (((none, .heap (g.memory i) o) : Loc), (g.ℓ.allocs[i]?).elim ((g.multi[i - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) | none => ((some t.1.val, .heap i o), 0)).1 = (none, .heap d (off + 0)) := hl
      show some (match (some t.1.val : Option Nat).bind (S.launches[·]?) with | some g => (((none, .heap (g.memory i) o) : Loc), (g.ℓ.allocs[i]?).elim ((g.multi[i - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) | none => ((some t.1.val, .heap i o), 0)).2 = _
      rw [hg] at hl ⊢
      have hm : S.launches[t.1].memory i = d := by injection hl with _ hl; injection hl
      have hi : i < 17 := by
        have h4 : S.launches[t.1].ℓ.allocs.length = 17 := by simpa [arrs] using congrArg List.length hR.tensors
        exact h4 ▸ h2 i o rfl
      rw [hR.memories i hi] at hm
      have : i = d := by split at hm <;> [exact hm; (unfold MegaMoeEightGpus.own at hm; omega)]
      subst this
      rw [← hR.buffers i hd]
      show some ((S.launches[t.1].ℓ.allocs[i]?).elim ((S.launches[t.1].multi[i - S.launches[t.1].ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) = some (((S.launches[t.1].ℓ.allocs[i]?).map (·.base)).getD 0)
      have plain : S.launches[t.1].multi = [] := X.plain t.1
      rw [plain]
      cases S.launches[t.1].ℓ.allocs[i]? <;> rfl
    | _ => cases hl

end Run
end Lachesis.MegaMoeEightGpus
