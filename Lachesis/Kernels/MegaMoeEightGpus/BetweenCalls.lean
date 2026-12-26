import Kernels.MegaMoeEightGpus.Between

/-!
# From call to call: what a kernel finds in its rank's own words

A private word of a rank is written by the rank's launches alone (`mine_only`), and these follow one another. So the first call finds the initial value, and each next what the kernel before has left (`stands_next`), which had ended before anything of this call began. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {κ κ' : Fin S.launches.length} {j r : Nat}

/-- Every launch is a writer or a kernel of some call and rank. -/
theorem of_cases {n : Nat} {e : X.E} (h : X.Of n e) : ∃ κ : Fin S.launches.length, κ.val = n ∧ ∃ j, ∃ r : Fin 8, n = writer j r ∨ n = kernel j r := by
  obtain ⟨κ, rfl⟩ := h.fin
  exact ⟨κ, rfl, callOf κ.val, ⟨rankOf κ.val, Nat.mod_lt _ (by decide)⟩, launch_cases κ.val⟩

/-- **A writer stores only into its rank's tokens.** -/
theorem writer_region {w : X.E} (hr : r < 8) (ho : X.Of (writer j r) w) (hw : X.H.Writes w) {m o : Nat} (hl : X.H.In w (none, .heap m o)) : m = r ∧ At.token ≤ o ∧ o < At.sharedInner := by
  obtain ⟨κ, hκ⟩ := ho.fin
  obtain ⟨t, n, h⟩ := writer_write hκ hr (hκ ▸ ho) hw
  have f := (stores_facts hκ hr t h).2.2.2.2.2.2.1
  have lt : wnum t < 19992960 := wordsN_eq ▸ h.2.1
  rw [Exec.In, f] at hl
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hl
  have hb := List.mem_range.1 hb
  cases e
  refine ⟨rfl, ?_, ?_⟩ <;> unfold At.token <;> (try unfold At.sharedInner) <;> omega

variable (U : X.Each Uses)
include U

/-- What a kernel stores into a rank's buffer. -/
theorem kernel_stores {w : X.E} (hr : r < 8) (ho : X.Of (kernel j r) w) (hw : X.H.Writes w) {q o : Nat} (hq : q < 8) (hl : X.H.In w (none, .heap q o)) : (q = r ∨ Shared o) ∧ ¬(At.token ≤ o ∧ o < At.sharedInner) := by
  obtain ⟨κ, hκ⟩ := ho.fin
  have hm := (mine_iff (h := X.ksetup hκ hr)).2 (hκ ▸ ho)
  have := (U κ (X.ksetup hκ hr) ⟨w, hm⟩).stores hm hw hq hl
  rwa [(job_kernel hκ hr).2] at this

/-- **A rank's private byte is written by its own launches alone**, and in a call by its kernel alone. -/
theorem mine_only (hr : r < 8) {o : Nat} (hs : ¬Shared o) (w : X.E) (hw : X.H.Writes w) (hl : X.H.In w (none, .heap r o)) : X.H.IsInit w ∨ ∃ i, X.Of (kernel i r) w := by
  by_cases hi : X.H.IsInit w
  · exact .inl hi
  right
  obtain ⟨n, hn⟩ := of_some hi
  obtain ⟨-, -, i, q, rfl | rfl⟩ := of_cases hn
  · obtain ⟨-, h1, h2⟩ := writer_region q.isLt hn hw hl
    exact (hs (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2⟩))))))).elim
  · obtain ⟨h | h, -⟩ := kernel_stores U q.isLt hn hw hr hl
    · subst h; exact ⟨i, hn⟩
    · exact (hs h).elim

omit U in
theorem stands_iff {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel j r) (hr : r < 8) {o n v : Nat} : Stands (X.at (k := ⟨S, κ⟩) h) o n v ↔ ∀ b < n, ∃ z, Opening X j r (none, .heap r (o + b)) (v / 256 ^ b % 256) z := by
  obtain ⟨h1, h2⟩ := job_kernel hk hr
  unfold Stands buf bufOf
  rw [h1, h2]; exact .rfl

/-- **The first call finds the initial values.** -/
theorem stands_first {h : Setup ⟨S, κ⟩ C} (hk : κ.val = kernel 0 r) (hr : r < 8) {o n v : Nat} (hs : ∀ b < n, ¬Shared (o + b)) (hv : Starts S r o n v) : Stands (X.at (k := ⟨S, κ⟩) h) o n v := by
  refine (stands_iff hk hr).2 fun b hb => ?_
  obtain ⟨z, -, hz⟩ := Opening.first (X := X) (hv b hb) fun w hw hl => (mine_only U hr (hs b hb) w hw hl).imp_right fun ⟨i, hi⟩ => ⟨_, hi, (kernel_call hr).2⟩
  exact ⟨z, hz⟩

/-- **The next call finds what the kernel before has left**: its last writes, -/
theorem stands_next {h : Setup ⟨S, κ⟩ C} {h' : Setup ⟨S, κ'⟩ C} (hk : κ.val = kernel j r) (hk' : κ'.val = kernel (j + 1) r) (hr : r < 8) {o n u v : Nat} (hs : ∀ b < n, ¬Shared (o + b))
    (O : Stands (X.at (k := ⟨S, κ⟩) h) o n u) (E : Ends (X.at (k := ⟨S, κ⟩) h) o n v) : Stands (X.at (k := ⟨S, κ'⟩) h') o n v := by
  refine (stands_iff hk' hr).2 fun b hb => ?_
  obtain ⟨z0, hz0⟩ := (stands_iff hk hr).1 O b hb
  obtain ⟨z, hm, hz, top⟩ := E b hb
  have hl : buf ⟨S, κ⟩ (o + b) = (none, .heap r (o + b)) := by unfold buf bufOf; rw [(job_kernel hk hr).2]
  rw [hl] at hz top
  have hm : X.Of (kernel j r) z := hk ▸ mine_iff.1 hm
  have pz : X.H.Plain z := by
    have hm' := (mine_iff (h := h)).2 (hk ▸ hm)
    exact ((U κ h ⟨z, hm'⟩).plain hm' (.inr hz.1) hz.2.1).1
  refine ⟨z, hz0.after hz hm (kernel_call hr).2 (kernel_call hr).1 pz fun w m hw hwl a _ c => ?_⟩
  rcases mine_only U hr (hs b hb) w hw hwl with i | ⟨i, a'⟩
  · exact (a.not_init i).elim
  · obtain rfl := a.unique a'
    obtain rfl : i = j := (kernel_call hr).1.symm.trans c
    exact top w ((mine_iff (h := h)).2 (hk ▸ a)) hw hwl

/-- or as it was, if that wrote nothing there. -/
theorem stands_kept {h : Setup ⟨S, κ⟩ C} {h' : Setup ⟨S, κ'⟩ C} (hk : κ.val = kernel j r) (hk' : κ'.val = kernel (j + 1) r) (hr : r < 8) {o : Nat} (hs : ¬Shared o)
    (O : Stands (X.at (k := ⟨S, κ⟩) h) o 1 0) (E : Zeroed (X.at (k := ⟨S, κ⟩) h) o) : Stands (X.at (k := ⟨S, κ'⟩) h') o 1 0 := by
  have hs' : ∀ b < 1, ¬Shared (o + b) := fun b hb => by obtain rfl : b = 0 := by omega
                                                        exact hs
  rcases E with no | E
  · refine (stands_iff hk' hr).2 fun b hb => ?_
    obtain ⟨z0, hz0⟩ := (stands_iff hk hr).1 O b hb
    refine ⟨z0, hz0.keep fun w n hw hwl a _ c => ?_⟩
    obtain rfl : b = 0 := by omega
    rcases mine_only U hr hs w hw hwl with i | ⟨i, a'⟩
    · exact a.not_init i
    · obtain rfl := a.unique a'
      obtain rfl : i = j := (kernel_call hr).1.symm.trans c
      refine no w ((mine_iff (h := h)).2 (hk ▸ a)) hw ?_
      unfold buf bufOf; rw [(job_kernel hk hr).2]; exact hwl
  · exact stands_next U hk hk' hr hs' O E

omit U in
/-- **Once a kernel has begun its rank's kernel of the call before has ended**, and so had begun. -/
theorem over_before {h' : Setup ⟨S, κ'⟩ C} (hk' : κ'.val = kernel (j + 1) r) (hr : r < 8) (b : Begun (X.at (k := ⟨S, κ'⟩) h')) : ∃ κ : Fin S.launches.length, κ.val = kernel j r ∧ ∀ h : Setup ⟨S, κ⟩ C, Over (X.at (k := ⟨S, κ⟩) h) ∧ Begun (X.at (k := ⟨S, κ⟩) h) := by
  obtain ⟨e, he⟩ := b
  have he := hk' ▸ mine_iff.1 he
  have lt : kernel j r < S.launches.length := by have := κ'.isLt; unfold kernel at *; omega
  refine ⟨⟨_, lt⟩, rfl, fun h => ?_⟩
  have all : Over (X.at (k := ⟨S, ⟨_, lt⟩⟩) h) := fun t => Run.ended (X := X) (t := ⟨⟨_, lt⟩, t⟩) he (earlier hr (Nat.lt_succ_self j))
  obtain ⟨t⟩ := X.a_thread ⟨_, lt⟩
  obtain ⟨x, n, q, hx⟩ := all t
  exact ⟨all, x, mine_iff.2 (.own hx)⟩

omit U in
/-- An induction over a rank's calls. -/
theorem each_call {P : ∀ {k : Job}, World k C → Prop} (first : ∀ {κ r} (h : Setup ⟨S, κ⟩ C), r < 8 → κ.val = kernel 0 r → P (X.at (k := ⟨S, κ⟩) h))
    (next : ∀ {κ κ' j r} (h : Setup ⟨S, κ⟩ C) (h' : Setup ⟨S, κ'⟩ C), r < 8 → κ.val = kernel j r → κ'.val = kernel (j + 1) r → Over (X.at (k := ⟨S, κ⟩) h) → Begun (X.at (k := ⟨S, κ⟩) h) → P (X.at (k := ⟨S, κ⟩) h) → P (X.at (k := ⟨S, κ'⟩) h')) : X.Each P := by
  suffices key : ∀ j {κ : Fin S.launches.length} (h : Setup ⟨S, κ⟩ C) {r}, r < 8 → κ.val = kernel j r → Begun (X.at (k := ⟨S, κ⟩) h) → P (X.at (k := ⟨S, κ⟩) h) from
    fun κ h b => key _ h h.gpu h.number b
  intro j
  induction j with
  | zero => intro κ h r hr hk _; exact first h hr hk
  | succ j ih =>
    intro κ' h' r hr hk' b
    obtain ⟨κ, hk, hb⟩ := over_before hk' hr b
    have h := X.ksetup hk hr
    exact next h h' hr hk hk' (hb h).1 (hb h).2 (ih h hr hk (hb h).2)

omit U in
theorem private_ {o : Nat} (h : o < 20 ∨ 28 ≤ o ∧ o < 128 ∨ 768 ≤ o ∧ o < 17152 ∨ 37632 ≤ o ∧ o < 21140224) : ¬Shared o := by
  unfold Shared At.token At.sharedInner; omega

/-- **Every kernel that has begun finds the words that need no total**: the grid's, the count of calls, and the counters of the 384 experts. -/
theorem begins (H : ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Begun (X.at h) → Begins (X.at h) → Over (X.at h) → Closes (X.at h)) : X.Each Begins := by
  refine each_call (fun {κ r} h hr hk => ?_) fun {κ κ' j r} h h' hr hk hk' ov b O => ?_
  · obtain ⟨ds, hc, -⟩ := X.hosted
    obtain ⟨-, h1, h2⟩ := hc.buffers r hr
    have hj : (⟨S, κ⟩ : Job).j = 0 := (job_kernel hk hr).1
    refine ⟨stands_first U hk hr (fun b _ => private_ (by omega)) ?_, stands_first U hk hr (fun b _ => private_ (by omega)) ?_, stands_first U hk hr (fun b _ => private_ (by omega)) ?_, fun o ho => stands_first U hk hr (fun b _ => private_ (by omega)) (h2 o (by omega) (by unfold At.words; omega))⟩ <;> rw [hj, Nat.add_zero]
    · exact h1 (0, _) (by simp [after])
    · exact h1 (4, _) (by simp [after])
    · exact h1 (16, _) (by simp [after])
  · have hj : (⟨S, κ'⟩ : Job).j = (⟨S, κ⟩ : Job).j + 1 := by rw [(job_kernel hk hr).1, (job_kernel hk' hr).1]
    have E := H κ h b O ov
    refine ⟨?_, ?_, ?_, fun o ho => stands_kept U hk hk' hr (private_ (by omega)) (O.counts o ho) (E.counts o ho)⟩ <;> rw [hj]
    · exact stands_next U hk hk' hr (fun b _ => private_ (by omega)) O.grid E.grid
    · exact stands_next U hk hk' hr (fun b _ => private_ (by omega)) O.grid' E.grid'
    · exact stands_next U hk hk' hr (fun b _ => private_ (by omega)) O.calls E.calls

/-- **And all other words of its rank**, once the totals are told. -/
theorem opened (B : X.Each Begins) (H : ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Begun (X.at h) → Opened (X.at h) → Over (X.at h) → Clears (X.at h)) : X.Each Opened := by
  have key : X.Each fun W => Begun W → ∀ o : Nat, 28 ≤ o ∧ o < 128 ∨ 768 ≤ o ∧ o < 17152 ∨ 37632 ≤ o ∧ o < 21140224 → Stands W o 1 0 := by
    refine each_call (fun {κ r} h hr hk _ o ho => ?_) fun {κ κ' j r} h h' hr hk hk' ov b O b' o ho => ?_
    · obtain ⟨ds, hc, -⟩ := X.hosted
      obtain ⟨-, -, h2⟩ := hc.buffers r hr
      exact stands_first U hk hr (fun b _ => private_ (by omega)) (h2 o (by omega) (by unfold At.words; omega))
    · have E := B κ h b
      by_cases hc : 768 ≤ o ∧ o < 3840
      · exact (B κ' h' b').counts o hc
      · exact stands_kept U hk hk' hr (private_ (by omega)) (O b o ho) (H κ h b ⟨E.grid, E.grid', E.calls, fun o h1 h2 => O b o (by omega)⟩ ov o (by omega))
  intro κ h b
  have E := B κ h b
  exact ⟨E.grid, E.grid', E.calls, fun o h1 h2 => key κ h b b o (by omega)⟩

end Run
end Lachesis.MegaMoeEightGpus
