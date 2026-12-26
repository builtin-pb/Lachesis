import Kernels.GemmListener.LifeBase

/-! # Which entries of the lists reach into other blocks -/

namespace Lachesis.GemmListener
open Front

def Act.far : Act → Bool
  | .arrive .. | .ask _ | .load .. | .mma .. | .commit .. | .alloc => true
  | _ => false

variable (k : KLaunch) (c w l W : Nat) (a : Nat → Nat) (V : Nat)

/-- Goes through a list whose entries stand there one by one, and leaves those that reach out. -/
local macro "far_list" h:ident hf:ident : tactic => `(tactic| (
  simp only [List.mem_append, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false, and_false, List.mem_map, List.mem_range] at $h:ident
  repeat' first | (refine Or.elim $h ?_ ?_ <;> clear $h <;> intro $h:ident) | (refine And.elim (fun _ _ => ?_) $h; clear $h; rename_i $h:ident)
  all_goals cases $h:ident
  all_goals first | cases $hf:ident | skip))

/-- An entry that reaches into another block, or may, and its place on the list. -/
inductive Far : Entry → Prop
  | alloc {x} (hw : w = 0) (hv : x.v = 0) (hj : x.j = 0) (hi : x.i = 791) (hx : x.act = .alloc) : Far x
  | own {x o tx wr s} (hx : x.act = .arrive (rk k c) o tx wr s) : Far x
  | back {x v wr s} (hw : w = 1 → rk k c = 0) (hv : v < V) (hxv : x.v = v + 1) (hx : x.act = .arrive 0 (backAt (v % 2)) 0 wr s) : Far x
  | ans {x v wr s} (hw : w = 1 ∧ rk k c = 0 ∧ l < 4) (hv : v < V) (hxv : x.v = v + 1) (hx : x.act = .arrive l (ansAt (v % 2)) 16 wr s) : Far x
  | ask {x v} (hw : w = 1 ∧ rk k c = 0) (hv : v < V) (hxv : x.v = v + 1) (hx : x.act = .ask (v % 2)) : Far x
  | load {x v j} {ds : List Nat} {o b X Y Z} (hw : w = 2) (hv : v < V) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .load ds o (fullAt ((v * steps k + j) % 8)) b X Y Z)
      (hd : ∀ r ∈ ds, r < 4 ∧ (rk k c, Wd.part x.i) ∈ Wd.sources r) : Far x
  | mma {x v j s b q} (hw : w = 0 ∧ rk k c % 2 = 0) (hl : x.lead = true) (hv : v < V) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .mma s (v % 4) b q) : Far x
  | empty {x v j} (hw : w = 0 ∧ rk k c % 2 = 0) (hv : v < V) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .commit (emptyAt ((v * steps k + j) % 8)) [0, 1, 2, 3]) : Far x
  | heard {x v j wr s} (hw : w = 3 ∧ rk k c % 2 = 1) (hv : v < V) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .arrive (lead (rk k c)) (fullAt ((v * steps k + j) % 8)) 0 wr s) : Far x
  | hear {x v j r wr s} (hw : w = 3 ∧ r < 4 ∧ rk k c % 2 = r % 2) (hv : v < V) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .arrive r (emptyAt ((v * steps k + j) % 8)) 0 wr s) : Far x
  | tfull {x v} (hw : w = 0 ∧ rk k c % 2 = 0) (hv : v < V) (hxv : x.v = v + 1) (hxj : x.j = steps k + 1) (hx : x.act = .commit (tfullAt (v % 4)) [rk k c, rk k c + 1]) : Far x
  | tempty {x v wr s} (hw : 4 ≤ w) (hv : v < V) (hxv : x.v = v + 1) (hx : x.act = .arrive (lead (rk k c)) (temptyAt (v % 4)) 0 wr s) : Far x
  | gone {x wr s} (hw : w = 0) (hxv : x.v = V + 1) (hx : x.act = .arrive (mate (rk k c)) doneAt 0 wr s) : Far x

variable {k c w l W a V} {x : Entry}

theorem opening_near (h : x ∈ opening k c w l W) : x.act.far = false := by
  have : (opening k c w l W).all (fun x => !x.act.far) = true := by
    unfold opening
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, setUp, initFence, op, Act.far, Bool.not_false, and_true, true_and, apply_ite (List.all · _), List.all_map]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> split <;> simp [Act.far]
  simpa using List.all_eq_true.1 this x h

theorem reading_far {v j m : Nat} {i : Fin 5 → Nat} (h : x ∈ reading v j m i) (hf : x.act.far = true) (hw : w = 1 → rk k c = 0) (hv : v < V) : Far k c w l V x := by
  unfold reading at h
  far_list h hf
  exact .back hw hv rfl rfl

theorem loading_far {v : Nat} (h : x ∈ loading k c w l W a v) (hf : x.act.far = true) (hr : rk k c < 4) (hw : w = 2) (hv : v < V) : Far k c w l V x := by
  unfold loading at h
  dsimp only at h
  rw [List.mem_append, List.mem_append, List.mem_append, mem_loop] at h
  rcases h with ((h | ⟨j, -, hj, h⟩) | h) | h
  · simp only [List.mem_ite_nil_right] at h
    obtain ⟨h0, h⟩ := h
    far_list h hf
    exact .own (by rw [h0])
  · unfold load1 at h
    dsimp only at h
    rw [Nat.zero_add] at hj
    have hp : ∀ n, (n = 428 ∨ n = 473) → Wd.part (n + 28 + (if n = 428 then 0 else 1)) = 0 ∧ Wd.part (n + 34 + (if n = 428 then 0 else 1)) = 1 := by rintro n (rfl | rfl) <;> decide
    obtain ⟨p0, p1⟩ := hp (if j < 8 then 428 else 473) (by split <;> simp)
    generalize (if j < 8 then 428 else 473) = n at *
    generalize hr' : rk k c = r at *
    far_list h hf
    · exact .own (by rw [hr'])
    · refine .load hw hv hj rfl rfl rfl ?_
      simp only [p0, hr']
      interval_cases r <;> decide
    · refine .load hw hv hj rfl rfl rfl ?_
      simp only [p1, hr']
      interval_cases r <;> decide
  · far_list h hf
  · exact reading_far h hf (by omega) hv

theorem listening_far {v : Nat} (h : x ∈ listening k c w v) (hf : x.act.far = true) (hr : rk k c < 4) (hw : w = 3) (hv : v < V) : Far k c w l V x := by
  unfold listening at h
  dsimp only at h
  rw [List.mem_append, List.mem_append, List.mem_append, mem_loop] at h
  rcases h with ((h | ⟨j, -, hj, h⟩) | h) | h
  · far_list h hf
  · rw [Nat.zero_add] at hj
    unfold hear1 at h
    dsimp only at h
    far_list h hf
    · exact .heard ⟨hw, ‹_›⟩ hv hj rfl rfl rfl
    · exact .hear ⟨hw, by omega, by omega⟩ hv hj rfl rfl rfl
    · exact .hear ⟨hw, by omega, by omega⟩ hv hj rfl rfl rfl
  · far_list h hf
  · exact reading_far h hf (by omega) hv

theorem asking_far {v : Nat} (h : x ∈ asking w l v) (hf : x.act.far = true) (hw : w = 1 ∧ rk k c = 0) (hv : v < V) : Far k c w l V x := by
  unfold asking at h
  dsimp only at h
  rw [List.mem_append] at h
  rcases h with h | h
  · far_list h hf
    · exact .own (by rw [hw.2])
    · exact .ans ⟨hw.1, hw.2, ‹_›⟩ hv rfl rfl
    · exact .ask hw hv rfl rfl
  · exact reading_far h hf (by omega) hv

theorem multiplying_far {v : Nat} (h : x ∈ multiplying k c w v) (hf : x.act.far = true) (hw : w = 0) (hv : v < V) : Far k c w l V x := by
  unfold multiplying at h
  dsimp only at h
  split at h
  · rename_i hr
    rw [List.mem_append, List.mem_append, List.mem_append, mem_loop] at h
    rcases h with ((h | h) | ⟨j, -, hj, h⟩) | h
    · exact reading_far h hf (by omega) hv
    · far_list h hf
    · rw [Nat.zero_add] at hj
      unfold mul1 at h
      dsimp only at h
      far_list h hf
      iterate 4 exact .mma ⟨hw, hr⟩ rfl hv hj rfl rfl rfl
      exact .empty ⟨hw, hr⟩ hv hj rfl rfl rfl
    · far_list h hf
      exact .tfull ⟨hw, hr⟩ hv rfl rfl rfl
  · exact reading_far h hf (by omega) hv

theorem storing_far {v : Nat} (h : x ∈ storing k c w l a v) (hf : x.act.far = true) (hw : 4 ≤ w) (hv : v < V) : Far k c w l V x := by
  unfold storing at h
  dsimp only at h
  have hrow : ∀ {m}, x ∉ scaleRow k c w l a v m := fun h => by unfold scaleRow at h; split at h <;> (try split at h) <;> far_list h hf
  have hcol : ∀ {m}, x ∉ scaleCol k c w l a v m := fun h => by unfold scaleCol at h; split at h <;> (try split at h) <;> far_list h hf
  have hsc : ∀ {q m i}, x ∉ scales k v q m i := fun h => by
    unfold scales at h
    simp only [List.mem_ite_nil_right, List.mem_map] at h
    obtain ⟨-, _, -, rfl⟩ := h; cases hf
  have hco : ∀ {q m i i'}, x ∉ copied k c w a v q m i i' := fun h => by unfold copied at h; dsimp only at h; far_list h hf
  have hsd : ∀ {q m i i' i''}, x ∈ scaled k c w l a v q m i i' i'' → Far k c w l V x := fun h => by
    unfold scaled at h; dsimp only at h
    simp only [List.mem_append, List.mem_map, List.mem_ite_nil_right] at h
    rcases h with (((⟨-, h⟩ | h) | ⟨-, h⟩) | ⟨_, -, rfl⟩) | h
    · far_list h hf
    · far_list h hf
    · far_list h hf
      exact .tempty hw hv rfl rfl
    · cases hf
    · far_list h hf
  simp only [List.mem_append, hrow, hcol, hsc, hco, or_false] at h
  rcases h with (((h | h) | h) | h) | h
  · exact reading_far h hf (by omega) hv
  all_goals exact hsd h

theorem closing_far (h : x ∈ closing k c w V) (hf : x.act.far = true) : Far k c w l V x := by
  unfold closing at h
  dsimp only at h
  split at h
  · simp only [List.mem_map] at h; obtain ⟨_, -, rfl⟩ := h; cases hf
  split at h
  · far_list h hf
  split at h
  · simp only [List.mem_append, List.mem_ite_nil_right] at h
    rcases h with (((h | h) | h) | ⟨-, h⟩) | h
    · far_list h hf
    · split at h
      · simp only [List.mem_map] at h; obtain ⟨_, -, rfl⟩ := h; cases hf
      · far_list h hf
        exact .gone ‹_› rfl rfl
    · far_list h hf
    · far_list h hf
      exact .gone ‹_› rfl rfl
    · far_list h hf
  · cases h

/-- **Every entry that reaches into another block is one of `Far`'s.** -/
theorem far_acts (h : x ∈ acts k c w l W a V) (hf : x.act.far = true) (hr : rk k c < 4) : Far k c w l V x := by
  unfold acts at h
  rw [List.mem_append, List.mem_append, List.mem_append, mem_loop] at h
  rcases h with ((h | h) | ⟨v, -, hv, h⟩) | h
  · rw [opening_near h] at hf; cases hf
  · unfold before op at h
    split at h
    · far_list h hf
      exact .alloc ‹_› rfl rfl rfl rfl
    split at h
    · far_list h hf
    · cases h
  · rw [Nat.zero_add] at hv
    unfold visit at h
    split at h
    · exact loading_far h hf hr ‹_› hv
    split at h
    · exact listening_far h hf hr ‹_› hv
    split at h
    · exact asking_far h hf ‹_› hv
    split at h
    · exact multiplying_far h hf ‹_› hv
    split at h
    · exact storing_far h hf ‹_› hv
    · cases h
  · exact closing_far h hf

end Lachesis.GemmListener
