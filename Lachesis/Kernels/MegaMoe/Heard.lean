import Kernels.MegaMoe.RowsV

/-! # What every lane says at a vote, a sum, a shuffle -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What a lane offers at a sum or a vote. -/
theorem offers {W : World k d C} {u : Thread k} {i' : Nat} {r' : Rec} (g4 : (W.runs u)[i']? = some r') {l : Loc} {f : Offer} {y : Offers} (g8 : MeetR r' l f y) {i : Instr Nat} (hl : line (W.pc u i') = (none, i)) : ∃ told pick, i.step (env k d u) (W.st u i') told pick = some (r', W.st u (i' + 1)) := by
  have N := W.nx g4
  rcases N.next with hv | hf
  · exact N.step_of hl hv
  · exfalso
    rw [(N.fails hl hf).1] at g8
    obtain ⟨a, b, hm⟩ := g8
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    rw [List.mem_singleton.1 h1] at h2; simp at h2

namespace World
/-- Each lane of the warp is heard at a meeting that has returned. -/
theorem heard_all {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hw : ∃ (k' : Nat) (sm : Strength Rd) (v : Val), rc.own[k']? = some [.acc ⟨[(env k d t).meet full (W.st t i).meets], .read sm (.wait (.reached ((env k d t).peers full))) v⟩]) {l : Loc} {o : Offer} {y : Offers} (hme : MeetR rc l o y) (q : Fin 32) : ∃ f, y q = some f := by
  obtain ⟨k', sm, w1, h3⟩ := hw
  obtain ⟨-, hl2, -⟩ := meets_at hr hme
  rw [W.set.peers, meet_word] at h3
  obtain ⟨b, hb⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.runs t i k' 0 = some _)
  obtain ⟨_, _, _, u, hlane, a', ⟨i', k'', s1, u1, hev, j', o', ins', h'⟩, _⟩ := World.all_joined hb q
  obtain ⟨a1, b1, h1⟩ := id hme
  exact ⟨o', (W.met t i a1 b1 _ _ _ ((own_of hr).2 h1) q o').2 ⟨u, i', k'', j', ins', by rw [hl2]; exact h', hlane⟩⟩

/-- A mate's number `tm` at the meeting where `t` is at `i`. -/
def Says (W : World k d C) (t : Thread k) (i q : Nat) (tm : Term) (n : Nat) : Prop :=
  ∃ (u : Thread k) (i' : Nat), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q ∧ i' < (W.runs u).length ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = W.pc t i ∧ n = tm.eval (W.ρ u i')

/-- A shuffle by a lane's number. -/
theorem shfl_idx {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {x p : Nat} {a b m : Src Nat} (hl : line (W.pc t i) = (none, .shfl .idx x p a b (.imm 31) m)) (hxp : x ≠ p) {ta tb : Term} (ha : rd (bankAt (W.pc t i)) a = some ta) (hb : rd (bankAt (W.pc t i)) b = some tb) (hq : tb.eval (W.ρ t i) < 32) :
    ∃ n, Says W t i (tb.eval (W.ρ t i)) ta n ∧ (W.st t (i + 1)).regs x = some (n % 2 ^ 32) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  have hs0 := hs
  have vb := rd_ok N.win N.lt32 N.on.2 hb
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨q, hvb, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vc, hvc, hs⟩ := hs
  rw [vb] at hvb; cases hvb; cases hvc
  generalize tb.eval (W.ρ t i) = q at hq hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k d t).lane.val < 32 := (env k d t).lane.isLt
  have hsrc : (shflSrc .idx (env k d t).lane q 31).1 % 32 = q := idx_src _ hln q hq
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .shfl .idx x p a b (.imm 31) m) := by rw [hpc]; exact hl
  have g10 := g9 (by rw [hlu]; rfl)
  rw [hlu] at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  obtain rfl : ta = tm := by rw [show (W.st u i').pc = W.pc t i from hpc, ha] at h5; exact Option.some.inj h5
  refine ⟨_, ⟨u, i', g1, g2, g3.trans hsrc, hiu, g5, g6, hpc, rfl⟩, ?_⟩
  rw [h2]
  simp only [argOf, h6, Option.map_some, Option.some.injEq] at g10
  simp only [set_regs, hxp, ite_false, ite_true, g10]

theorem _root_.Lachesis.MegaMoe.up_src : ∀ l < 32, ∀ d < 32, (shflSrc .up l d 0).1 % 32 = if d ≤ l then l - d else l := by decide

/-- A shuffle from a lane below. -/
theorem shfl_up {t : Thread k} {i dd : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {x p : Nat} {a m : Src Nat} (hq : dd < 32) (hl : line (W.pc t i) = (none, .shfl .up x p a (.imm dd) (.imm 0) m)) (hxp : x ≠ p) {ta : Term} (ha : rd (bankAt (W.pc t i)) a = some ta) :
    ∃ n, Says W t i (if dd ≤ ln t then ln t - dd else ln t) ta n ∧ (W.st t (i + 1)).regs x = some (n % 2 ^ 32) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  have hs0 := hs
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vb, hvb, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vc, hvc, hs⟩ := hs
  cases hvb; cases hvc
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k d t).lane.val < 32 := (env k d t).lane.isLt
  have hsrc : (shflSrc .up (env k d t).lane dd 0).1 % 32 = if dd ≤ ln t then ln t - dd else ln t := up_src _ hln dd hq
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .shfl .up x p a (.imm dd) (.imm 0) m) := by rw [hpc]; exact hl
  have g10 := g9 (by rw [hlu]; rfl)
  rw [hlu] at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  obtain rfl : ta = tm := by rw [show (W.st u i').pc = W.pc t i from hpc, ha] at h5; exact Option.some.inj h5
  refine ⟨_, ⟨u, i', g1, g2, g3.trans hsrc, hiu, g5, g6, hpc, rfl⟩, ?_⟩
  rw [h2]
  simp only [argOf, h6, Option.map_some, Option.some.injEq] at g10
  simp only [set_regs, hxp, ite_false, ite_true, g10]

/-- A sum over the warp: what each lane says. -/
theorem sum_all {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {o : AluOp} {e x : Nat} {a m : Src Nat} (hl : line (W.pc t i) = (none, .redux o e x a m)) {ta : Term} (ha : rd (bankAt (W.pc t i)) a = some ta) :
    ∃ ins : Offers, (W.st t (i + 1)).regs x = some (reduxOf o e ins) ∧ ∀ q : Fin 32, ∃ n, Says W t i q.val ta n ∧ (ins q).map (·.arg) = some (n % 2 ^ 32) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  have hs0 := hs
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  cases h1
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  refine ⟨told.ins, by rw [h2]; simp [set_regs], fun q => ?_⟩
  obtain ⟨f, h4⟩ := heard_all hr hd ⟨1, sm, v, hw⟩ h3 q
  have hsite := meet_site hs hf h4
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .redux o e x a m) := by rw [hpc]; exact hl
  obtain ⟨told', pick', hs'⟩ := offers g4 g8 hlu
  simp only [Instr.step] at hs'
  replace hs' := bind_iff.1 hs'; obtain ⟨va', hva', hs'⟩ := hs'
  have g10 := congrArg Offer.arg (meet_arg hs' (by simp) g8).1
  simp only at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  obtain rfl : ta = tm := by rw [show (W.st u i').pc = W.pc t i from hpc, ha] at h5; exact Option.some.inj h5
  refine ⟨_, ⟨u, i', g1, g2, g3, hiu, g5, g6, hpc, rfl⟩, ?_⟩
  rw [h6] at hva'; cases hva'
  rw [h4, Option.map_some, g10]

/-- A ballot: what each lane says. -/
theorem vote_all {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {x : Nat} {a m : Src Nat} (hl : line (W.pc t i) = (none, .vote .ballot x a false m)) {ta : Term} (ha : rd (bankAt (W.pc t i)) a = some ta) :
    ∃ ins : Offers, (W.st t (i + 1)).regs x = some (voteOf .ballot ins) ∧ ∀ q : Fin 32, ∃ n, Says W t i q.val ta n ∧ (ins q).any (·.arg != 0) = (n != 0) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  have hs0 := hs
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  cases h1
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  refine ⟨told.ins, by rw [h2]; simp [set_regs], fun q => ?_⟩
  obtain ⟨f, h4⟩ := heard_all hr hd ⟨1, sm, v, hw⟩ h3 q
  have hsite := meet_site hs hf h4
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .vote .ballot x a false m) := by rw [hpc]; exact hl
  obtain ⟨told', pick', hs'⟩ := offers g4 g8 hlu
  simp only [Instr.step] at hs'
  replace hs' := bind_iff.1 hs'; obtain ⟨va', hva', hs'⟩ := hs'
  have g10 := congrArg Offer.arg (meet_arg hs' (by simp) g8).1
  simp only at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  obtain rfl : ta = tm := by rw [show (W.st u i').pc = W.pc t i from hpc, ha] at h5; exact Option.some.inj h5
  refine ⟨_, ⟨u, i', g1, g2, g3, hiu, g5, g6, hpc, rfl⟩, ?_⟩
  rw [h6] at hva'; cases hva'
  rw [h4, Option.any_some, g10]
  cases hz : (ta.eval (W.ρ u i') != 0) <;> rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.vote_all
#print axioms Lachesis.MegaMoe.World.sum_all
#print axioms Lachesis.MegaMoe.World.shfl_up
#print axioms Lachesis.MegaMoe.World.shfl_idx
