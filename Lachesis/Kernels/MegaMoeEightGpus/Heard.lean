import Kernels.MegaMoeEightGpus.Full
import Kernels.MegaMoeEightGpus.Gives
import Kernels.MegaMoeEightGpus.Mates
import Kernels.MegaMoeEightGpus.CountR
import Kernels.MegaMoeEightGpus.Once
import Kernels.MegaMoeEightGpus.Rec
/-! # What every lane says at a vote, a sum, a shuffle -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem idx_src : ∀ l < 32, ∀ q < 32, (shflSrc .idx l q 31).1 % 32 = q := by decide

/-- What a lane offers at a sum or a vote. -/
theorem offers {W : World k C} {u : Thread k} {i' : Nat} {r' : Rec} (g4 : (W.runs u)[i']? = some r') {l : Loc} {f : Offer} {y : Offers} (g8 : MeetR r' l f y) {i : Instr Nat} (hl : line (W.pc u i') = (none, i)) : ∃ told pick, i.step (env k u) (W.st u i') told pick = some (r', W.st u (i' + 1)) := by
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
theorem heard_all {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hw : ∃ (k' : Nat) (sm : Strength Rd) (v : Val), rc.own[k']? = some [.acc ⟨[(env k t).meet full (W.st t i).meets], .read sm (.wait (.reached ((env k t).peers full))) v⟩]) {l : Loc} {o : Offer} {y : Offers} (hme : MeetR rc l o y) (q : Fin 32) : ∃ f, y q = some f := by
  obtain ⟨k', sm, w1, h3⟩ := hw
  obtain ⟨-, hl2, -⟩ := meets_at hr hme
  rw [W.set.peers, meet_word] at h3
  obtain ⟨b, hb⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.X.all t i k' 0 = some _)
  obtain ⟨_, _, _, u, hlane, a', ⟨i', k'', s1, u1, hev, j', o', ins', h'⟩, _⟩ := Crew.lane_joined W.set W.later W.he covered W.ha hb q
  obtain ⟨a1, b1, h1⟩ := id hme
  exact ⟨o', (W.met t i a1 b1 _ _ _ ((own_of hr).2 h1) q o').2 ⟨u, i', k'', j', ins', by rw [hl2]; exact h', hlane⟩⟩

/-- A mate's number `tm` at the meeting where `t` is at `i`. -/
def Says (W : World k C) (t : Thread k) (i q : Nat) (tm : Term) (n : Nat) : Prop :=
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
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k t).lane.val < 32 := (env k t).lane.isLt
  have hsrc : (shflSrc .idx (env k t).lane q 31).1 % 32 = q := idx_src _ hln q hq
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait hs hf
  rw [N.whole hl rfl] at hw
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

theorem _root_.Lachesis.MegaMoeEightGpus.up_src : ∀ l < 32, ∀ d < 32, (shflSrc .up l d 0).1 % 32 = if d ≤ l then l - d else l := by decide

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
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k t).lane.val < 32 := (env k t).lane.isLt
  have hsrc : (shflSrc .up (env k t).lane dd 0).1 % 32 = if dd ≤ ln t then ln t - dd else ln t := by rw [show ln t = (env k t).lane.val from (Setup.lane t).symm]; exact up_src _ hln dd hq
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait hs hf
  rw [N.whole hl rfl] at hw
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
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives hs hf
  cases h1
  obtain ⟨sm, v, hw⟩ := meet_wait hs hf
  rw [N.whole hl rfl] at hw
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
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives hs hf
  cases h1
  obtain ⟨sm, v, hw⟩ := meet_wait hs hf
  rw [N.whole hl rfl] at hw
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

/-- A number that a line gives, once it has. -/
theorem ans_is (W : World k C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : v < 100000) (h1 : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8) : W.ρ t (j + 1) v = (((Instr.dsts (line (W.pc t j)).2)[v - ans (W.pc t j) 0]?).bind (W.st t (j + 1)).regs).getD 0 := by
  have T := W.way t
  have e : W.ρ t (j + 1) v = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v := by
    rw [T.move hj, enter_other fun B hB => ?_]
    by_contra ho
    have ho : ownBy (W.pc t (j + 1)) v = true := by unfold ownBy; rw [show cutOf (W.pc t (j + 1)) = some B from hB]; exact Bool.eq_true_of_not_eq_false ho
    rcases T.goes hj with h2 | ⟨h2, -⟩
    · rw [show ownBy (W.pc t (j + 1)) v = false from T.ownBy_end h2] at ho; cases ho
    · have := T.owned ho ((T.nx hj).on.1.next h2).2.1; omega
  rw [e]; simp only [bump, h1, and_self, ite_true]

namespace World
/-- What a line gave, seen later in its block. -/
theorem ans_seen (W : World k C) {t : Thread k} {i p q : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (h1 : headOf p ≤ q) (h2 : q < p) :
    i - (p - q) < (W.runs t).length ∧ i - (p - q) < i ∧ W.pc t (i - (p - q)) = q ∧ ∀ n < 8, W.ρ t i (ans q n) = (((Instr.dsts (line q).2)[n]?).bind (W.st t (i - (p - q) + 1)).regs).getD 0 := by
  have T := W.way t
  have hl : p < len := hpc ▸ T.pc_lt hi
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := q) hi.le hpc hl h1 h2
  refine ⟨m3, by omega, m2, fun n hn => ?_⟩
  have f1 := T.still' (q := q + 1) hi.le hpc hl (by omega) (by omega) (t := .var (ans q n)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  have f1 : W.ρ t i (ans q n) = W.ρ t (i - (p - (q + 1))) (ans q n) := f1
  have m2 : W.pc t (i - (p - q)) = q := m2
  rw [f1, show i - (p - (q + 1)) = i - (p - q) + 1 by omega, ans_is W m3 (by unfold ans; unfold len at hl; omega) (by rw [m2]; unfold ans; omega), m2, show ans q n - ans q 0 = n by unfold ans; omega]

theorem came_from (W : World k C) {t : Thread k} {j q : Nat} (hj : j < (W.runs t).length) (hpc : W.pc t (j + 1) = q) (hq : q < tlen) (h0 : q ≠ 0) (hc : (cutOf q).isSome) : W.pc t j ∈ predT q := by
  have h1 := ((W.way t).came hj (by change W.pc t (j + 1) < tlen; rw [hpc]; exact hq) (by change W.pc t (j + 1) ≠ 0; rw [hpc]; exact h0)).2
  change W.pc t j ∈ (match cutOf (W.pc t (j + 1)) with | some _ => predT (W.pc t (j + 1)) | none => [W.pc t (j + 1) - 1]) at h1
  rw [hpc] at h1
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hc
  rw [hB] at h1; exact h1

/-- Before the text a thread's numbers but the first five are 0. -/
theorem zero_at (W : World k C) (t : Thread k) {v : Nat} (hv : 5 ≤ v) : W.ρ t 0 v = 0 := by
  rw [(W.way t).start.2]
  simp only [first, show ¬v < 4 by omega, show ¬v = 4 by omega, ite_false]

theorem meets_next {u : Thread k} {j : Nat} (hj : j < (W.runs u).length) (hp : W.Past u (j + 1)) (hm : (line (W.pc u j)).2.mask.isSome) : (W.st u (j + 1)).meets = (W.st u j).meets + 1 :=
  (prem W).counts (List.getElem?_eq_getElem hj) hm trivial (hp.mono (Nat.le_succ j)) (W.clean (hp.mono (Nat.le_succ j)))
/-- A thread has its meetings one after the other. -/
theorem meet_inj {u : Thread k} {i j : Nat} (hi : i < (W.runs u).length) (hj : j < (W.runs u).length) (hp : W.Past u (i + 1)) (hp' : W.Past u (j + 1)) (hm : (line (W.pc u i)).2.mask.isSome) (hm' : (line (W.pc u j)).2.mask.isSome) (h : (W.st u i).meets = (W.st u j).meets) : i = j := by
  have key : ∀ {i j}, i < (W.runs u).length → j < (W.runs u).length → W.Past u (i + 1) → (line (W.pc u i)).2.mask.isSome → (W.st u i).meets = (W.st u j).meets → ¬i < j := fun {i j} hi hj hp hm h hlt => by
    have h1 := meets_next hi hp hm
    have h2 := (W.way u).mono (W.way u).code (W.way u).small (i := i + 1) (j := j) hlt hj.le
    omega
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h1 (key hi hj hp hm h)
  · exact h1
  · exact absurd h1 (key hj hi hp' hm' h.symm)

/-- Mates at one meeting have the same numbers where the text says so. -/
theorem same_at {t u : Thread k} {i i' : Nat} (h1 : u.1 = t.1) (h2 : wp u = wp t) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc u i' = W.pc t i) (hm : (line (W.pc t i)).2.mask.isSome) (hn : (W.st u i').meets = (W.st t i).meets) {v : Nat} (hv : sharedVar v = true) : W.ρ t i v = W.ρ u i' v := by
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet ⟨h1.symm, h2.symm⟩ hi hi' hp hp' (W.clean hp) (W.clean hp') hm (by rw [hpc]; exact hm) trivial hn.symm
  exact hT.same v hv
end World
end Lachesis.MegaMoeEightGpus
