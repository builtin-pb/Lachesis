import Kernels.FA4Causal.Each
import Kernels.FA4Causal.Ring.Window

/-! # Who arrives at which barrier, and who waits there, when

A barrier's phases are numbered by the block's tiles `t`, by its blocks of keys (`K t + j`), or by its copies of keys and values (`2 (K t + j) + a`, a third of them to each stage). These two tables list every wait and every arrival of the traces, by the barrier, the phase and the seat in it; that they are all, and are there, is checked against the lists.
-/

namespace Lachesis.FA4Causal
open Front Flow

/-- The barriers of the block that its tiles use. A half is `u`, a stage of keys or values `s`; `bar z` is the block's barrier `3 + z`, between a warp of scores and the warp that takes its scales. -/
inductive Wd
  | qF (u : Nat) | qU (u : Nat) | kF (s : Nat) | kU (s : Nat) | sc (u : Nat) | rd (u : Nat) | tl (u : Nat) | sd (u : Nat) | hd (u : Nat) | ly (u : Nat) | sn (u : Nat) | an | nt | bar (z : Nat)
  deriving DecidableEq

namespace Wd
def off : Wd → Nat
  | qF u => qFull u | qU u => qUsed u | kF s => kFull s | kU s => kUsed s | sc u => scored u | rd u => ready u | tl u => tail_ u | sd u => summed u | hd u => heeded u | ly u => laid u | sn u => sent u
  | an => answered | nt => noted | bar _ => 0
def Ok : Wd → Prop | qF u | qU u | sc u | rd u | tl u | sd u | hd u | ly u | sn u => u < 2 | kF s | kU s => s < 3 | an | nt => True | bar z => z < 8
open Exec.Ring in
def mode : Wd → Mode
  | qF _ | kF _ => .ring 1 [16384, 16384] | an => .ring 1 [16] | qU _ | kU _ | sc _ | sd _ => .ring 1 [] | rd _ => .ring 256 [] | tl _ => .ring 4 [] | hd _ | ly _ => .ring 128 [] | sn _ => .ring 32 [] | nt => .ring 512 [] | bar _ => .bar 64 64
def isBar : Wd → Bool | bar _ => true | _ => false
end Wd

variable (k : KLaunch) (q : Call) (c : Nat) (W : World)

/-- Where a warp reads a tile's answer: the part and the number of the wait. -/
def ansAt (w n : Nat) : Nat × Nat := if w < 8 then (n, 3) else if w < 12 then (n, 102) else if w = 12 then (n, 48) else if w = 13 then (0, 14) else if w = 14 then (n, 4) else (0, 0)

local notation "n_" => W.n k q c
local notation "K_" => W.K k q c

/-- Lane `l` of warp `w` waits for `m` phases of the barrier by the entry. -/
inductive Waits_ (w l : Nat) : Wd → Nat → Entry → Prop
  | an {t} (ht : t < W.T) : Waits_ w l .an (t + 1) ⟨t + 1, (ansAt w (n_ t)).1, (ansAt w (n_ t)).2, .wait answered (odd (t + 1))⟩
  -- the loader
  | nt {t} (hw : w = 14) (ht : t < W.T) : Waits_ w l .nt t ⟨t + 1, n_ t, 0, .wait noted (odd t)⟩
  | kF {t j a} (hw : w = 14) (ht : t < W.T) (hj : j < n_ t) (ha : a < 2) : Waits_ w l (.kF ((2 * (K_ t + j) + a) % 3)) ((2 * (K_ t + j) + a) / 3) ⟨t + 1, j, 30 * a, .wait (kFull ((2 * (K_ t + j) + a) % 3)) (odd ((2 * (K_ t + j) + a) / 3))⟩
  | kU {t j a} (hw : w = 14) (ht : t < W.T) (hj : j < n_ t) (ha : a < 2) : Waits_ w l (.kU ((2 * (K_ t + j) + a) % 3)) ((2 * (K_ t + j) + a) / 3) ⟨t + 1, j, 30 * a + 1, .wait (kUsed ((2 * (K_ t + j) + a) % 3)) (odd ((2 * (K_ t + j) + a) / 3))⟩
  | qF {t u} (hw : w = 14) (ht : t < W.T) (hu : u < 2) : Waits_ w l (.qF u) t ⟨t + 1, 0, 10 + 10 * u, .wait (qFull u) (odd t)⟩
  | qU {t u} (hw : w = 14) (ht : t < W.T) (hu : u < 2) : Waits_ w l (.qU u) t ⟨t + 1, 0, 11 + 10 * u, .wait (qUsed u) (odd t)⟩
  | ntE (hw : w = 14) : Waits_ w l .nt W.T ⟨W.T + 1, 0, 0, .wait noted (odd W.T)⟩
  | kUE {a} (hw : w = 14) (ha : a < 3) : Waits_ w l (.kU ((2 * K_ W.T + a) % 3)) ((2 * K_ W.T + a) / 3) ⟨W.T + 1, 0, 1 + a, .wait (kUsed ((2 * K_ W.T + a) % 3)) (odd ((2 * K_ W.T + a) / 3))⟩
  | qFE (hw : w = 14) : Waits_ w l (.qF 1) W.T ⟨W.T + 1, 0, 4, .wait (qFull 1) (odd W.T)⟩
  | qUE (hw : w = 14) : Waits_ w l (.qU 1) W.T ⟨W.T + 1, 0, 5, .wait (qUsed 1) (odd W.T)⟩
  -- the warp that multiplies
  | qFm {t u} (hw : w = 12) (ht : t < W.T) (hu : u < 2) : Waits_ w l (.qF u) (t + 1) ⟨t + 1, 0, 22 * u, .wait (qFull u) (odd (t + 1))⟩
  | kFm {t j} (hw : w = 12) (ht : t < W.T) (hj : j < n_ t) : Waits_ w l (.kF (2 * (K_ t + j) % 3)) (2 * (K_ t + j) / 3 + 1) ⟨t + 1, j, if j = 0 then 2 else 20, .wait (kFull (2 * (K_ t + j) % 3)) (odd (2 * (K_ t + j) / 3 + 1))⟩
  | vFm {t j} (hw : w = 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) : Waits_ w l (.kF ((2 * (K_ t + j) - 1) % 3)) ((2 * (K_ t + j) - 1) / 3 + 1) ⟨t + 1, j, if j < n_ t then 0 else 4, .wait (kFull ((2 * (K_ t + j) - 1) % 3)) (odd ((2 * (K_ t + j) - 1) / 3 + 1))⟩
  | rd {t j u} (hw : w = 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (hu : u < 2) : Waits_ w l (.rd u) (K_ t + j) ⟨t + 1, j, if j < n_ t then 2 + 32 * u else 6 + 20 * u, .wait (ready u) (odd (K_ t + j))⟩
  | tl {t j u} (hw : w = 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (hu : u < 2) : Waits_ w l (.tl u) (K_ t + j) ⟨t + 1, j, if j < n_ t then 14 + 32 * u else 18 + 20 * u, .wait (tail_ u) (odd (K_ t + j))⟩
  -- the warps of scores
  | hd0 {t} (hw : w < 8) (ht : t < W.T) : Waits_ w l (.hd (w / 4)) (K_ t + t) ⟨t + 1, 0, 0, .wait (heeded (w / 4)) (odd (K_ t + t))⟩
  | sc {t j} (hw : w < 8) (ht : t < W.T) (hj : j < n_ t) : Waits_ w l (.sc (w / 4)) (K_ t + j + 1) ⟨t + 1, j, 1, .wait (scored (w / 4)) (odd (K_ t + j + 1))⟩
  | hd {t j} (hw : w < 8) (ht : t < W.T) (hj : j < n_ t) : Waits_ w l (.hd (w / 4)) (K_ t + j + t + 1) ⟨t + 1, j, 23, .wait (heeded (w / 4)) (odd (K_ t + j + t + 1))⟩
  | hdE (hw : w < 8) : Waits_ w l (.hd (w / 4)) (K_ W.T + W.T) ⟨W.T + 1, 0, 0, .wait (heeded (w / 4)) (odd (K_ W.T + W.T))⟩
  -- the warps that scale and lay out
  | bar0 {t a} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (ha : a < 2) : Waits_ w l (.bar (w - 8 + 4 * a)) (K_ t + t + 1) ⟨t + 1, 0, 2 * a, .bar (if a = 0 then 4563 else 4566) (bar_ (w - 8 + 4 * a)) 64 true⟩
  | bar {t j a} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (ha : a < 2) : Waits_ w l (.bar (w - 8 + 4 * a)) (K_ t + t + j + 1) ⟨t + 1, j, 50 * a, .bar (if j < n_ t then if a = 0 then 4571 else 4801 else if a = 0 then 5035 else 5391) (bar_ (w - 8 + 4 * a)) 64 true⟩
  | sd {t u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) : Waits_ w l (.sd u) (t + 1) ⟨t + 1, n_ t, 50 * u + 4, .wait (summed u) (odd (t + 1))⟩
  | sn {t u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) : Waits_ w l (.sn u) t ⟨t + 1, n_ t, 50 * u + 6, .wait (sent u) (odd t)⟩
  | snE (hw : 8 ≤ w ∧ w < 12) : Waits_ w l (.sn 1) W.T ⟨W.T + 1, 0, 0, .wait (sent 1) (odd W.T)⟩
  -- the storer
  | ly {t u} (hw : w = 13) (ht : t < W.T) (hu : u < 2) : Waits_ w l (.ly u) (t + 1) ⟨t + 1, 0, 4 * u, .wait (laid u) (odd (t + 1))⟩

/-- What an arrival is by the text. -/
def Wd.Does (wd : Wd) (p : Nat) (a : Act) : Prop := match wd with
  | .qF u => if p = 0 then a = .arrive (qFull u) 32768 else ∃ o x col row h b, a = .load o (qFull u) x col row h b
  | .kF s => if p = 0 then a = .arrive (kFull s) 32768 else ∃ o x col row h b, a = .load o (kFull s) x col row h b
  | .an => if p = 0 then a = .arrive answered 16 else a = .ask
  | .bar z => ∃ s waits, a = .bar s (bar_ z) 64 waits
  | .qU u => a = .commit (qUsed u) | .kU s => a = .commit (kUsed s) | .sc u => a = .commit (scored u) | .sd u => a = .commit (summed u)
  | wd => a = .arrive wd.off 0

/-- Lane `l` of warp `w` takes seat `p` of phase `m` of the barrier by the entry at a place. -/
inductive Arrives_ (w l : Nat) : Wd → Nat → Nat → Place → Prop
  | nt {t} (ht : t < W.T) : Arrives_ w l .nt t (32 * w + l) (t + 1, (ansAt w (n_ t)).1, (ansAt w (n_ t)).2 + 3)
  -- the loader
  | kF {t j a p} (hw : w = 14) (hl : l = W.lead w) (ht : t < W.T) (hj : j < n_ t) (ha : a < 2) (hp : p < 3) : Arrives_ w l (.kF ((2 * (K_ t + j) + a) % 3)) ((2 * (K_ t + j) + a) / 3) p (t + 1, j, 30 * a + 3 + 2 * p)
  | qF {t u p} (hw : w = 14) (hl : l = W.lead w) (ht : t < W.T) (hu : u < 2) (hp : p < 3) : Arrives_ w l (.qF u) t p (t + 1, 0, 13 + 10 * u + 2 * p)
  | qFE (hw : w = 14) (hl : l = W.lead w) : Arrives_ w l (.qF 1) W.T 0 (W.T + 1, 0, 7)
  | an {t} (hw : w = 14) (hl : l = 0) (ht : t < W.T) : Arrives_ w l .an t 0 (t + 1, n_ t, 1)
  | ask {t} (hw : w = 14) (hl : l = W.lead w) (ht : t < W.T) : Arrives_ w l .an t 1 (t + 1, n_ t, 3)
  -- the warp that multiplies
  | sc {t j u} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (hj : j < n_ t) (hu : u < 2) : Arrives_ w l (.sc u) (K_ t + j) 0 (t + 1, j, if j = 0 then 21 + 20 * u else 33 + 32 * u)
  | kU {t j} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (hj : j < n_ t) : Arrives_ w l (.kU (2 * (K_ t + j) % 3)) (2 * (K_ t + j) / 3) 0 (t + 1, j, if j = 0 then 43 else 67)
  | vU {t j} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) : Arrives_ w l (.kU ((2 * (K_ t + j) - 1) % 3)) ((2 * (K_ t + j) - 1) / 3) 0 (t + 1, j, if j < n_ t then 53 else 47)
  | qU {t u} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (hu : u < 2) : Arrives_ w l (.qU u) t 0 (t + 1, n_ t, 1 + 2 * u)
  | sd {t u} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (hu : u < 2) : Arrives_ w l (.sd u) t 0 (t + 1, n_ t, 25 + 20 * u)
  -- the warps of scores
  | rd {t j} (hw : w < 8) (ht : t < W.T) (hj : j < n_ t) : Arrives_ w l (.rd (w / 4)) (K_ t + j) (32 * (w % 4) + l) (t + 1, j, 14)
  | tl {t j} (hw : w < 8) (hl : l = W.lead w) (ht : t < W.T) (hj : j < n_ t) : Arrives_ w l (.tl (w / 4)) (K_ t + j) (w % 4) (t + 1, j, 22)
  | bar {t j} (hw : w < 8) (ht : t < W.T) (hj : j ≤ n_ t) : Arrives_ w l (.bar w) (K_ t + t + j) l (t + 1, j, if j < n_ t then 8 else 2)
  -- the warps that scale and lay out
  | rd0 {u} (hw : 8 ≤ w ∧ w < 12) (hu : u < 2) : Arrives_ w l (.rd u) 0 (128 + 32 * (w % 4) + l) (0, 30, 3 + 2 * u)
  | rd' {t j u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (hu : u < 2) : Arrives_ w l (.rd u) (K_ t + j) (128 + 32 * (w % 4) + l) (t + 1, j, 50 * u + if j < n_ t then 28 else 43)
  | hd0 {t u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) : Arrives_ w l (.hd u) (K_ t + t) (32 * (w % 4) + l) (t + 1, 0, 1 + 2 * u)
  | hd {t j u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (hu : u < 2) : Arrives_ w l (.hd u) (K_ t + t + j) (32 * (w % 4) + l) (t + 1, j, 50 * u + if j < n_ t then 2 else 3)
  | bar0' {t a} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (ha : a < 2) : Arrives_ w l (.bar (w - 8 + 4 * a)) (K_ t + t) (32 + l) (t + 1, 0, 2 * a)
  | bar' {t j a} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (ha : a < 2) : Arrives_ w l (.bar (w - 8 + 4 * a)) (K_ t + t + j) (32 + l) (t + 1, j, 50 * a)
  | ly {t u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) : Arrives_ w l (.ly u) t (32 * (w % 4) + l) (t + 1, n_ t, 50 * u + 44)
  -- the storer
  | sn {t u} (hw : w = 13) (ht : t < W.T) (hu : u < 2) : Arrives_ w l (.sn u) t l (t + 1, 0, 10 + 3 * u)

variable {k q c W} {w l : Nat}

theorem n_pos (t : Nat) : 1 ≤ W.n k q c t := le_max_left ..

/-- Every wait of a trace is in the table. -/
def WaitsAll (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (x : Entry) : Prop := match x.act with
  | .wait _ _ => ∃ wd m, wd.isBar = false ∧ Waits_ k q c W w l wd m x
  | .bar _ b _ true => b = 0 ∨ b = 2 ∨ ∃ wd m, wd.isBar = true ∧ Waits_ k q c W w l wd m x
  | _ => True

theorem WaitsAll.of {wd : Wd} {m : Nat} {x x' : Entry} (h : Waits_ k q c W w l wd m x') (e : x' = x) (hb : wd.isBar = false) {o b} (hx : x.act = .wait o b) : WaitsAll k q c W w l x := by
  unfold WaitsAll; rw [hx]; exact ⟨wd, m, hb, e ▸ h⟩
theorem WaitsAll.bar {wd : Wd} {m : Nat} {x x' : Entry} (h : Waits_ k q c W w l wd m x') (e : x' = x) (hb : wd.isBar = true) {s b n} (hx : x.act = .bar s b n true) : WaitsAll k q c W w l x := by
  unfold WaitsAll; rw [hx]; exact .inr (.inr ⟨wd, m, hb, e ▸ h⟩)
theorem wait_eq {t j j' s s' o o' m m' : Nat} (h1 : j = j') (h2 : s = s') (h3 : o = o') (h4 : m = m') : (⟨t, j, s, .wait o (odd m)⟩ : Entry) = ⟨t, j', s', .wait o' (odd m')⟩ := by rw [h1, h2, h3, h4]
theorem bar_eq {t j j' s s' p p' : Nat} {b b' : Fin 16} (h1 : j = j') (h2 : s = s') (h3 : p = p') (h4 : b = b') : (⟨t, j, s, .bar p b 64 true⟩ : Entry) = ⟨t, j', s', .bar p' b' 64 true⟩ := by rw [h1, h2, h3, h4]
/-- Sums compared, by cases. -/
macro "ar" : tactic => `(tactic| first | rfl | omega | (split_ifs <;> omega) | (split_ifs <;> first | rfl | omega) | (congr 1; omega) | (simp; done) | (simp; omega))
macro "wt" t:term : tactic => `(tactic| exact .of $t (wait_eq (by ar) (by ar) (by ar) (by ar)) rfl rfl)
macro "bt" t:term : tactic => `(tactic| exact .bar $t (bar_eq (by ar) (by ar) (by ar) (by ar)) rfl rfl)

set_option maxHeartbeats 2000000 in
theorem waits_all (hw : w < 16) : Each (WaitsAll k q c W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals first | trivial | exact .inl rfl
  · intro h; unfold start0; each
    all_goals first | trivial | exact .inr (.inl rfl)
  · intro h h'; unfold start8; each
    all_goals first | trivial | exact .inr (.inl rfl)
  · intro h; unfold start12; each
    all_goals first | trivial | exact .inr (.inl rfl)
  · intro t ht m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 3) := by unfold ansAt; rw [ite_eq_left h1]
      unfold step0 part0 soft answer; each
      all_goals first | trivial | skip
      all_goals first | (rename_i j _ hj _ h0; first | wt (.hd0 h1 ht) | wt (.sc (j := j) h1 ht (by omega)) | wt (.hd (j := j) h1 ht (by omega))) | exact .of (.an ht) (wait_eq (by rw [a1]) (by rw [a1]) rfl rfl) rfl rfl
    · have h8 : 8 ≤ w ∧ w < 12 := ⟨Nat.le_of_not_lt h1, h2⟩
      have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 102) := by unfold ansAt; rw [ite_eq_right h1, ite_eq_left h2]
      have n1 := n_pos (k := k) (q := q) (c := c) (W := W) t
      unfold step8 part8 scale_ again layOut answer; each
      all_goals first | trivial | skip
      all_goals first | (rename_i j _ hj _ h0; first | bt (.bar0 (a := 0) h8 ht (by omega)) | bt (.bar0 (a := 1) h8 ht (by omega)) | bt (.bar (j := j) (a := 0) (t := t) h8 ht (by omega) (by omega) (by omega)) | bt (.bar (j := j) (a := 1) (t := t) h8 ht (by omega) (by omega) (by omega))) | wt (.sd (u := 0) h8 ht (by omega)) | wt (.sd (u := 1) h8 ht (by omega)) | wt (.sn (u := 0) h8 ht (by omega)) | wt (.sn (u := 1) h8 ht (by omega)) | bt (.bar (j := W.n k q c t) (a := 0) (t := t) h8 ht n1 le_rfl (by omega)) | bt (.bar (j := W.n k q c t) (a := 1) (t := t) h8 ht n1 le_rfl (by omega)) | exact .of (.an ht) (wait_eq (by rw [a1]) (by rw [a1]) rfl rfl) rfl rfl
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 48) := by subst h3; rfl
      have n1 := n_pos (k := k) (q := q) (c := c) (W := W) t
      unfold step12 part12 weigh eight six done_ answer; each
      all_goals first | trivial | skip
      all_goals first | (rename_i j _ hj _ h0; first | wt (.qFm (u := 0) h3 ht (by omega)) | wt (.qFm (u := 1) h3 ht (by omega)) | wt (.kFm (j := j) h3 ht (by omega)) | wt (.vFm (j := j) h3 ht (by omega) (by omega)) | wt (.rd (j := j) (u := 0) h3 ht (by omega) (by omega) (by omega)) | wt (.rd (j := j) (u := 1) h3 ht (by omega) (by omega) (by omega)) | wt (.tl (j := j) (u := 0) h3 ht (by omega) (by omega) (by omega)) | wt (.tl (j := j) (u := 1) h3 ht (by omega) (by omega) (by omega))) | wt (.vFm (j := W.n k q c t) h3 ht n1 le_rfl) | wt (.rd (j := W.n k q c t) (u := 0) h3 ht n1 le_rfl (by omega)) | wt (.rd (j := W.n k q c t) (u := 1) h3 ht n1 le_rfl (by omega)) | wt (.tl (j := W.n k q c t) (u := 0) h3 ht n1 le_rfl (by omega)) | wt (.tl (j := W.n k q c t) (u := 1) h3 ht n1 le_rfl (by omega)) | exact .of (.an ht) (wait_eq (by rw [a1]) (by rw [a1]) rfl rfl) rfl rfl
    · have a1 : (ansAt w (W.n k q c t)) = (0, 14) := by subst h4; rfl
      unfold step13 answer; each
      all_goals first | trivial | skip
      all_goals first | wt (.ly (u := 0) h4 ht (by omega)) | wt (.ly (u := 1) h4 ht (by omega)) | exact .of (.an ht) (wait_eq (by rw [a1]) (by rw [a1]) rfl rfl) rfl rfl
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 4) := by subst h5; rfl
      unfold step14 part14 bring bringQ answer; each
      all_goals first | trivial | skip
      all_goals first | (rename_i j _ hj _ h0; first | wt (.qF (u := 0) h5 ht (by omega)) | wt (.qF (u := 1) h5 ht (by omega)) | wt (.qU (u := 0) h5 ht (by omega)) | wt (.qU (u := 1) h5 ht (by omega)) | wt (.kF (j := j) (a := 0) h5 ht (by omega) (by omega)) | wt (.kF (j := j) (a := 1) h5 ht (by omega) (by omega)) | wt (.kU (j := j) (a := 0) h5 ht (by omega) (by omega)) | wt (.kU (j := j) (a := 1) h5 ht (by omega) (by omega))) | wt (.nt h5 ht) | exact .of (.an ht) (wait_eq (by rw [a1]) (by rw [a1]) rfl rfl) rfl rfl
    · have a1 : (ansAt w (W.n k q c t)) = (0, 0) := by unfold ansAt; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      unfold step15 answer; each
      all_goals first | trivial | skip
      all_goals exact .of (.an ht) (wait_eq (by rw [a1]) (by rw [a1]) rfl rfl) rfl rfl
  · unfold fin; split_ifs with h1 h2 h3 h4
    · unfold fin0; each
      all_goals first | trivial | wt (.hdE h1)
    · unfold fin8; each
      all_goals first | trivial | wt (.snE ⟨Nat.le_of_not_lt h1, h2⟩)
    · unfold fin12; each
      all_goals first | trivial | exact .inr (.inl rfl)
    · unfold fin14; each
      all_goals first | trivial | wt (.ntE h4) | wt (.kUE (a := 0) h4 (by omega)) | wt (.kUE (a := 1) h4 (by omega)) | wt (.kUE (a := 2) h4 (by omega)) | wt (.qFE h4) | wt (.qUE h4)
    · exact .nil

/-! ## They are there -/

theorem in_before {x : Entry} (h : x ∈ before W w l) : x ∈ prog k q c W w l := List.mem_append_left _ (List.mem_append_left _ h)
theorem in_fin {x : Entry} (h : x ∈ fin k q c W w l) : x ∈ prog k q c W w l := List.mem_append_right _ h
theorem in_tile {t : Nat} {x : Entry} (ht : t < W.T) (h : ∀ m, x ∈ step k q c W w l t m) : x ∈ prog k q c W w l := List.mem_append_left _ (List.mem_append_right _ (run_mem (Nat.zero_le _) (by omega) h))

/-- Finds an entry in a stretch of a trace. -/
syntax "mm" : tactic
macro_rules | `(tactic| mm) => `(tactic| first
  | (with_reducible refine List.mem_cons.2 ?_; first | exact Or.inl rfl | (refine Or.inr ?_; mm))
  | (with_reducible refine List.mem_append.2 ?_; first | (refine Or.inl ?_; mm) | (refine Or.inr ?_; mm))
  | (with_reducible refine mem_only.2 ⟨by first | assumption | omega, ?_⟩; mm))

variable {t : Nat} {x : Entry}
theorem in0 (hw : w < 8) (ht : t < W.T) (h : (∃ j < W.n k q c t, x ∈ part0 k q c W w l t j) ∨ x ∈ [(⟨t + 1, W.n k q c t, 0, .st fun l => scaleAt (w / 4) (rowOf w l)⟩ : Entry), ⟨t + 1, W.n k q c t, 1, .st fun l => maxAt (w / 4) (rowOf w l)⟩, ⟨t + 1, W.n k q c t, 2, .bar 4376 (bar_ w) 64 false⟩] ++ answer W t (W.n k q c t) 3) : x ∈ prog k q c W w l := by
  refine in_tile ht fun m => ?_
  unfold step; rw [ite_eq_left hw]; unfold step0; dsimp only
  rw [List.append_assoc]
  rcases h with ⟨j, hj, h⟩ | h
  · exact List.mem_append_left _ (run_mem (i := j) (Nat.zero_le _) (by omega) fun _ => h)
  · exact List.mem_append_right _ h
theorem in8 (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h : (∃ j < W.n k q c t, ∀ m, x ∈ part8 W w t j m) ∨ x ∈ layOut w t (W.n k q c t) 0 5035 5386 [5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] ∨ x ∈ layOut w t (W.n k q c t) 1 5391 5743 [5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] ∨ x ∈ answer W t (W.n k q c t) 102) : x ∈ prog k q c W w l := by
  refine in_tile ht fun m => ?_
  unfold step; rw [ite_eq_right (by omega), ite_eq_left hw.2]; unfold step8; dsimp only
  rcases h with ⟨j, hj, h⟩ | h | h | h
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (run_mem (i := j) (Nat.zero_le _) (by omega) h)))))
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  · exact List.mem_append_right _ h
theorem in12 (hw : w = 12) (ht : t < W.T) (h : (∃ j < W.n k q c t, x ∈ part12 k q c W w l t j) ∨ ∀ m, x ∈ step12 k q c W w l t m) : x ∈ prog k q c W w l := by
  refine in_tile ht fun m => ?_
  unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
  rcases h with ⟨j, hj, h⟩ | h
  · unfold step12; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (run_mem (i := j) (Nat.zero_le _) (by omega) fun _ => h)))))))))
  · exact h m
theorem in13 (hw : w = 13) (ht : t < W.T) (h : ∀ m, x ∈ step13 k q c W t m) : x ∈ prog k q c W w l := by
  refine in_tile ht fun m => ?_
  subst hw; exact h m
theorem in14 (hw : w = 14) (ht : t < W.T) (h : (∃ j < W.n k q c t, x ∈ part14 k q c W w l t j) ∨ ∀ m, x ∈ step14 k q c W w l t m) : x ∈ prog k q c W w l := by
  refine in_tile ht fun m => ?_
  unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
  rcases h with ⟨j, hj, h⟩ | h
  · unfold step14; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (run_mem (i := j) (Nat.zero_le _) (by omega) fun _ => h)))))
  · exact h m
theorem in_ans (hw : w < 16) (ht : t < W.T) (h : x ∈ answer W t (ansAt w (W.n k q c t)).1 (ansAt w (W.n k q c t)).2) : x ∈ prog k q c W w l := by
  unfold ansAt at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact in0 h1 ht (.inr (List.mem_append_right _ h))
  · exact in8 ⟨by omega, h2⟩ ht (.inr (.inr (.inr h)))
  · exact in12 h3 ht (.inr fun m => List.mem_append_right _ h)
  · exact in13 h4 ht fun m => List.mem_append_right _ h
  · exact in14 h5 ht (.inr fun m => List.mem_append_right _ h)
  · refine in_tile ht fun m => ?_
    unfold step; simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact h

theorem in_eq {x y : Entry} {F : List Entry} (h : x ∈ F) (e : x = y) : y ∈ F := e ▸ h

set_option maxHeartbeats 1000000 in
/-- Every wait of the table is in the trace. -/
theorem Waits_.mem (hw : w < 16) {wd : Wd} {m : Nat} (h : Waits_ k q c W w l wd m x) : x ∈ prog k q c W w l := by
  have n1 := fun t => n_pos (k := k) (q := q) (c := c) (W := W) t
  cases h with
  | an ht => exact in_ans hw ht (.head _)
  | nt h ht => exact in14 h ht (.inr fun m => by unfold step14; dsimp only; mm)
  | @kF t j a h ht hj ha =>
    refine in14 h ht (.inl ⟨j, hj, ?_⟩)
    unfold part14 bring; dsimp only
    by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl]; interval_cases a <;> mm
    · rw [ite_eq_right h0]; interval_cases a <;> mm
  | @kU t j a h ht hj ha =>
    refine in14 h ht (.inl ⟨j, hj, ?_⟩)
    unfold part14 bring; dsimp only
    by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl]; interval_cases a <;> mm
    · rw [ite_eq_right h0]; interval_cases a <;> mm
  | @qF t u h ht hu =>
    refine in14 h ht (.inl ⟨0, n1 _, ?_⟩)
    unfold part14 bringQ; dsimp only; rw [ite_eq_left rfl]; interval_cases u <;> mm
  | @qU t u h ht hu =>
    refine in14 h ht (.inl ⟨0, n1 _, ?_⟩)
    unfold part14 bringQ; dsimp only; rw [ite_eq_left rfl]; interval_cases u <;> mm
  | ntE h | qFE h | qUE h => refine in_fin ?_; subst h; unfold fin; simp only [show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, ↓reduceIte]; unfold fin14; dsimp only; mm
  | @kUE a h ha => refine in_fin ?_; subst h; unfold fin; simp only [show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, ↓reduceIte]; unfold fin14; dsimp only; interval_cases a <;> mm
  | @qFm t u h ht hu =>
    refine in12 h ht (.inl ⟨0, n1 t, ?_⟩)
    unfold part12; dsimp only; rw [ite_eq_left rfl]; interval_cases u <;> mm
  | @kFm t j h ht hj =>
    refine in12 h ht (.inl ⟨j, hj, ?_⟩)
    unfold part12; dsimp only
    by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl]; mm
    · rw [ite_eq_right h0, ite_eq_right h0]; mm
  | @vFm t j h ht h1 hj =>
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in12 h ht (.inl ⟨j, hj', ?_⟩)
      rw [ite_eq_left hj']; unfold part12; dsimp only; rw [ite_eq_right (by omega)]; mm
    · obtain rfl : j = W.n k q c t := by omega
      refine in12 h ht (.inr fun m => ?_)
      rw [ite_eq_right (by omega)]; unfold step12; dsimp only; mm
  | @rd t j u h ht h1 hj hu =>
    have e : W.K k q c t + j = W.K k q c t + j - 1 + 1 := by omega
    rw [e]
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in12 h ht (.inl ⟨j, hj', ?_⟩)
      rw [ite_eq_left hj']; unfold part12 weigh; dsimp only; rw [ite_eq_right (by omega)]; interval_cases u <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      refine in12 h ht (.inr fun m => ?_)
      rw [ite_eq_right (by omega)]; unfold step12 weigh; dsimp only; interval_cases u <;> mm
  | @tl t j u h ht h1 hj hu =>
    have e : W.K k q c t + j = W.K k q c t + j - 1 + 1 := by omega
    rw [e]
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in12 h ht (.inl ⟨j, hj', ?_⟩)
      rw [ite_eq_left hj']; unfold part12 weigh; dsimp only; rw [ite_eq_right (by omega)]; interval_cases u <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      refine in12 h ht (.inr fun m => ?_)
      rw [ite_eq_right (by omega)]; unfold step12 weigh; dsimp only; interval_cases u <;> mm
  | hd0 h ht => exact in0 h ht (.inl ⟨0, n1 _, by unfold part0; dsimp only; rw [ite_eq_left rfl]; mm⟩)
  | @sc t j h ht hj =>
    refine in0 h ht (.inl ⟨j, hj, ?_⟩)
    unfold part0 soft; dsimp only
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte]; mm
    · simp only [h0, ↓reduceIte]; mm
  | @hd t j h ht hj =>
    refine in0 h ht (.inl ⟨j, hj, ?_⟩)
    unfold part0 soft; dsimp only
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte]; mm
    · simp only [h0, ↓reduceIte]; mm
  | hdE h => refine in_fin ?_; unfold fin; rw [ite_eq_left h]; exact .head _
  | @bar0 t a h ht ha =>
    refine in8 h ht (.inl ⟨0, n1 t, fun m => ?_⟩)
    unfold part8; rw [ite_eq_left rfl]
    interval_cases a
    · exact in_eq (List.Mem.head _) rfl
    · exact in_eq (List.Mem.tail _ (.tail _ (.head _))) (bar_eq rfl rfl rfl (by congr 1; omega))
  | @bar t j a h ht h1 hj ha =>
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in8 h ht (.inl ⟨j, hj', fun m => ?_⟩)
      simp only [hj', ↓reduceIte]; unfold part8 scale_; rw [ite_eq_right (by omega)]; dsimp only; interval_cases a <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte]
      interval_cases a
      · refine in8 h ht (.inr (.inl ?_)); unfold layOut; mm
      · refine in8 h ht (.inr (.inr (.inl ?_))); unfold layOut; mm
  | @sd t u h ht hu =>
    interval_cases u
    · refine in8 h ht (.inr (.inl ?_)); unfold layOut; mm
    · refine in8 h ht (.inr (.inr (.inl ?_))); unfold layOut; mm
  | @sn t u h ht hu =>
    interval_cases u
    · refine in8 h ht (.inr (.inl ?_)); unfold layOut; mm
    · refine in8 h ht (.inr (.inr (.inl ?_))); unfold layOut; mm
  | snE h => refine in_fin ?_; unfold fin; rw [ite_eq_right (by omega), ite_eq_left h.2]; exact .head _
  | @ly t u h ht hu => refine in13 h ht fun m => ?_; unfold step13; dsimp only; interval_cases u <;> mm

set_option maxHeartbeats 1000000 in
/-- Every arrival of the table is an entry of the trace. -/
theorem Arrives_.mem (hw : w < 16) {wd : Wd} {m p : Nat} {pl : Place} (h : Arrives_ k q c W w l wd m p pl) : ∃ x ∈ prog k q c W w l, x.place = pl ∧ wd.Does p x.act := by
  have n1 := fun t => n_pos (k := k) (q := q) (c := c) (W := W) t
  have go {F : List Entry} {t j s : Nat} {a : Act} {wd : Wd} {p : Nat} (h : (⟨t, j, s, a⟩ : Entry) ∈ F) (hd : wd.Does p a) : ∃ x ∈ F, x.place = (t, j, s) ∧ wd.Does p x.act := ⟨_, h, rfl, hd⟩
  cases h with
  | nt ht => exact go (a := .arrive noted 0) (in_ans hw ht (.tail _ (.tail _ (.tail _ (.head _))))) rfl
  | @kF t j a p h hl ht hj ha hp =>
    have g : ∃ x ∈ part14 k q c W w l t j, x.place = (t + 1, j, 30 * a + 3 + 2 * p) ∧ (Wd.kF ((2 * (W.K k q c t + j) + a) % 3)).Does p x.act := by
      unfold part14 bring; dsimp only
      by_cases h0 : j = 0
      · subst h0; rw [ite_eq_left rfl]
        interval_cases a <;> interval_cases p
        · exact go (a := .arrive _ 32768) (by mm) rfl
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
        · exact go (a := .arrive _ 32768) (by mm) rfl
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
      · rw [ite_eq_right h0]
        interval_cases a <;> interval_cases p
        · exact go (a := .arrive _ 32768) (by mm) rfl
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
        · exact go (a := .arrive _ 32768) (by mm) rfl
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
        · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
    obtain ⟨x, hx, hr⟩ := g
    exact ⟨x, in14 h ht (.inl ⟨j, hj, hx⟩), hr⟩
  | @qF t u p h hl ht hu hp =>
    have g : ∃ x ∈ part14 k q c W w l m 0, x.place = (m + 1, 0, 13 + 10 * u + 2 * p) ∧ (Wd.qF u).Does p x.act := by
      unfold part14 bringQ; dsimp only; rw [ite_eq_left rfl]
      interval_cases u <;> interval_cases p
      · exact go (a := .arrive _ 32768) (by mm) rfl
      · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
      · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
      · exact go (a := .arrive _ 32768) (by mm) rfl
      · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
      · exact go (a := .load _ _ _ _ _ _ _) (by mm) ⟨_, _, _, _, _, _, rfl⟩
    obtain ⟨x, hx, hr⟩ := g
    exact ⟨x, in14 h ht (.inl ⟨0, n1 _, hx⟩), hr⟩
  | qFE h hl =>
    refine go (a := .arrive (qFull 1) 32768) (in_fin ?_) rfl
    subst h; unfold fin; simp only [show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, ↓reduceIte]; unfold fin14; dsimp only; mm
  | an h hl ht => exact go (a := .arrive answered 16) (in14 h ht (.inr fun m => by unfold step14; dsimp only; mm)) rfl
  | ask h hl ht => exact go (a := .ask) (in14 h ht (.inr fun m => by unfold step14; dsimp only; mm)) rfl
  | @sc t j u h hl ht hj hu =>
    refine go (a := .commit (scored u)) (in12 h ht (.inl ⟨j, hj, ?_⟩)) rfl
    unfold part12 done_; dsimp only
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte]; interval_cases u <;> mm
    · simp only [h0, ↓reduceIte]; interval_cases u <;> mm
  | @kU t j h hl ht hj =>
    refine go (a := .commit (kUsed _)) (in12 h ht (.inl ⟨j, hj, ?_⟩)) rfl
    unfold part12 done_; dsimp only
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte]; mm
    · simp only [h0, ↓reduceIte]; mm
  | @vU t j h hl ht h1 hj =>
    refine go (a := .commit (kUsed _)) ?_ rfl
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in12 h ht (.inl ⟨j, hj', ?_⟩)
      rw [ite_eq_left hj']; unfold part12 done_; dsimp only; rw [ite_eq_right (by omega)]; mm
    · obtain rfl : j = W.n k q c t := by omega
      refine in12 h ht (.inr fun m => ?_)
      rw [ite_eq_right (by omega)]; unfold step12 done_; dsimp only; mm
  | @qU t u h hl ht hu =>
    refine go (a := .commit (qUsed u)) (in12 h ht (.inr fun m => ?_)) rfl
    unfold step12 done_; dsimp only; interval_cases u <;> mm
  | @sd t u h hl ht hu =>
    refine go (a := .commit (summed u)) (in12 h ht (.inr fun m => ?_)) rfl
    unfold step12 done_; dsimp only; interval_cases u <;> mm
  | @rd t j h ht hj =>
    refine go (a := .arrive (ready (w / 4)) 0) (in0 h ht (.inl ⟨j, hj, ?_⟩)) rfl
    unfold part0 soft; dsimp only
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte]; mm
    · simp only [h0, ↓reduceIte]; mm
  | @tl t j h hl ht hj =>
    refine go (a := .arrive (tail_ (w / 4)) 0) (in0 h ht (.inl ⟨j, hj, ?_⟩)) rfl
    unfold part0 soft; dsimp only
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte]; mm
    · simp only [h0, ↓reduceIte]; mm
  | @bar t j h ht hj =>
    refine go (a := .bar (if j < W.n k q c t then if j = 0 then 1948 else if j ≤ q.cutBy (W.block k c t) then 3076 else 3811 else 4376) (bar_ w) 64 false) (in0 h ht ?_) ⟨_, _, rfl⟩
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine .inl ⟨j, hj', ?_⟩
      rw [ite_eq_left hj', ite_eq_left hj']; unfold part0 soft; dsimp only
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; mm
      · by_cases h2 : j ≤ q.cutBy (W.block k c t)
        · simp only [h0, h2, ↓reduceIte]; mm
        · simp only [h0, h2, ↓reduceIte]; mm
    · obtain rfl : j = W.n k q c t := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte]; exact .inr (.tail _ (.tail _ (.head _)))
  | @rd0 u h hu =>
    refine go (a := .arrive (ready u) 0) (in_before ?_) rfl
    unfold before; rw [ite_eq_right (by omega), ite_eq_left h.2]
    refine List.mem_append_right _ ?_; unfold start8; interval_cases u <;> mm
  | @rd' t j u h ht h1 hj hu =>
    refine go (a := .arrive (ready u) 0) ?_ rfl
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in8 h ht (.inl ⟨j, hj', fun m => ?_⟩)
      rw [ite_eq_left hj']; unfold part8 scale_; rw [ite_eq_right (by omega)]; dsimp only; interval_cases u <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      rw [ite_eq_right (by omega)]
      interval_cases u
      · refine in8 h ht (.inr (.inl ?_)); unfold layOut; mm
      · refine in8 h ht (.inr (.inr (.inl ?_))); unfold layOut; mm
  | @hd0 t u h ht hu =>
    refine go (a := .arrive (heeded u) 0) (in8 h ht (.inl ⟨0, n1 _, fun m => ?_⟩)) rfl
    unfold part8; rw [ite_eq_left rfl]; interval_cases u <;> mm
  | @hd t j u h ht h1 hj hu =>
    refine go (a := .arrive (heeded u) 0) ?_ rfl
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine in8 h ht (.inl ⟨j, hj', fun m => ?_⟩)
      rw [ite_eq_left hj']; unfold part8 scale_; rw [ite_eq_right (by omega)]; dsimp only; interval_cases u <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      rw [ite_eq_right (by omega)]
      interval_cases u
      · refine in8 h ht (.inr (.inl ?_)); unfold layOut; mm
      · refine in8 h ht (.inr (.inr (.inl ?_))); unfold layOut; mm
  | bar0' h ht ha => exact go ((Waits_.bar0 h ht ha).mem hw) ⟨_, _, rfl⟩
  | bar' h ht h1 hj ha => exact go ((Waits_.bar h ht h1 hj ha).mem hw) ⟨_, _, rfl⟩
  | @ly t u h ht hu =>
    refine go (a := .arrive (laid u) 0) ?_ rfl
    interval_cases u
    · refine in8 h ht (.inr (.inl ?_)); unfold layOut; mm
    · refine in8 h ht (.inr (.inr (.inl ?_))); unfold layOut; mm
  | @sn t u h ht hu => exact go (a := .arrive (sent u) 0) (in13 h ht fun m => by unfold step13; dsimp only; interval_cases u <;> mm) rfl

/-- The actions that arrive at a barrier of the tiles. -/
def comes : Act → Bool | .arrive .. | .commit _ | .load .. | .ask => true | .bar _ b _ _ => b != 0 && b != 2 | _ => false
/-- Every arrival of a trace is in the table. -/
structure ArrivesAll (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (x : Entry) : Prop where
  all : comes x.act = true → ∃ wd m p, Arrives_ k q c W w l wd m p x.place ∧ wd.Does p x.act
theorem ArrivesAll.none {x : Entry} (h : comes x.act = false) : ArrivesAll k q c W w l x := ⟨fun h' => by rw [h] at h'; cases h'⟩
theorem ArrivesAll.of {wd : Wd} {m p : Nat} {x : Entry} {pl : Place} (h : Arrives_ k q c W w l wd m p pl) (e : pl = x.place) (hd : wd.Does p x.act) : ArrivesAll k q c W w l x := ⟨fun _ => ⟨wd, m, p, e ▸ h, hd⟩⟩
theorem pl_eq {t j j' s s' : Nat} (h1 : j = j') (h2 : s = s') : ((t, j, s) : Place) = (t, j', s') := by rw [h1, h2]
macro "av" t:term : tactic => `(tactic| first | exact .of $t (pl_eq (by ar) (by ar)) rfl | exact .of $t (pl_eq (by ar) (by ar)) ⟨_, _, _, _, _, _, rfl⟩ | exact .of $t (pl_eq (by ar) (by ar)) ⟨_, _, rfl⟩)

set_option maxHeartbeats 4000000 in
theorem arrives_all (hw : w < 16) : Each (ArrivesAll k q c W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals first | exact .none rfl
  · intro h; unfold start0; each
    all_goals first | exact .none rfl
  · intro h h'; unfold start8; each
    all_goals first | exact .none rfl | av (.rd0 (u := 0) ⟨h, h'⟩ (by omega)) | av (.rd0 (u := 1) ⟨h, h'⟩ (by omega))
  · intro h; unfold start12; each
    all_goals first | exact .none rfl
  · intro t ht m
    have n1 := n_pos (k := k) (q := q) (c := c) (W := W) t
    unfold step
    split_ifs with h1 h2 h3 h4 h5
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 3) := by unfold ansAt; rw [ite_eq_left h1]
      unfold step0 part0 soft answer; each
      all_goals first | exact .none rfl | skip
      all_goals first | (rename_i j _ hj _ h0; first | av (.rd (j := j) h1 ht (by omega)) | av (.bar (j := j) h1 ht (by omega))) | (rename_i j _ hj _ h0 _; first | av (.rd (j := j) h1 ht (by omega)) | av (.bar (j := j) h1 ht (by omega))) | (rename_i j _ hj _ h0 hl; av (.tl (j := j) h1 hl ht (by omega))) | (rename_i j _ hj _ h0 _ hl; av (.tl (j := j) h1 hl ht (by omega))) | av (.bar (j := W.n k q c t) h1 ht le_rfl) | exact .of (.nt ht) (pl_eq (by rw [a1]) (by rw [a1])) rfl
    · have h8 : 8 ≤ w ∧ w < 12 := ⟨Nat.le_of_not_lt h1, h2⟩
      have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 102) := by unfold ansAt; rw [ite_eq_right h1, ite_eq_left h2]
      unfold step8 part8 scale_ again layOut answer; each
      all_goals first | exact .none rfl | skip
      all_goals first | (rename_i j _ hj _ h0; first | av (.hd0 (u := 0) h8 ht (by omega)) | av (.hd0 (u := 1) h8 ht (by omega)) | av (.rd' (j := j) (u := 0) h8 ht (by omega) (by omega) (by omega)) | av (.rd' (j := j) (u := 1) h8 ht (by omega) (by omega) (by omega)) | av (.hd (j := j) (u := 0) h8 ht (by omega) (by omega) (by omega)) | av (.hd (j := j) (u := 1) h8 ht (by omega) (by omega) (by omega)) | av (.bar0' (a := 0) h8 ht (by omega)) | av (.bar' (j := j) (a := 0) h8 ht (by omega) (by omega) (by omega)) | av (.bar' (j := j) (a := 1) h8 ht (by omega) (by omega) (by omega)) | exact .of (.bar0' (a := 1) h8 ht (by omega)) rfl ⟨_, _, by rw [show w - 8 + 4 * 1 = w - 4 by omega]⟩) | av (.rd' (j := W.n k q c t) (u := 0) h8 ht n1 le_rfl (by omega)) | av (.rd' (j := W.n k q c t) (u := 1) h8 ht n1 le_rfl (by omega)) | av (.hd (j := W.n k q c t) (u := 0) h8 ht n1 le_rfl (by omega)) | av (.hd (j := W.n k q c t) (u := 1) h8 ht n1 le_rfl (by omega)) | av (.bar' (j := W.n k q c t) (a := 0) h8 ht n1 le_rfl (by omega)) | av (.bar' (j := W.n k q c t) (a := 1) h8 ht n1 le_rfl (by omega)) | av (.ly (u := 0) h8 ht (by omega)) | av (.ly (u := 1) h8 ht (by omega)) | exact .of (.nt ht) (pl_eq (by rw [a1]) (by rw [a1])) rfl
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 48) := by subst h3; rfl
      unfold step12 part12 weigh eight six done_ answer; each
      all_goals first | exact .none rfl | skip
      all_goals first | (rename_i j _ hj _ h0 hl; first | av (.sc (j := j) (u := 0) h3 hl ht (by omega) (by omega)) | av (.sc (j := j) (u := 1) h3 hl ht (by omega) (by omega)) | av (.kU (j := j) h3 hl ht (by omega)) | av (.vU (j := j) h3 hl ht (by omega) (by omega))) | (rename_i hl; first | av (.qU (u := 0) h3 hl ht (by omega)) | av (.qU (u := 1) h3 hl ht (by omega)) | av (.sd (u := 0) h3 hl ht (by omega)) | av (.sd (u := 1) h3 hl ht (by omega)) | av (.vU (j := W.n k q c t) h3 hl ht n1 le_rfl)) | exact .of (.nt ht) (pl_eq (by rw [a1]) (by rw [a1])) rfl
    · have a1 : (ansAt w (W.n k q c t)) = (0, 14) := by subst h4; rfl
      unfold step13 answer; each
      all_goals first | exact .none rfl | skip
      all_goals first | av (.sn (u := 0) h4 ht (by omega)) | av (.sn (u := 1) h4 ht (by omega)) | exact .of (.nt ht) (pl_eq (by rw [a1]) (by rw [a1])) rfl
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 4) := by subst h5; rfl
      unfold step14 part14 bring bringQ answer; each
      all_goals first | exact .none rfl | skip
      all_goals first | (rename_i j _ hj _ h0 hl; first | av (.kF (j := j) (a := 0) (p := 0) h5 hl ht (by omega) (by omega) (by omega)) | av (.kF (j := j) (a := 0) (p := 1) h5 hl ht (by omega) (by omega) (by omega)) | av (.kF (j := j) (a := 0) (p := 2) h5 hl ht (by omega) (by omega) (by omega)) | av (.kF (j := j) (a := 1) (p := 0) h5 hl ht (by omega) (by omega) (by omega)) | av (.kF (j := j) (a := 1) (p := 1) h5 hl ht (by omega) (by omega) (by omega)) | av (.kF (j := j) (a := 1) (p := 2) h5 hl ht (by omega) (by omega) (by omega)) | av (.qF (u := 0) (p := 0) h5 hl ht (by omega) (by omega)) | av (.qF (u := 0) (p := 1) h5 hl ht (by omega) (by omega)) | av (.qF (u := 0) (p := 2) h5 hl ht (by omega) (by omega)) | av (.qF (u := 1) (p := 0) h5 hl ht (by omega) (by omega)) | av (.qF (u := 1) (p := 1) h5 hl ht (by omega) (by omega)) | av (.qF (u := 1) (p := 2) h5 hl ht (by omega) (by omega))) | (rename_i hl; first | av (.an h5 hl ht) | av (.ask h5 hl ht)) | exact .of (.nt ht) (pl_eq (by rw [a1]) (by rw [a1])) rfl
    · have a1 : (ansAt w (W.n k q c t)) = (0, 0) := by unfold ansAt; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      unfold step15 answer; each
      all_goals first | exact .none rfl | exact .of (.nt ht) (pl_eq (by rw [a1]) (by rw [a1])) rfl
  · unfold fin; split_ifs with h1 h2 h3 h4
    · unfold fin0; each
      all_goals first | exact .none rfl
    · unfold fin8; each
      all_goals first | exact .none rfl
    · unfold fin12; each
      all_goals first | exact .none rfl
    · unfold fin14; each
      all_goals first | exact .none rfl | (rename_i hl; av (.qFE h4 hl))
    · exact .nil
end Lachesis.FA4Causal
