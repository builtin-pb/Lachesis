import Kernels.MegaMoeEightGpus.DataTurn
import Kernels.MegaMoeEightGpus.DataRead
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.GValid

/-! # What a lane fetches of a row: its weight and the words of its scales -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat}

theorem mapM_agree {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih => intro h; rw [List.mapM_cons, List.mapM_cons, h a (.head _), ih fun x hx => h x (.tail _ hx)]
/-- A generic address in some rank's buffer names the buffer's bytes. -/
theorem gen_bytes (W : World k C) (t : Thread k) {q o w : Nat} (hq : q < 8) (ho : o + w ≤ At.size) (h0 : 0 < w) (hw : w ∣ 128) (ha : o % w = 0) : (env k t).bytes .generic w w (C.buffer k.r q + o) = some (bytesOf k q o w) := by
  rw [← W.set.bytes_buf t hq ho h0 hw ha]
  have e : ∀ {al x}, x < w → (env k t).locate .generic al (C.buffer k.r q + o + x) = (env k t).locate (.sp .global) al (C.buffer k.r q + o + x) := fun {al x} hx => by
    rw [gen_eq W (w := .generic) rfl hq (by omega) (by omega), W.set.global]
  have e0 := e (al := w) (x := 0) h0
  rw [Nat.add_zero] at e0
  unfold Env.bytes
  rw [e0]
  cases (env k t).locate (.sp .global) w (C.buffer k.r q + o) with
  | none => rfl
  | some l =>
    simp only [Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    exact mapM_agree fun x hx => e (List.mem_range.1 hx)

/-- The number that a load of bytes gives, each byte being what stands there. -/
theorem fetch_word (F : Finished W) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (h118 : 118 ≤ W.pc t i ∧ W.pc t i < 6503) {x : Nat} {a : Src Nat} (hl : line (W.pc t i) = (none, .ld .weak .generic 4 [x] a)) {q o : Nat} (hq : q < 8) (ho : o + 4 ≤ At.sharedInner - At.token) (h4 : o % 4 = 0)
    (ha : (W.st t i).val (env k t) a = some (C.buffer k.r q + (At.token + o))) : ∃ n < 2 ^ 32, (W.st t (i + 1)).regs x = some n ∧ ∀ b < 4, n / 256 ^ b % 256 = given k.S (MegaMoeEightGpus.source k.j q) (o + b) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hs : At.size = 3699186432 ∧ At.sharedInner = 325393152 ∧ At.token = 165449472 := ⟨rfl, rfl, rfl⟩
  have hby := gen_bytes W t hq (o := At.token + o) (w := 4) (by omega) (by decide) (by decide) (by omega)
  obtain ⟨u, pk, h1, h2⟩ := N.rec_ld1 hl ha hby
  obtain ⟨ev, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.X.all t i 0 0 = some _)
  have hr : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.reads]
  have hu : W.H.rv ev = u := by simp [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR]
  have hf : W.H.fp ev = wordAt q (At.token + o) 4 := fp_word hq hev
  have me : W.Mine ev := ⟨t, by simp [Exec.thOf, hev]⟩
  have K := W.copied F.uses F.lone F.fenced F.rooms me hr hq
  obtain ⟨n, hn, hlt⟩ := K.number hr hf ho
  refine ⟨n, by simpa using hlt, ?_, fun b hb => ?_⟩
  · rw [h2, ← hu, hn]
    simp only [Val.loaded]
    congr 1
    exact Nat.mod_eq_of_lt (by simpa using hlt)
  · have := K.byte hr hn (b := b) (o := o + b) (by rw [hf, wordAt, List.getElem?_map, List.getElem?_range hb, Option.map_some, Nat.add_assoc]) (by omega)
    unfold given; rw [this]; rfl
end Lachesis.MegaMoeEightGpus
