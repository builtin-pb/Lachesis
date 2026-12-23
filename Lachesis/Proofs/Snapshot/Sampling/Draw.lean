import Proofs.Snapshot.Sampling.Global
import Proofs.Snapshot.Sampling.Carry

/-! # The draw of a round: the target and the generator's next state (lines 185 to 318) -/
namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {t low high q n : Nat} {Q : Cfg ℓ.nthreads → Prop} {C0 : Cfg ℓ.nthreads}
  {b e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {u : Fin ℓ.nthreads}

set_option maxRecDepth 8000

/-- The equations of a round of Philox, as `Rounds` reads them. -/
theorem hi_of {k k' a d : Nat} (hk : k = k') (h : d = ofInt 32 (product 32 false k a / 4294967296)) :
    (AluOp.mulHi 32 false).gives [k', a] d = true := by subst hk; exact beq_iff_eq.mpr h
theorem lo_of {a k d : Nat} (h : d = a * k % 4294967296) : (AluOp.mulLo 32).gives [a, k] d = true := beq_iff_eq.mpr h
theorem ad_of {a k d : Nat} (h : d = (a + k) % 4294967296) : (AluOp.add 32).gives [a, k] d = true := beq_iff_eq.mpr h
theorem xo_of {a k d : Nat} (h : d = (a ^^^ k) % 4294967296) : (AluOp.xor 32).gives [a, k] d = true := beq_iff_eq.mpr h

/-- A round's last eight equations, read at line `q` from the lines given, the constants being `a` and `b`. -/
macro "round% " t:term:max hk:term:max hl:term:max k:term:max l:term:max a:term:max b:term:max S:term:max on:term:max q:term:max
    n1:num n2:num n3:num n4:num n5:num n6:num n7:num n8:num : term =>
  `(Rounds.next $t $hk $hl $k $l (hi_of $a (line% $S $on $n1 $q)) (lo_of (line% $S $on $n2 $q)) (xo_of (line% $S $on $n3 $q))
    (xo_of (line% $S $on $n4 $q)) (hi_of $b (line% $S $on $n5 $q)) (lo_of (line% $S $on $n6 $q)) (xo_of (line% $S $on $n7 $q))
    (xo_of (line% $S $on $n8 $q)))

/-- **The next block's words**, computed from the counter (lines 212 to 307). -/
theorem words (S : Sweep table c b e C r) (lo : b ≤ 212) (hi : 309 ≤ e) (on : On C 212 u) (keys : Keys ℓ c (C 309))
    (small : V (C 309) u 38 < 2 ^ 32 ∧ V (C 309) u 40 < 2 ^ 32 ∧ V (C 309) u 177 < 2 ^ 32 ∧ V (C 309) u 175 < 2 ^ 32) :
    philox (seed ℓ program c) (V (C 309) u 38 + 2 ^ 32 * V (C 309) u 40 + 2 ^ 64 * V (C 309) u 177 + 2 ^ 96 * V (C 309) u 175) =
      [V (C 309) u 170, V (C 309) u 171, V (C 309) u 166, V (C 309) u 172] := by
  obtain ⟨hk, hl, h17, h18, h19, h20⟩ := keys u
  have a := line% S on 215 309
  have b := line% S on 212 309
  have t0 := Drawn.rounds (seed := seed ℓ program c) small.1 small.2.1 small.2.2.1 small.2.2.2
  have t1 := Rounds.first t0 hk hl (hi_of a (line% S on 216 309)) (lo_of (line% S on 217 309)) (xo_of (line% S on 218 309))
    (xo_of (line% S on 219 309)) (hi_of b (line% S on 213 309)) (lo_of (line% S on 214 309)) (xo_of (line% S on 220 309))
    (xo_of (line% S on 221 309))
  have t2 := round% t1 hk hl (ad_of (line% S on 227 309)) (ad_of (line% S on 230 309)) a b S on 309 224 225 226 228 222 223 229 231
  have t3 := round% t2 hk hl (ad_of (line% S on 237 309)) (ad_of (line% S on 240 309)) a b S on 309 234 235 236 238 232 233 239 241
  have t4 := round% t3 hk hl (ad_of (line% S on 247 309)) (ad_of (line% S on 250 309)) a b S on 309 244 245 246 248 242 243 249 251
  have t5 := round% t4 hk hl (ad_of (line% S on 257 309)) (ad_of (line% S on 260 309)) a b S on 309 254 255 256 258 252 253 259 261
  have t6 := round% t5 hk hl (ad_of (line% S on 267 309)) (ad_of (line% S on 270 309)) a b S on 309 264 265 266 268 262 263 269 271
  have t7 := round% t6 hk hl (ad_of (line% S on 277 309)) (ad_of h17) a b S on 309 274 275 276 278 272 273 279 280
  have t8 := round% t7 hk hl (ad_of h18) (ad_of h19) a b S on 309 283 284 285 286 281 282 287 288
  have t9 := round% t8 hk hl (ad_of h20) (ad_of (line% S on 296 309)) a b S on 309 291 292 293 294 289 290 295 297
  have t10 := round% t9 hk hl (ad_of (line% S on 303 309)) (ad_of (line% S on 306 309)) a b S on 309 300 301 302 304 298 299 305 307
  exact t10.done

/-- **The generator's step** (lines 187 to 308): the number drawn, and the state for the next. -/
theorem step (S : Sweep table c b e C r) (lo : b ≤ 187) (hi : 309 ≤ e) (on : On C 187 u) (keys : Keys ℓ c (C 309))
    (D : Drawn (seed ℓ program c) (offset ℓ program c) c t (V (C 187) u 173) (V (C 187) u 170) (V (C 187) u 171)
      (V (C 187) u 166) (V (C 187) u 172) (V (C 187) u 38) (V (C 187) u 40) (V (C 187) u 177) (V (C 187) u 175)) :
    V (C 309) u 182 = rnd ℓ c t ∧
      Drawn (seed ℓ program c) (offset ℓ program c) c (t + 1) (V (C 309) u 179) (V (C 309) u 170) (V (C 309) u 171)
        (V (C 309) u 166) (V (C 309) u 172) (V (C 309) u 38) (V (C 309) u 40) (V (C 309) u 177) (V (C 309) u 175) := by
  have small := D.pos_lt
  have now : ∀ {x p q : Nat}, table.free x p q = true → 187 ≤ p → p ≤ q → q ≤ 309 → V (C q) u x = V (C p) u x :=
    fun h h1 h2 h3 => S.kept h (by omega) h2 (by omega) u
  have next := line% S on 187 199
  have is3 := line% S on 188 189
  rw [now (p := 187) (x := 173) (by by_reduction) le_rfl (by omega) (by omega)] at is3 next
  rw [rnd, D.word]
  by_cases p3 : V (C 187) u 173 = 3
  · -- the block is used up: the next is computed
    rw [p3] at is3 next
    have on198 := jump% S on 189 (show V (C 189) u 180 ≠ 0 by rw [is3]; decide)
    have four := line% S on198 199 200
    rw [now (p := 199) (x := 179) (by by_reduction) (by omega) (by omega) (by omega), next] at four
    have on201 := fall% S on198 200 (show V (C 200) u 184 = 0 by rw [four]; decide)
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left p3, line% S on198 198 309, now (p := 187) (x := 172) (by by_reduction) le_rfl (by omega) (by omega)]
    have a0 := line% S on201 201 309
    have b0 := line% S on201 202 203
    rw [now (p := 187) (q := 201) (x := 38) (by by_reduction) le_rfl (by omega) (by omega)] at a0
    rw [← now (p := 203) (q := 309) (x := 38) (by by_reduction) (by omega) (by omega) (by omega)] at b0
    obtain ⟨s0, s1, s2, s3⟩ := D.small
    -- the carry's three ways
    obtain ⟨on212, way⟩ : On C 212 u ∧ (V (C 309) u 38 ≠ 0 ∧ V (C 309) u 40 = V (C 187) u 40 ∧ V (C 309) u 177 = V (C 187) u 177 ∧
          V (C 309) u 175 = V (C 187) u 175 ∨
        V (C 309) u 38 = 0 ∧ V (C 309) u 40 = (V (C 187) u 40 + 1) % 2 ^ 32 ∧ V (C 309) u 40 ≠ 0 ∧ V (C 309) u 177 = V (C 187) u 177 ∧
          V (C 309) u 175 = V (C 187) u 175 ∨
        V (C 309) u 38 = 0 ∧ (V (C 187) u 40 + 1) % 2 ^ 32 = 0 ∧ V (C 309) u 40 = 0 ∧ V (C 309) u 177 = (V (C 187) u 177 + 1) % 2 ^ 32 ∧
          V (C 309) u 175 = (V (C 187) u 175 + if V (C 309) u 177 = 0 then 1 else 0) % 2 ^ 32) := by
      have lt : V (C 309) u 38 < 2 ^ 32 := by omega
      by_cases z : V (C 309) u 38 = 0
      · have on204 := fall% S on201 203 (show V (C 203) u 185 = 0 by rw [b0, z]; rfl)
        have a1 := line% S on204 204 206
        have b1 := line% S on204 205 206
        rw [now (p := 187) (q := 204) (x := 40) (by by_reduction) le_rfl (by omega) (by omega)] at a1
        by_cases z1 : V (C 206) u 40 = 0
        · have on207 := fall% S on204 206 (show V (C 206) u 186 = 0 by rw [b1, z1]; rfl)
          have a2 := line% S on207 207 309
          have b2 := line% S on207 208 309
          have b3 := line% S on207 209 309
          have a3 := line% S on207 210 309
          rw [now (p := 187) (q := 207) (x := 177) (by by_reduction) le_rfl (by omega) (by omega)] at a2
          rw [now (p := 187) (q := 210) (x := 175) (by by_reduction) le_rfl (by omega) (by omega), b3, b2] at a3
          refine ⟨at% S on207 212, .inr (.inr ⟨z, by omega, line% S on207 211 309, a2, a3.trans ?_⟩)⟩
          rw [show V (C 309) u 177 % 4294967296 = V (C 309) u 177 by omega]
          by_cases h : V (C 309) u 177 = 0 <;> simp [h]
        · have go : V (C 206) u 186 ≠ 0 := by rw [b1, ite_eq_left (by omega)]; decide
          have same := S.leapt (p := 206) (t := 212) (by omega) (at% S on204 206) rfl (by simpa using go) (by omega) (by omega)
          have back : ∀ {x : Nat}, table.free x 212 309 = true → V (C 309) u x = V (C 206) u x := fun h =>
            (now h (by omega) (by omega) le_rfl).trans (same _)
          refine ⟨jump% S on204 206 go, .inr (.inl ⟨z, ?_, ?_, ?_, ?_⟩)⟩
          · rw [back (by by_reduction)]; exact a1
          · rwa [back (by by_reduction)]
          all_goals rw [back (by by_reduction), now (p := 187) (by by_reduction) le_rfl (by omega) (by omega)]
      · have go : V (C 203) u 185 ≠ 0 := by rw [b0, ite_eq_left (by omega)]; decide
        have same := S.leapt (p := 203) (t := 212) (by omega) (at% S on201 203) rfl (by simpa using go) (by omega) (by omega)
        have back : ∀ {x : Nat}, table.free x 212 309 = true → V (C 309) u x = V (C 203) u x := fun h =>
          (now h (by omega) (by omega) le_rfl).trans (same _)
        refine ⟨jump% S on201 203 go, .inl ⟨z, ?_, ?_, ?_⟩⟩ <;>
          rw [back (by by_reduction), now (p := 187) (by by_reduction) le_rfl (by omega) (by omega)]
    have cy := carry s0 s1 s2 s3 a0 way
    rw [line% S on212 308 309]
    exact D.block p3 cy.1 cy.2 (words S (by omega) hi on212 keys cy.1)
  · -- the next word of the block
    have on190 := fall% S on 189 (show V (C 189) u 180 = 0 by rw [is3]; split_ifs <;> omega)
    have i2 := line% S on190 190 192
    have w2 := line% S on190 191 192
    rw [now (p := 187) (x := 173) (by by_reduction) le_rfl (by omega) (by omega)] at i2
    obtain ⟨on199, w⟩ : On C 199 u ∧ V (C 199) u 182 = if V (C 187) u 173 = 3 then V (C 187) u 172 else
        if V (C 187) u 173 = 2 then V (C 187) u 166 else if V (C 187) u 173 = 1 then V (C 187) u 171 else V (C 187) u 170 := by
      rw [ite_eq_right p3]
      by_cases p2 : V (C 187) u 173 = 2
      · have go : V (C 192) u 181 ≠ 0 := by rw [i2, p2]; decide
        refine ⟨jump% S on190 192 go, ?_⟩
        rw [S.leapt (p := 192) (t := 199) (by omega) (at% S on190 192) rfl (by simpa using go) (by omega) (by omega), w2, ite_eq_left p2,
          now (p := 187) (x := 166) (by by_reduction) le_rfl (by omega) (by omega)]
      have on193 := fall% S on190 192 (show V (C 192) u 181 = 0 by rw [i2]; split_ifs <;> omega)
      have i1 := line% S on193 193 195
      have w1 := line% S on193 194 195
      rw [now (p := 187) (x := 173) (by by_reduction) le_rfl (by omega) (by omega)] at i1
      rw [ite_eq_right p2]
      by_cases p1 : V (C 187) u 173 = 1
      · have on196 := fall% S on193 195 (show V (C 195) u 183 = 0 by rw [i1, p1]; rfl)
        have w0 := line% S on196 196 197
        refine ⟨jump% S on196 197, ?_⟩
        rw [S.leapt (p := 197) (t := 199) (by omega) (at% S on196 197) rfl trivial (by omega) (by omega), w0, ite_eq_left p1,
          now (p := 187) (x := 171) (by by_reduction) le_rfl (by omega) (by omega)]
      · have go : V (C 195) u 183 ≠ 0 := by rw [i1]; split_ifs <;> omega
        refine ⟨jump% S on193 195 go, ?_⟩
        rw [S.leapt (p := 195) (t := 199) (by omega) (at% S on193 195) rfl (by simpa using go) (by omega) (by omega), w1, ite_eq_right p1,
          now (p := 187) (x := 170) (by by_reduction) le_rfl (by omega) (by omega)]
    have four := line% S on199 199 200
    rw [now (p := 199) (x := 179) (by by_reduction) (by omega) (by omega) (by omega), next] at four
    have go : V (C 200) u 184 ≠ 0 := by rw [four]; split_ifs <;> omega
    have same := S.leapt (p := 200) (t := 309) (by omega) (at% S on199 200) rfl (by simpa using go) hi (by omega)
    have back : ∀ {x : Nat}, table.free x 187 200 = true → V (C 309) u x = V (C 187) u x := fun h =>
      (same _).trans (now h le_rfl (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · rw [same, now (p := 199) (x := 182) (by by_reduction) (by omega) (by omega) (by omega), w]
    rw [same 179, now (p := 199) (x := 179) (by by_reduction) (by omega) (by omega) (by omega), next, back (x := 170) (by by_reduction),
      back (x := 171) (by by_reduction), back (x := 166) (by by_reduction), back (x := 172) (by by_reduction), back (x := 38) (by by_reduction),
      back (x := 40) (by by_reduction), back (x := 177) (by by_reduction), back (x := 175) (by by_reduction), Nat.mod_eq_of_lt (by omega)]
    exact D.next p3

/-- **A round's draw** leads to the scan, or past it where no token is read. -/
theorem draw (K : Known ℓ c) (R : Round ℓ c t low high q C0) (sp : Span low high q)
    (next : ∀ C' g, Pos g → Aim (rnd ℓ c t) q g → (Chunk ℓ c t low high q g 0 C' ∨ Picked ℓ c t low high q g none C') →
      Wins program c Q n C') : Wins program c Q (n + (319 - 185)) C0 := by
  have H := K.shape
  have small := K.inputs.small
  obtain ⟨L, clear⟩ := R.clear
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction)
    (fun u => (R.here u).ge) R.sound (fun C r h0 p hp S snd _ => ?_) (fun C r h0 S snd => ?_)
  · have on (u) : On C 185 u := by rw [On, h0]; exact R.here u
    rw [show table.busy 185 319 = [185, 186] by by_reduction] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine site_st (R := reach) (D := []) (L := L) (far := 2060) S (by rw [h0]; exact R.sound) le_rfl (by rw [size]; omega)
        ⟨fun v fp k h => .inl (clear.log v fp k (by rw [h0] at h; exact h)), fun v m hm => clear.near v m (by rw [h0] at hm; exact hm)⟩
        rfl rfl (by by_reduction) (fun _ => True) (fun _ _ => trivial) (fun u _ => ?_) (fun y hy => by cases hy) (fun u v _ _ _ => .inr ⟨rfl, ?_⟩)
      · refine ⟨⟨?_, ?_, by change (3072 - 1024) % 8 = 0; rfl⟩, ?_⟩
        · change 1024 ≤ 3072; omega
        · rw [H.dyn]; change 3072 + 8 ≤ 1024 + 2080; omega
        · change 3072 + 8 ≤ 1024 + 2060; omega
      · intro on on' x hx
        rw [snd.arg on (by rw [size]; omega) (a := x) (by rcases List.mem_cons.mp hx with rfl | hx <;> [skip; obtain rfl := List.mem_singleton.mp hx] <;> by_reduction),
          snd.arg on' (by rw [size]; omega) (a := x) (by rcases List.mem_cons.mp hx with rfl | hx <;> [skip; obtain rfl := List.mem_singleton.mp hx] <;> by_reduction)]
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [valueOf, r11 H]
        · obtain rfl := List.mem_singleton.mp hx; rfl
    · obtain rfl := List.mem_singleton.mp hp
      exact can_bar H.flat snd.good rfl fun u => at% S (on u) 186
  · have on0 (u) : On C 185 u := by rw [On, h0]; exact R.here u
    have on (u) : On C 187 u := at% S (on0 u) 187
    have words (u) := store% S (on0 u) 185 187
    have mem : (C 319).mem = (C 187).mem := S.mem (by by_reduction) (by omega) (by omega) le_rfl
    have snd0 : Sound (c := c) written fixed (C 185) := h0 ▸ R.sound
    have legal : Legal ℓ c (C 319) := Legal.on S (h0 ▸ R.legal) (by omega) le_rfl fun m hm => by
      rw [show globals 185 319 = [] from by by_reduction] at hm; cases hm
    have clear : ∀ far, Clear ℓ c far [382] (C 319) := fun far => by
      have := (Phase.start (p := 186) reach S (by omega) (by omega) (fun v => at% S (on0 v) 186) rfl far).on S snd0 (p := 319) (by by_reduction)
        (by omega) (by omega) le_rfl
      rw [show table.array_ (186 + 1) 319 = [] from by by_reduction, show reach.near (186 + 1) = [382] from by by_reduction] at this
      exact clear_of this
    have back : ∀ {x : Nat}, table.free x 185 319 = true → ∀ u, V (C 319) u x = V C0 u x := fun h u => by
      rw [S.kept h le_rfl (by omega) le_rfl u, h0]
    have keys : Keys ℓ c (C 319) := fun u => by
      rw [back (by by_reduction), back (by by_reduction), back (by by_reduction), back (by by_reduction), back (by by_reduction),
        back (by by_reduction)]
      exact R.keys u
    have late : ∀ {x : Nat}, table.free x 309 319 = true → ∀ u, V (C 319) u x = V (C 309) u x := fun h => S.kept h (by omega) (by omega) le_rfl
    have keys' : Keys ℓ c (C 309) := fun u => by
      rw [← late (by by_reduction), ← late (by by_reduction), ← late (by by_reduction), ← late (by by_reduction), ← late (by by_reduction),
        ← late (by by_reduction)]
      exact keys u
    have gen (u) := step S (t := t) (by omega) (by omega) (on u) keys' (by
      have k : ∀ {x : Nat}, table.free x 185 187 = true → V (C 187) u x = V C0 u x := fun h => by
        rw [S.kept h le_rfl (by omega) (by omega) u, h0]
      rw [k (by by_reduction), k (by by_reduction), k (by by_reduction), k (by by_reduction), k (by by_reduction), k (by by_reduction),
        k (by by_reduction), k (by by_reduction), k (by by_reduction)]
      exact R.drawn u)
    obtain ⟨g, ⟨pos, target⟩, only⟩ := target_of_gives (rnd ℓ c t) sp.posQ
    have held : Held ℓ c t low high q g (C 319) :=
      { sound := snd
        legal
        k := fun u => (back (by by_reduction) u).trans (R.k u)
        p := fun u => (back (by by_reduction) u).trans (R.p u)
        keys
        place := fun u => (back (by by_reduction) u).trans (R.place u)
        isLow := fun u => (back (by by_reduction) u).trans (R.isLow u)
        isHigh := fun u => (back (by by_reduction) u).trans (R.isHigh u)
        isQ := fun u => (back (by by_reduction) u).trans (R.isQ u)
        target := fun u => by
          have on309 := at% S (on u) 309
          have h1 := line% S on309 310 314
          have h2 := line% S on309 311 314
          have h2' := line% S on309 312 314
          have h3 := line% S on309 313 314
          rw [S.kept (p := 309) (x := 182) (by by_reduction) (by omega) (by omega) (by omega) u, (gen u).1] at h1
          rw [S.kept (p := 185) (x := 174) (by by_reduction) (by omega) (by omega) (by omega) u, h0, R.isQ] at h3
          rw [S.kept (p := 314) (x := 285) (by by_reduction) (by omega) (by omega) le_rfl u]
          exact only _ _ _ _ h1 h2 h2' h3
        next := fun u => by
          rw [late (by by_reduction), late (by by_reduction), late (by by_reduction), late (by by_reduction), late (by by_reduction),
            late (by by_reduction), late (by by_reduction), late (by by_reduction), late (by by_reduction)]
          exact (gen u).2 }
    refine next _ g pos ((target g).mpr rfl) ?_
    let u0 : Fin ℓ.nthreads := ⟨0, by rw [H.threads]; omega⟩
    have fixed_at (u) : V (C 187) u 11 % 4294967296 = voc ℓ := by
      rw [fix% S snd0 (on u) 11 187, r11 H]
      exact Nat.mod_eq_of_lt small
    obtain ⟨w1, w2⟩ := words u0
    rw [fixed_at, ← mem] at w1
    rw [← mem] at w2
    -- whether there is a chunk to read
    have empty (u) : V (C 314) u 281 = if chunks ℓ = 0 then 1 else 0 := by
      have on309 := at% S (on u) 309
      have h := line% S on309 309 314
      rw [fix% S snd0 on309 144 314, r144 K,
        Nat.mod_eq_of_lt (by unfold chunks; omega)] at h
      exact h
    by_cases none_ : chunks ℓ = 0
    · refine .inr { held with
        here := fun u => ?_
        clear := ⟨_, clear⟩
        words := ⟨_, _, w1, w2, by simp [said]⟩
        passed := fun h => ?_
        candidate := fun x h => by cases h }
      · have on314 := at% S (on u) 314
        have go := (S.branch (by omega) (by omega) on314 (g := some (281, true)) (t := 970) rfl).1 (by simp [empty, none_])
        rw [S.wait (p := 315) (by omega) (by omega) le_rfl (by rw [go]; omega), go]
      · have zero : voc ℓ = 0 := by unfold chunks at none_; omega
        exact .inl ⟨zero, rfl⟩
    · refine .inl { held with
        here := fun u => at% S (fall% S (on u) 314 ((empty u).trans (ite_eq_right none_))) 319
        clear
        lane := fun u => ?_
        even := rfl
        more := Nat.pos_of_ne_zero none_
        index := fun u => ?_
        none_ := w1
        no_last := w2
        carry := fun u => ?_
        past := fun j hj => absurd hj (Nat.not_lt_zero j)
        last := fun u => ?_ }
      all_goals have on315 := fun u => fall% S (on u) 314 ((empty u).trans (ite_eq_right none_))
      · rw [line% S (on315 u) 318 319, fix% S snd0 (on315 u) 2 319, r2]
      · exact line% S (on315 u) 317 319
      · exact line% S (on315 u) 315 319
      · rw [line% S (on315 u) 316 319, Nat.mul_zero, Finset.range_zero, show share ∅ u.val (u + 1) = ∅ from Finset.filter_empty _]
        exact .empty

end Lachesis.Samp
