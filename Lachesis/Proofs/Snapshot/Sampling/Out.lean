import Proofs.Snapshot.Sampling.Carry
import Proofs.Snapshot.Sampling.Global

/-!
# The output: thread 0's two stores

Both ways out of the kernel end with thread 0 storing the CTA's token and its flag, after a barrier. `can_out` says such a store is
sound, `Ended.of` what the CTA's run has done then, and `leave` that the CTA wins from the last line.
-/
namespace Lachesis.Samp
open Front
open Lockstep.Read hiding operands
open Lockstep hiding arg
open Targets.FiTopkToppSampling hiding text V

set_option maxRecDepth 8000

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {Says : Option Nat → Prop} {b e p s k a : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

/-- Where CTA `c` writes `k` bytes: its token, or its flag. -/
def Outlet (ℓ : KLaunch) (c a k : Nat) : Prop := a = Targets.FiTopkToppSampling.tokens ℓ + 4 * c ∧ k = 4 ∨ a = valid ℓ + c ∧ k = 1

/-- What the host guarantees of the outputs: allocated, aligned, apart from each other, from the inputs and between CTAs. -/
structure Outlets (ℓ : KLaunch) (c : Fin ℓ.nctas) : Prop where
  mine : ∀ {a k}, Outlet ℓ c a k → a % k = 0 ∧ a + k ≤ 2 ^ 64 ∧ ∃ fp, Mine ℓ a k fp
  apart : ∀ {c' a a' k k'}, c' < ℓ.nctas → Outlet ℓ c a k → Outlet ℓ c' a' k' → (a, k, c.val) ≠ (a', k', c') → ∀ i < k, ∀ j < k', a + i ≠ a' + j
  small : ℓ.args.getD 3 0 + 4 * ℓ.nctas ≤ 2 ^ 64 ∧ ℓ.args.getD 4 0 + ℓ.nctas ≤ 2 ^ 64

theorem outlets_of (hc : Contract ℓ program) (c : Fin ℓ.nctas) : Outlets ℓ c := by
  have H := shape_of hc
  have grid : ℓ.nctas = B ℓ := by simp [KLaunch.nctas, B, PTX.vol, H.grid]
  have lt := c.isLt
  have small : Targets.FiTopkToppSampling.tokens ℓ + 4 * B ℓ ≤ 2 ^ 64 ∧ valid ℓ + B ℓ ≤ 2 ^ 64 := by
    obtain ⟨_, adm, -, -, -, -, -, -, -, -, -, al, -⟩ := id hc
    have room := adm.2.2.2.2.1
    have ends : ∀ o ∈ outputs ℓ, ∀ j < o.2, o.1 + j < 2 ^ 64 := fun o ho j hj => by
      obtain ⟨l, h⟩ := Option.isSome_iff_exists.mp (al o ho j hj)
      obtain ⟨q, A, hA, -, h, -⟩ := allocLoc_byte h
      exact h.trans_le (room A (List.mem_of_getElem? hA))
    have h1 := ends _ out_token (4 * B ℓ - 1) (by change _ < 4 * B ℓ; omega)
    have h2 := ends _ out_valid (B ℓ - 1) (by change _ < B ℓ; omega)
    dsimp only at h1 h2
    omega
  refine ⟨fun h => ?_, fun lt' h h' ne i hi j hj eq => ?_, grid ▸ small⟩
  · obtain ⟨_, -, -, -, -, -, -, -, -, -, al4, al, -⟩ := id hc
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega, mine_exists fun j hj => by
        have := al _ out_token (4 * c + j) (by change _ < 4 * B ℓ; omega)
        rwa [← Nat.add_assoc] at this⟩
    · exact ⟨by omega, by omega, mine_exists fun j hj => by
        have := al _ out_valid (c + j) (by change _ < B ℓ; omega)
        rwa [← Nat.add_assoc] at this⟩
  · have lt := lt.trans_eq grid
    have lt' := lt'.trans_eq grid
    obtain ⟨h1, h2, -⟩ := apart_out hc lt lt'
    have h3 := (apart_out hc lt' lt).2.1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := h1 i hi j hj eq; exact ne rfl
    · exact h2 i hi j hj eq
    · exact h3 j hj i hi eq.symm
    · exact ne (by simp only [Prod.mk.injEq, true_and]; omega)

/-- A byte of `Mine` is a byte of global memory, at its address. -/
theorem mine_mem {fp : List Loc} (h : Mine ℓ a k fp) {l : Loc} (hl : l ∈ fp) : (∃ j < k, ℓ.allocLoc 1 (a + j) = some l) ∧
    program.V.spaceOf l = .global ∧ ∀ nm pl b, l ≠ .byte nm pl b := by
  obtain ⟨j, hj, h⟩ := mem_mapM h hl
  refine ⟨⟨j, List.mem_range.mp hj, h⟩, ?_⟩
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h
  exact ⟨rfl, by simp⟩

/-- Two outlets that are not one share no byte. -/
theorem Outlets.off (O : Outlets ℓ c) {c' a' k' : Nat} (lt : c' < ℓ.nctas) (h : Outlet ℓ c a k) (h' : Outlet ℓ c' a' k') (ne : (a, k, c.val) ≠ (a', k', c'))
    {fp : List Loc} (m : Mine ℓ a k fp) {l : Loc} (hl : l ∈ fp) : ¬∃ j < k', ℓ.allocLoc 1 (a' + j) = some l := fun ⟨j, hj, e⟩ => by
  obtain ⟨⟨i, hi, e'⟩, -⟩ := mine_mem m hl
  exact O.apart lt h h' ne i hi j hj (allocLoc_inj e' e)

theorem elems_out (O : Outlets ℓ c) (h : Outlet ℓ c a k) (t : Nat) : ∃ fp, Mine ℓ a k fp ∧ (ℓ.env program c t).elems (.sp .global) k 1 a = some [fp] := by
  obtain ⟨al, -, fp, hm⟩ := O.mine h
  have pos : 0 < k := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have first := (mapM_getElem? hm).2 0
  rw [List.getElem?_range pos, List.getElem?_eq_getElem (by rw [(mapM_getElem? hm).1]; simpa using pos), Option.bind_some, Nat.add_zero] at first
  refine ⟨fp, hm, ?_⟩
  rw [Env.elems_one, Env.bytes, locate_global al, first]
  simp only [locate_global (Nat.mod_one _)]
  exact congrArg (Option.map _) hm

/-- What thread `t` touches storing to the output's place. -/
theorem touches_out {t : Nat} {st : Flow.State} {sem : Strength Wr} {src v : Src Nat} (O : Outlets ℓ c) (h : Outlet ℓ c (Lockstep.read st src) k) (fp : List Loc) (kd : Kind) :
    touches (ℓ.env program c t) (Lockstep.read st) (.st sem (.sp .global) k src [v]) fp kd ↔
      Mine ℓ (Lockstep.read st src) k fp ∧ kd = .write (Lockstep.read st v % 2 ^ (8 * k)) := by
  obtain ⟨fp', hm, el⟩ := elems_out O h t
  simp only [touches, List.length_singleton, el, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, x, h1, h2, rfl⟩
    obtain rfl : i = 0 := by have := (List.getElem?_eq_some_iff.mp h2).1; simpa using this
    cases h1; cases h2
    exact ⟨hm, rfl⟩
  · rintro ⟨h1, rfl⟩
    cases h1.symm.trans hm
    exact ⟨0, v, rfl, rfl, rfl⟩

/-- **A store of the output is sound**: by thread 0 alone, no other of the phase's stores there. -/
theorem can_out (K : Known ℓ c) (O : Outlets ℓ c) (S : Sweep table c b p C r) (snd : Sound (c := c) written fixed (C p))
    (fresh : ∀ v fp kd, ¬(C s).log v fp kd) (bs : b ≤ s) (sp : s ≤ p) (none' : table.open_ s p = true) {sem : Strength Wr} {src v : Src Nat}
    (line : table.line p = some (none, .st sem (.sp .global) k src [v])) (who : ∀ u, On C p u → u.val = 0)
    (place : ∀ u, On C p u → Outlet ℓ c (Lockstep.arg (C p) u src) k)
    (before : ∀ m ∈ globals s p, ∀ u, On C m u → ∃ g sem k' src' v', table.line m = some (g, .st sem (.sp .global) k' src' [v']) ∧ k' ≠ k ∧
      Outlet ℓ c (Lockstep.arg (C m) u src') k') : Can program c p (C p) := by
  have F := K.shape.flat
  refine can_data F reach snd line rfl (L := (List.finRange ℓ.nthreads).flatMap fun v => reach.near ((C p).head v).pc)
    (fun v m hm => List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hm⟩) (fun u on _ => ?_) (fun u on _ fp kd tc v' fp' k' hl => ?_)
    (fun u v' on on' _ _ fp kd fp' kd' t1 t2 => ?_) (fun u on _ fp tc => ?_) (fun u on _ fp y' k' tc => ?_)
    (fun u on _ fp kd tc l hl t ne m wr g' j hm w => ?_)
  · have line' : table.line ((C p).st u).pc = some (none, .st sem (.sp .global) k src [v]) := by rw [show ((C p).st u).pc = p from on]; exact line
    obtain ⟨n, hn⟩ := (snd.good u).value line' (env := ℓ.env program c u) (a := src) (by simp [Lockstep.operands])
    obtain ⟨ns, hns⟩ := (snd.good u).values line' (env := ℓ.env program c u) (xs := [v]) fun x hx => List.mem_cons_of_mem _ hx
    have eq : Lockstep.arg (C p) u src = n := F.val hn
    obtain ⟨fp, -, el⟩ := elems_out O (eq ▸ place u on) u
    refine ⟨_, ((C p).st u).adv, ⟨(), by
      simp only [Instr.step, hn, List.length_singleton, el, hns, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl⟩, ⟨?_, ?_⟩, (snd.good u).1⟩ <;>
    · intro st m
      cases List.mem_singleton.mp m
      intros
      rename_i hm
      obtain ⟨_, _, eq⟩ := List.mem_map.mp hm
      cases eq
  · obtain ⟨mine, -⟩ := (touches_out O (place u on) fp kd).mp tc
    refine .inl fun l m1 m2 => ?_
    obtain ⟨-, glob, -⟩ := mine_mem mine m2
    rcases (S.logged none' bs sp le_rfl v' fp' k').mp hl with h | ⟨m, h1, h2, on', acc⟩
    · exact fresh _ _ _ h
    obtain ⟨mem, g, i, line1, -, tc'⟩ := acc_global S h1 h2 bs le_rfl on' acc m1 glob
    obtain ⟨g', sem', k1, src', v1, line2, ne, out⟩ := before m mem v' on'
    cases line1.symm.trans line2
    obtain ⟨mine', -⟩ := (touches_out O out fp' k').mp tc'
    exact O.off c.isLt (place u on) out (fun e => ne (by exact (congrArg (·.2.1) e).symm)) mine m2 (mine_mem mine' m1).1
  · obtain rfl : u = v' := Fin.ext ((who u on).trans (who v' on').symm)
    obtain ⟨m1, rfl⟩ := (touches_out O (place u on) fp kd).mp t1
    obtain ⟨m2, rfl⟩ := (touches_out O (place u on) fp' kd').mp t2
    cases m1.symm.trans m2
    exact .inr (.inr (.inl ⟨rfl, _, rfl, rfl⟩))
  · cases ((touches_out O (place u on) fp _).mp tc).2
  · cases ((touches_out O (place u on) fp _).mp tc).2
  · obtain ⟨mine, -⟩ := (touches_out O (place u on) fp kd).mp tc
    obtain ⟨-, -, heap⟩ := mine_mem mine hl
    have ne' : c.val ≠ t.1.val := fun e => ne (Fin.ext e.symm)
    rcases wrote_out K.shape heap O.small wr hm w with h | h
    · exact O.off (a' := Targets.FiTopkToppSampling.tokens ℓ + 4 * t.1) (k' := 4) t.1.isLt (place u on) (.inl ⟨rfl, rfl⟩) (fun e => ne' (congrArg (·.2.2) e)) mine hl h
    · exact O.off (a' := valid ℓ + t.1) (k' := 1) t.1.isLt (place u on) (.inr ⟨rfl, rfl⟩) (fun e => ne' (congrArg (·.2.2) e)) mine hl ⟨0, by omega, h⟩

/-- The address registers of the two ways out hold the outlets. -/
theorem out_at (K : Known ℓ c) (O : Outlets ℓ c) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ p) (hi : p ≤ e)
    (inside : p < program.body.length) {u : Fin ℓ.nthreads} (on : On C p u) {x : Nat} (hx : (fixed.set.testBit x && (written.known p).testBit x) = true) :
    (x = 1000 ∨ x = 1576 → Lockstep.arg (C p) u (.disp x 64 0) = Targets.FiTopkToppSampling.tokens ℓ + 4 * c) ∧
      (x = 1001 ∨ x = 1577 → Lockstep.arg (C p) u (.disp x 64 0) = valid ℓ + c) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ : (fixed.val c u 1000 = Targets.FiTopkToppSampling.tokens ℓ + 4 * c ∧
    fixed.val c u 1576 = Targets.FiTopkToppSampling.tokens ℓ + 4 * c) ∧ fixed.val c u 1001 = valid ℓ + c ∧ fixed.val c u 1577 = valid ℓ + c :=
    out_regs K.shape c u O.small
  have a1 := (O.mine (.inl ⟨rfl, rfl⟩)).2.1
  have a2 := (O.mine (.inr ⟨rfl, rfl⟩)).2.1
  rw [arg_disp le_rfl, (S.sound snd lo hi).value on inside h1 h2, Int.toNat_zero, Nat.add_zero]
  refine ⟨?_, ?_⟩ <;> rintro (rfl | rfl) <;> [rw [o1]; rw [o2]; rw [o3]; rw [o4]] <;> exact Nat.mod_eq_of_lt (by omega)

/-- **What the CTA has done once thread 0 has stored `s`**: read only what decides it, and written it. -/
theorem end_of (H : Shape ℓ) (O : Outlets ℓ c) (S : Sweep table c b e C r) (be : b ≤ e) (legal : Legal ℓ c (C b)) {pT pV : Nat} {semT semV : Strength Wr}
    {sT sV vT vV : Src Nat} (two : globals b e = [pT, pV]) (lT : table.line pT = some (none, .st semT (.sp .global) 4 sT [vT]))
    (lV : table.line pV = some (none, .st semV (.sp .global) 1 sV [vV])) (rT : b ≤ pT ∧ pT < e) (rV : b ≤ pV ∧ pV < e)
    (whoT : ∀ u, On C pT u ↔ u.val = 0) (whoV : ∀ u, On C pV u ↔ u.val = 0)
    (aT : ∀ u, On C pT u → Lockstep.arg (C pT) u sT = Targets.FiTopkToppSampling.tokens ℓ + 4 * c) (aV : ∀ u, On C pV u → Lockstep.arg (C pV) u sV = valid ℓ + c) {s : Option Nat}
    (xT : ∀ u, On C pT u → Lockstep.arg (C pT) u vT % 2 ^ 32 = s.getD 0) (xV : ∀ u, On C pV u → Lockstep.arg (C pV) u vV % 2 ^ 8 = if s.isSome then 1 else 0)
    (sampled : voc ℓ < 2 ^ 31 → Says s) :
    End ℓ c Says (C e) := by
  let u0 : Fin ℓ.nthreads := ⟨0, by rw [H.threads]; omega⟩
  have oT : Outlet ℓ c (Targets.FiTopkToppSampling.tokens ℓ + 4 * c) 4 := .inl ⟨rfl, rfl⟩
  have oV : Outlet ℓ c (valid ℓ + c) 1 := .inr ⟨rfl, rfl⟩
  -- each access of global memory is an earlier read, the token's store or the flag's
  have all : ∀ u fp k, (C e).seen u fp k → ∀ l ∈ fp, program.V.spaceOf l = .global → k = .read ∧ Given ℓ c l ∨
      (Mine ℓ (Targets.FiTopkToppSampling.tokens ℓ + 4 * c) 4 fp ∧ k = .write (s.getD 0)) ∨ Mine ℓ (valid ℓ + c) 1 fp ∧ k = .write (if s.isSome then 1 else 0) := by
    intro u fp k hs l hl glob
    rcases seen_on S be le_rfl hs hl glob with h | ⟨m, mem, on, g, i, line, -, tc⟩
    · exact .inl (legal u fp k h l hl glob)
    rw [two] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · cases lT.symm.trans line
      have ad : Lockstep.read ((C m).st u) sT = _ := aT u on
      have := (touches_out O (ad.symm ▸ oT) fp k).mp tc
      rw [ad, show Lockstep.read ((C m).st u) vT % 2 ^ (8 * 4) = _ from xT u on] at this
      exact .inr (.inl this)
    · cases lV.symm.trans line
      have ad : Lockstep.read ((C m).st u) sV = _ := aV u on
      have := (touches_out O (ad.symm ▸ oV) fp k).mp tc
      rw [ad, show Lockstep.read ((C m).st u) vV % 2 ^ (8 * 1) = _ from xV u on] at this
      exact .inr (.inr this)
  -- the two stores happen
  have store : ∀ {p k a v x} {sem : Strength Wr} {src : Src Nat}, b ≤ p ∧ p < e → table.line p = some (none, .st sem (.sp .global) k src [v]) →
      On C p u0 → Lockstep.arg (C p) u0 src = a → Outlet ℓ c a k → Lockstep.arg (C p) u0 v % 2 ^ (8 * k) = x → ∀ fp, Mine ℓ a k fp → (C e).seen u0 fp (.write x) := by
    rintro p k a v x sem src ⟨h1, h2⟩ line on rfl out rfl fp mine
    exact (S.seen le_rfl be le_rfl u0 fp _).mpr (.inr ⟨p, h1, h2, on, (S.acc h1 h2 on line fp _).mpr ⟨trivial, (touches_out O out fp _).mpr ⟨mine, rfl⟩⟩⟩)
  have some_ : ∀ {a k fp}, Outlet ℓ c a k → Mine ℓ a k fp → ∃ l ∈ fp, program.V.spaceOf l = .global := by
    intro a k fp out mine
    have pos : 0 < k := by rcases out with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
    have len := (mapM_getElem? mine).1
    have m := List.getElem_mem (l := fp) (n := 0) (by rw [len]; simpa using pos)
    exact ⟨_, m, (mine_mem mine m).2.1⟩
  have differ : ∀ {fp}, Mine ℓ (Targets.FiTopkToppSampling.tokens ℓ + 4 * c) 4 fp → ¬Mine ℓ (valid ℓ + c) 1 fp := fun {fp} h h' => by
    obtain ⟨l, hl, -⟩ := some_ oT h
    exact O.off c.isLt oT oV (by simp) h hl (mine_mem h' hl).1
  refine ⟨fun u fp k hs no l hl glob => ?_, fun u fp k hs no l hl glob => ?_, fun small => ⟨s, sampled small, fun fp => ⟨fun mine => ⟨⟨u0, ?_⟩, fun u v hs => ?_⟩,
    fun mine => ⟨⟨u0, ?_⟩, fun u v hs => ?_⟩⟩⟩⟩
  · rcases all u fp k hs l hl glob with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h.2
    · exact absurd h (no _)
    · exact absurd h (no _)
  · rcases all u fp k hs l hl glob with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact absurd h.1 no
    · exact ⟨_, h', .inl h⟩
    · exact ⟨_, h', .inr h⟩
  · have on := (whoT u0).mpr rfl
    exact store rT lT on (aT u0 on) oT (xT u0 on) fp mine
  · obtain ⟨l, hl, glob⟩ := some_ oT mine
    rcases all u fp _ hs l hl glob with h | ⟨-, h⟩ | ⟨h, -⟩
    · cases h.1
    · exact Kind.write.inj h
    · exact absurd h (differ mine)
  · have on := (whoV u0).mpr rfl
    exact store rV lV on (aV u0 on) oV (xV u0 on) fp mine
  · obtain ⟨l, hl, glob⟩ := some_ oV mine
    rcases all u fp _ hs l hl glob with h | ⟨h, -⟩ | ⟨-, h⟩
    · cases h.1
    · exact absurd mine (differ h)
    · exact Kind.write.inj h

/-- **From the last line** the CTA leaves, and has won. -/
theorem leave (H : Shape ℓ) {C0 : Cfg ℓ.nthreads} (here : ∀ u, (C0.st u).pc = 1504) (snd : Sound (c := c) written fixed C0) (won : End ℓ c Says C0) :
    Wins program c (End ℓ c Says) 1 C0 := by
  refine Wins.run (n := 0) (b := 1504) (e := 1505) H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (here u).ge) snd
    (fun C r h0 p hp => by rw [show table.busy 1504 1505 = [] from by by_reduction] at hp; cases hp) fun C r h0 S snd => .done (fun u => ?_) ?_
  · obtain ⟨l, line, next, -⟩ := S.goes le_rfl (by omega) (show On C 1504 u by rw [On, h0]; exact here u)
    cases line.symm.trans (show table.line 1504 = some (none, .exit) from rfl)
    have next : program.body.length = _ := Option.some.inj next
    change program.body[_]? = none
    rw [← next]; exact List.getElem?_eq_none le_rfl
  · have same : ∀ u fp k, (C 1505).seen u fp k ↔ C0.seen u fp k := fun u fp k => by
      rw [← h0, S.seen le_rfl (by omega) le_rfl]
      refine ⟨fun h => h.elim id fun ⟨m, h1, h2, on, acc⟩ => ?_, .inl⟩
      obtain rfl : m = 1504 := by omega
      exact ((S.acc le_rfl (by omega) on (line := (rfl : table.line 1504 = some (none, .exit))) fp k).mp acc).2.elim
    have eq : (C 1505).seen = C0.seen := by funext u fp k; exact propext (same u fp k)
    exact ⟨eq ▸ won.reads, eq ▸ won.writes, eq ▸ won.sampled⟩

end Lachesis.Samp
