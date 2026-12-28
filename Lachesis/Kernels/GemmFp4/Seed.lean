import Kernels.GemmFp4.Present
import Kernels.GemmFp4.Reuse

/-! # The elected lane which initializes each word -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {runs : Thread ℓ → List (StepOut Loc)}
  {w w' : Word} {t : Thread ℓ} {p : Spot} {m u q o n : Nat}

namespace Word
theorem bounds (real : w.Real ℓ) : w.off % 8 = 0 ∧ w.off + 8 ≤ 104 := by
  cases w <;> have := real <;> simp only [off,full',empty',Real] at this ⊢ <;> first | omega | decide

theorem mem_fp {u o : Nat} : octet u o ∈ w.fp ↔ u = w.home ∧ w.off ≤ o ∧ o < w.off + 8 := octet_mem

/-- Two words of the launch share no byte. -/
theorem apart (real : w.Real ℓ) (real' : w'.Real ℓ) {l : Loc} (a : l ∈ w.fp) (b : l ∈ w'.fp) : w = w' := by
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp a
  obtain ⟨home,_,_⟩ := octet_mem.mp b
  have := bounds real; have := bounds real'
  have same : w.off = w'.off := by omega
  have e1 : GemmFp4.accFull = 80 := rfl
  have e2 : GemmFp4.accEmpty = 88 := rfl
  have e3 : GemmFp4.paired = 96 := rfl
  cases w <;> cases w' <;> simp only [Word.home,off,full',empty',Real] at home same real real' <;>
    first | (exfalso; omega) | (congr 1 <;> omega)
end Word

/-- The line that initializes a word. -/
def Word.line : Word → Nat
  | .full _ s => 75 + s | .empty _ s => 85 + s | .accFull _ => 100 | .accEmpty _ => 107 | .paired _ => 118

theorem Word.seed (real : w.Real ℓ) : (w.line,w.off) ∈ seeds0 ++ seeds5 := by
  cases w with
  | full z s => exact (by decide : ∀ s < 5, (75+s,8*s) ∈ seeds0 ++ seeds5) s real.2
  | empty z s => exact (by decide : ∀ s < 5, (85+s,40+8*s) ∈ seeds0 ++ seeds5) s real.2
  | accFull => exact (by decide : (100,80) ∈ seeds0 ++ seeds5)
  | accEmpty => exact (by decide : (107,88) ∈ seeds0 ++ seeds5)
  | paired => exact (by decide : (118,96) ∈ seeds0 ++ seeds5)

theorem seeds_apart : ∀ x ∈ seeds0 ++ seeds5, ∀ y ∈ seeds0 ++ seeds5, x.2 < y.2 + 8 → y.2 < x.2 + 8 → x = y := by decide

/-- Who initializes: the elected lane of warp 0 or of the loader. -/
theorem seed_made {win : Bool} {o : Nat} (seed : (p.pc,o) ∈ seeds0 ++ seeds5) : Made t win p ↔ p = heading p.pc ∧ win ∧
    t.2.val / 32 = if (p.pc,o) ∈ seeds0 then 0 else 5 := by
  obtain ⟨line,head,a,b,c,d⟩ := Role.Ok.each (P := fun r => ∀ x ∈ seeds0 ++ seeds5, x.1 ∈ control ∧ r.inHead x.1 = (r.win && r.w == if x ∈ seeds0 then 0 else 5) ∧
    r.inOpening x.1 = false ∧ (∀ b, r.inStep b x.1 = false) ∧ r.inClosing x.1 = false ∧ r.inTail x.1 = false) (by decide +kernel) (Contract.kind_role t win) _ seed
  dsimp only at line head a b c d
  have k0 : kind t = 0 ↔ t.2.val / 32 = 0 := by unfold kind; split_ifs <;> simp_all
  have k5 : kind t = 5 ↔ t.2.val / 32 = 5 := by unfold kind; split_ifs <;> simp_all; omega
  rw [made_iff line]
  simp only [head,a,b,c,d]
  by_cases h : (p.pc,o) ∈ seeds0 <;> simp [h,role,k0,k5]

theorem Word.init_call (real : w.Real ℓ) (home : t.1.val = w.home) (x : Nat → Nat) : callAt t (heading w.line) x = .mbInit (.imm (place (rank t) w.off)) (.imm w.size) := by
  cases w with
  | full z s => have := real.2; obtain rfl : t.1.val = z := home; interval_cases s <;> rfl
  | empty z s => have := real.2; interval_cases s <;> rfl
  | _ => rfl


theorem seeder (h : Contract ℓ text.program) (real : w.Real ℓ) :
    ∃ t : Thread ℓ, t.1.val = w.home ∧ Made t (wins ℓ t) (heading w.line) := by
  have u : w.home / 2 < crowd ℓ := by
    cases w <;> simp only [Word.Real,Word.home] at real ⊢ <;> omega
  let k := if (w.line,w.off) ∈ seeds0 then 0 else 5
  have hk : k < 6 := by dsimp only [k]; split <;> decide
  obtain ⟨t,cta,r,warp,win,_⟩ := lane_of h u (show w.home % 2 < 2 by omega) hk
  unfold pair at cta
  unfold rank at r
  exact ⟨t,by omega,(seed_made (p := heading w.line) (Word.seed real)).mpr ⟨rfl,win,warp⟩⟩

/-- Event at the lane's initialization instruction. -/
def Began (stop : Thread ℓ → Nat) (name : E → Name (Thread ℓ) Loc) (u q : Nat) (e : E) : Prop :=
  ∃ (t : Thread ℓ) (i : Nat) (c : Slot), t.1.val = u ∧ i ≤ stop t ∧ (tape t (wins ℓ t))[i]? = some c ∧
    c.op.isSome ∧ c.spot = heading q ∧ name e = .own t i 0 0

theorem Began.one {b e : E} (inj : Function.Injective name) (seed : (q,o) ∈ seeds0 ++ seeds5)
    (x : Began stop name u q b) (y : Began stop name u q e) : b = e := by
  obtain ⟨t,m,c,home,_,hc,op,at_,key⟩ := x
  obtain ⟨t',m',c',home',_,hc',op',at_',key'⟩ := y
  obtain ⟨_,a,wp⟩ := (seed_made (p := heading q) (t := t) (win := wins ℓ t) seed).mp ⟨c,List.mem_of_getElem? hc,op,at_⟩
  obtain ⟨_,a',wp'⟩ := (seed_made (p := heading q) (t := t') (win := wins ℓ t') seed).mp ⟨c',List.mem_of_getElem? hc',op',at_'⟩
  have ct := home.trans home'.symm
  have ww := wp.trans wp'.symm
  rw [wins,decide_eq_true_eq,elected,ct,ww] at a
  rw [wins,decide_eq_true_eq,elected] at a'
  obtain rfl : t = t' := Prod.ext (Fin.ext ct) (Fin.ext (by omega))
  obtain rfl := (sorted_index (tape_sorted t _) hc hc').2.mp (at_.trans at_'.symm)
  exact inj (key.trans key'.symm)

private theorem init_record {env : Env Reg Loc} {l : List Loc} {s z : State} {r : StepOut Loc}
    (bar : env.mbar (.sp .shared) m = some l) (small : n < 2^32)
    (run : Took env s (.mbInit (.imm m) (.imm n)) r z) :
    ∃ b : MbCount, b.1 = n ∧ r = ⟨[[.acc ⟨l,.fresh b⟩]],[]⟩ := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,TState.val,bar,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨d,hd,rfl,_⟩ := step
  unfold mbCount at hd
  split at hd <;> cases hd
  exact ⟨_,Nat.mod_eq_of_lt small,rfl⟩

theorem Contract.seeds_record (h : Contract ℓ text.program) {j : Nat} {s z : State} {r : StepOut Loc}
    (hs : (j,o) ∈ seeds0 ++ seeds5) (small : n < 2^32) (run : Took ((ℓ.prog text.program).env t) s
      (.mbInit (.imm (place (rank t) o)) (.imm n)) r z) :
    ∃ b : MbCount, b.1 = n ∧ r = ⟨[[.acc ⟨bytes t.1.val o 8,.fresh b⟩]],[]⟩ := by
  have all : ∀ x ∈ seeds0 ++ seeds5, x.2 + 8 ≤ 228352 ∧ x.2 % 8 = 0 := by decide
  obtain ⟨a,b⟩ := all _ hs
  exact init_record (h.mbar .own a b) small run

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Began.one
