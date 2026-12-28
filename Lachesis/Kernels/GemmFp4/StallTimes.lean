import Kernels.GemmFp4.Frontier

/-! # The kernel's timetable

The kernel could run its turns one after another: load a step, multiply it, …, store the tile. The time of a stage of a place
is the turn (the head is before the first, the tail after the last), a phase of the turn, the line, and the stage. Within a
turn of `S` steps the phases are

| phase | who |
| --- | --- |
| `2k+1` | the loader's step `k`, and the relay's |
| `0`, `2k+2`, `2S+2` | the first CTA's MMA warp before its steps, in step `k`, and after them (the relay's too, but for its steps) |
| `2S+3`, `2S+4+k`, `2S+12` | the epilogue's warps before their strips, in strip `k`, and after them |

so a step is multiplied after it is loaded in both CTAs, and the second has told the first. In the head the line is the phase,
and the two lines of barrier 2 (366 and 647) are one. At the allocation (646) and at the two steps that wait for the other
CTA's (875, 888) the stages of a pair are told apart by `tick`: the even CTA's leader takes the columns, the odd one's takes
the address over, and then the rest of both warps go on. -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch}

def turnPhase (w r S sub k : Nat) : Nat :=
  if w = 5 then if sub = 0 then 0 else if sub = 1 then 2*k+1 else 2*S+1
  else if w = 4 then if sub = 0 then 0 else if sub = 1 then if r = 0 then 2*k+2 else 2*k+1 else 2*S+2
  else if sub = 0 then 2*S+3 else if sub = 1 then 2*S+4+k else 2*S+12

def tick (t : Thread ℓ) (pc k : Nat) : Nat :=
  if pc = 646 then if k < 2 then k else if t.2.val % 32 = 0 then if rank t = 0 then if k < 7 then k else k+12 else k+10 else k+40
  else if pc = 875 ∨ pc = 888 then if t.2.val % 32 = 0 ∨ k < 2 then k else k+1
  else k

abbrev Time := Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat

def time (t : Thread ℓ) (p : Spot) (k : Nat) : Time :=
  if p.part = 0 then toLex (0,toLex (if kind t = 4 ∧ 366 ≤ p.pc then p.pc+281 else p.pc,toLex (0,tick t p.pc k)))
  else toLex (p.i+1,toLex (if p.part = 1 then turnPhase (kind t) (rank t) (steps ℓ) p.sub p.k else 0,toLex (p.pc,tick t p.pc k)))

theorem time_lt {a b c d a' b' c' d' : Nat} : (toLex (a,toLex (b,toLex (c,d))) : Time) < toLex (a',toLex (b',toLex (c',d'))) ↔
    a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ d < d')) := by
  simp only [Prod.Lex.toLex_lt_toLex]

theorem time_le {a b c d a' b' c' d' : Nat} : (toLex (a,toLex (b,toLex (c,d))) : Time) ≤ toLex (a',toLex (b',toLex (c',d'))) ↔
    a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ d ≤ d')) := by
  simp only [Prod.Lex.toLex_le_toLex]

theorem tick_mono (t : Thread ℓ) (pc : Nat) {k k' : Nat} (le : k ≤ k') : tick t pc k ≤ tick t pc k' := by
  unfold tick; split_ifs <;> omega

/-- What the numbers of a tape's place can be. -/
theorem tape_shape {t : Thread ℓ} {win : Bool} {c : Slot} (hc : c ∈ tape t win) :
    c.spot = ⟨0,0,0,0,c.spot.pc⟩ ∨ (c.spot.part = 1 ∧ c.spot.i < turns ℓ (pair t) ∧
      (c.spot.sub = 0 ∧ c.spot.k = 0 ∨ c.spot.sub = 1 ∧ c.spot.k < (role t win).bodies ℓ ∨ c.spot.sub = 2 ∧ c.spot.k = 0)) ∨
    c.spot = ⟨2,turns ℓ (pair t),0,0,c.spot.pc⟩ := by
  obtain ⟨l,place,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  cases S <;> simp_all [Entry.slot]
  omega

/-- Two threads with one part in the timetable: two of a rank's loader or MMA warp, or any of the epilogue's. -/
def Alike' (t s : Thread ℓ) : Prop := kind t = kind s ∧ rank t = rank s ∨ kind t < 4 ∧ kind s < 4

theorem Alike'.rows {t s : Thread ℓ} (w : Alike' t s) : (∀ S sub k, turnPhase (kind s) (rank s) S sub k = turnPhase (kind t) (rank t) S sub k) ∧ (kind s = 4 ↔ kind t = 4) ∧
    (kind s < 4 ↔ kind t < 4) := by
  rcases w with ⟨w,r⟩ | ⟨a,b⟩
  · rw [w,r]; exact ⟨fun _ _ _ => rfl,Iff.rfl,Iff.rfl⟩
  · refine ⟨fun S sub k => ?_,by omega,by omega⟩
    simp only [turnPhase,show kind s ≠ 5 by omega,show kind s ≠ 4 by omega,show kind t ≠ 5 by omega,show kind t ≠ 4 by omega,ite_false]

/-- **A later place has a later time**, for threads with one part. -/
theorem time_later {t s : Thread ℓ} (w : Alike' t s) {win win' : Bool} {a b : Slot} (ha : a ∈ tape t win) (hb : b ∈ tape s win')
    (turn : pair t = pair s) (lt : a.spot < b.spot) (k k' : Nat) : time t a.spot k < time s b.spot k' := by
  have bodies : (role t win).bodies ℓ = if kind t < 4 then 8 else steps ℓ := rfl
  obtain ⟨ph,four,low⟩ := w.rows
  have bodies' : (role s win').bodies ℓ = if kind t < 4 then 8 else steps ℓ := by rw [← ite_congr (propext low) (fun _ => rfl) fun _ => rfl]; rfl
  have kinds : kind t = 0 ∨ kind t = 1 ∨ kind t = 4 ∨ kind t = 5 := by simpa [role] using (Contract.kind_role t win).2
  have sa := tape_shape ha; have sb := tape_shape hb
  rw [bodies] at sa; rw [bodies',← turn] at sb
  rw [Spot.lt_def] at lt
  obtain ⟨⟨pa,ia,ua,ka,ca⟩,_,_,_⟩ := a; obtain ⟨⟨pb,ib,ub,kb,cb⟩,_,_,_⟩ := b
  unfold time
  simp only [ph,four]
  dsimp only at sa sb lt ⊢
  simp only [Spot.mk.injEq,and_true] at sa sb
  rcases sa with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,_,sa⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> rcases sb with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,_,sb⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [ite_true,one_ne_zero,ite_false,OfNat.ofNat_ne_zero,Nat.reduceEqDiff] <;> rw [time_lt] <;> try omega
  · split_ifs <;> omega
  · rcases Nat.lt_or_ge ia ib with l | l
    · exact .inl (by omega)
    obtain rfl : ia = ib := by omega
    refine .inr ⟨rfl,?_⟩
    unfold turnPhase
    rcases kinds with q | q | q | q <;> simp only [q,Nat.reduceEqDiff,ite_false,ite_true,Nat.reduceLT] at sa sb ⊢ <;>
      rcases sa with ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨rfl,rfl⟩ <;> rcases sb with ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨rfl,rfl⟩ <;>
      simp only [ite_true,one_ne_zero,ite_false,OfNat.ofNat_ne_zero,Nat.reduceEqDiff,eq_self,true_and,lt_self_iff_false,false_or] <;> (try split_ifs) <;> omega

/-- At one place the stages' ticks decide. -/
theorem time_same {t s : Thread ℓ} (w : Alike' t s) (p : Spot) {k k' : Nat} (lt : tick t p.pc k < tick s p.pc k') : time t p k < time s p k' := by
  obtain ⟨ph,four,_⟩ := w.rows
  unfold time
  simp only [ph,four]
  split_ifs <;> rw [time_lt] <;> omega

/-- **Times do not fall along a tape.** -/
theorem time_up (t : Thread ℓ) {win : Bool} {a b : Slot} (ha : a ∈ tape t win) (hb : b ∈ tape t win) {k k' : Nat}
    (le : a.spot < b.spot ∨ a.spot = b.spot ∧ k ≤ k') : time t a.spot k ≤ time t b.spot k' := by
  rcases le with lt | ⟨eq,le⟩
  · exact (time_later (.inl ⟨rfl,rfl⟩) ha hb rfl lt k k').le
  · rw [eq,time,time]; have := tick_mono t b.spot.pc le
    split_ifs <;> rw [time_le] <;> omega

end Lachesis.GemmFp4
