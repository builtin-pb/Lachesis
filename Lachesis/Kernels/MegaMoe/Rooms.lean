import Kernels.MegaMoe.Plain6

/-! # The parts of memory, each safe by itself -/

namespace Lachesis.MegaMoe
open Front Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call}

/-- An update of a barrier in shared memory comes after a wait that has shown the phase before it over: what the model's `UnwaitedPhase` asks of each. -/
def Waited (W : World k d C) (a : W.E) : Prop := 1 ≤ (W.H.rv a).phase → ∃ w, (∃ x ∈ W.H.acc? w, x.2.query ∧ x.2.answers) ∧ W.H.SameFp w a ∧ (W.H.rv w).phase = (W.H.rv a).phase ∧ W.H.BaseOrBefore w a ∧ ¬∃ s l f, W.H.rf s l w ∧ ¬W.H.Reads f ∧ W.H.co s f ∧ W.H.co f a
/-- What is asked of the barriers' words from `lo` to `hi` of each block: that they are safe, and that each update waits so. A ring's `Rules` give the second, by `waited`. -/
def SafeMb (W : World k d C) (lo hi : Nat) : Prop := SafeSm W lo hi ∧ ∀ c o a, lo ≤ o → o < hi → W.H.mbUpdate a → W.H.In a (sm c o) → Waited W a

/-- **What the other parts of the proof show of memory**, place by place. With the words of meetings and what nobody writes (`Plain3`, `Plain6`) this is all that any line touches. -/
structure Rooms (W : World k d C) : Prop where
  /-- The two meetings of all blocks, the count of launches and the two signals. -/
  grid : SafeBuf W 0 28
  /-- The counters by which tasks are taken. -/
  taken : SafeBuf W 28 60
  /-- The launch's last word. -/
  last : SafeBuf W 128 136
  /-- How many rows each expert has, block by block; then its total, twice. -/
  counts : SafeBuf W 768 896
  totals : SafeBuf W 17152 17280
  ready : SafeBuf W 33536 33664
  /-- A block of rows' words: how many rows are in the pool; a counter that nobody reads; the slices multiplied; and the slices stored. -/
  filled : SafeBuf W 37632 37984
  idle : SafeBuf W 4231936 4232288
  halves : SafeBuf W 8426240 8426944
  stored : SafeBuf W 16814848 16815200
  /-- What line 608 clears, and line 1443 reads. -/
  cleared : SafeBuf W 21009152 21013472
  /-- The experts' tables of rows. -/
  tables : SafeBuf W 21140224 22246144
  /-- Whose row is at each place of the pool. -/
  owners : SafeBuf W 155357952 155611392
  /-- The pool's rows, their scales and weights; the numbers between the products, and their scales; the results. -/
  pool : SafeBuf W 192314112 235567872
  poolScales : SafeBuf W 235567872 246381312
  poolWeights : SafeBuf W 246381312 246465792
  middle : SafeBuf W 246465792 289719552
  middleScales : SafeBuf W 289719552 300532992
  results : SafeBuf W 300532992 371311872
  /-- The output. -/
  output : ∀ j < Arr.size k .output, Safe W (.heap 1 j)
  /-- A block's shared array: its first part, used twice; the stages of tokens and of weights, and of their scales; the epilogue's largest numbers; the tasks. -/
  front : SafeSm W 0 65536
  tokens : SafeSm W 65536 114688
  weights : SafeSm W 114688 196608
  tokenScales : SafeSm W 196608 201728
  weightScales : SafeSm W 201728 204288
  largest : SafeSm W 204288 205568
  slots : SafeSm W 205568 205632
  /-- The barriers: of the pulls; of the stages and of Tensor Memory's halves; of the last copies; of the tasks. -/
  pulls : SafeMb W 205632 205664
  stages : SafeMb W 205664 205776
  copies : SafeMb W 205776 205904
  tasks : SafeMb W 205904 205936
  /-- The word that says where Tensor Memory's column is. -/
  column : SafeSm W 205936 205940
  /-- Tensor Memory: its cells, a pair's word for both its allocators, and the byte by which a pair hands its column over. -/
  cells : ∀ c < 148, ∀ x < 128, ∀ y < 512, Safe W (.cell c x y)
  allocator : ∀ c < 148, c % 2 = 0 → Safe W (.alloc c 2)
  hand : ∀ c < 148, Safe W (.hand c)

/-- **A ring's rules make its updates wait.** -/
theorem waited {W : World k d C} {B : Type} {P : Exec.Ring.Plan B W.E} (H : P.Rules W.H) {w : B} {a : W.E} (h : P.Arr w a) (hmb : W.H.mbUpdate a) : Waited W a := by
  intro hpos
  obtain ⟨m, p, ha⟩ := h
  have hp := ((H.good W.ha a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q, hq, hbef, heq⟩ := H.return_path W.ha ha
    have ha' : P.Arr w a := ⟨_, _, ha⟩
    have hq' : P.Wait w q := ⟨_, hq⟩
    obtain ⟨z, hw⟩ := H.word w ⟨a, .inl ha'⟩
    have hr := H.waiting W.ha hw hq'
    have hfp : W.H.SameFp q a := fun l => (hr.fp l).trans (hw.arr a ha' l).symm
    rcases H.test hq with ⟨_, hc⟩ | ⟨hnamed, _⟩
    · exact ⟨q, (hc.returns W.ha).query _ rfl, hfp, heq.trans hp.symm, .inr hbef, hw.no_reset H W.ha ha' hr⟩
    have hu := ((H.update ha).modifies (Exec.Ring.Mode.upd_obj ..)).update
    cases he : P.mode w <;> simp [he, Exec.Ring.Mode.named] at hnamed
    simp [mbUpdate, hu, he, Exec.Ring.Mode.upd] at hmb
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.waited
