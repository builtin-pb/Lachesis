import Kernels.SparseAttention.ShieldRows

/-! # A step defining an address register gives its row -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {a b j : Nat} {e : Row}

theorem Step.code (h : Setup k d) (hn : Step (env k d t) t s r z) {l : Flow.Line}
    (hl : line s.pc = l) : (env k d t).code[s.pc]? = some l := by
  rw [h.code t (Nat.ble_eq_true_of_le (next_goes h hn.1).1), hl]

theorem Step.alu (h : Setup k d) (hn : Step (env k d t) t s r z) {o : AluOp}
    {as : List (Src Reg)} {ns : List Nat} (hl : line s.pc = (none,.alu o a as))
    (hs : as.mapM (s.val (env k d t)) = some ns) (ha : as.length = o.arity)
    (hu : o.unspec ns = none) : z = (s.set a (o.apply ns)).adv :=
  (next_alu hn.1 (hn.code h hl) hs ha hu).2

theorem Step.mapa (h : Setup k d) (hn : Step (env k d t) t s r z) {u v : Src Reg}
    {y : Nat} (hl : line s.pc = (none,.mapa a u v))
    (hu : s.val (env k d t) u = some y) (hv : s.val (env k d t) v = some 0)
    (hy : y < 2^24) : z = (s.set a y).adv := by
  have st (m n) : Instr.step (env k d t) s m n (.mapa a u v) =
      some (⟨[],[]⟩,(s.set a y).adv) := by
    simp only [Instr.step, hu, hv, h.mapa t hy, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hc := hn.code h hl
  rcases hn.1 with hg | hf
  · obtain ⟨_, _, hr⟩ := took hc rfl hg
    rw [st] at hr
    cases hr
    rfl
  · have can : Can (env k d t) s (.mapa a u v) := ⟨.all,.all,_,_,st _ _⟩
    obtain ⟨_, _, hg⟩ := can.valid hc rfl
    exact (hf.noStep.2 _ _ hg).elim

theorem Step.counter (h : Setup k d) (hn : Step (env k d t) t s r z)
    (hk : Known s.pc t.2.val s.regs) (hc : counterSet s.pc a (line s.pc) = true) :
    ∃ i < 2^32, z.regs a = some i := by
  unfold counterSet at hc
  split at hc
  · rename_i hl
    rw [nbeq] at hc
    rw [hc, hn.alu h (ns := [0]) hl rfl rfl rfl]
    exact ⟨0, by decide, by simp [TState.adv, AluOp.apply]⟩
  · rename_i hl
    rw [Bool.and_eq_true, nbeq] at hc
    obtain ⟨i, hi, hi'⟩ := hk.counter hc.2
    rw [hc.1, hn.alu h (ns := [i]) hl (by simp [List.mapM_cons,TState.val,hi']) rfl rfl]
    exact ⟨i, hi, by simp [TState.adv, AluOp.apply]⟩
  · rename_i n hl
    rw [Bool.and_eq_true, nbeq] at hc
    obtain ⟨i, _, hi'⟩ := hk.counter hc.2
    rw [hc.1, hn.alu h (ns := [i,n]) hl (by simp [List.mapM_cons,TState.val,hi']) rfl rfl]
    exact ⟨(i+n)%2^32, Nat.mod_lt _ (by decide), by simp [TState.adv, AluOp.apply]⟩
  · cases hc

theorem Step.scale (h : Setup k d) (hn : Step (env k d t) t s r z)
    (hk : Known s.pc t.2.val s.regs) (hne : b ≠ a)
    (hc : scaleSet s.pc a b j (line s.pc) = true) :
    ∃ i < 2^32, z.regs b = some i ∧ Scaled j i (z.regs a) := by
  unfold scaleSet at hc
  split at hc
  · rename_i hl
    simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩, hc⟩ := hc
    obtain ⟨i, hi, hi'⟩ := hk.counter hc
    rw [hn.alu h (ns := [i,2863311531]) hl (by simp [List.mapM_cons,TState.val,hi']) rfl rfl]
    exact ⟨i, hi, by simp [TState.adv, hne, hi'], fun _ => by simp [TState.adv],
      nofun, nofun⟩
  · rename_i hl
    simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨⟨rfl,rfl⟩, hc⟩ := hc
    obtain ⟨i, hi, hi', hy⟩ := hk.scale hc
    have h0 := hy.1 rfl
    rw [hn.alu h (ns := [AluOp.apply (.mulHi 32 false) [i,2863311531],1])
      hl (by simp [List.mapM_cons,TState.val,h0]) rfl rfl, div3 hi]
    exact ⟨i, hi, by simp [TState.adv, hne, hi'], nofun, fun _ => by simp [TState.adv], nofun⟩
  · rename_i hl
    simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨⟨rfl,rfl⟩, hc⟩ := hc
    obtain ⟨i, hi, hi', hy⟩ := hk.scale hc
    have h1 := hy.2.1 rfl
    rw [hn.alu h (ns := [i/3,3]) hl (by simp [List.mapM_cons,TState.val,h1]) rfl rfl]
    exact ⟨i, hi, by simp [TState.adv, hne, hi'], nofun, nofun, fun _ => by simp [TState.adv]⟩
  · cases hc

theorem Step.stage (h : Setup k d) (hn : Step (env k d t) t s r z)
    (hk : Known s.pc t.2.val s.regs) (hne : a ≠ 0)
    (hc : stageSet s.pc a (line s.pc) = true) :
    z.regs a = some (slotOf z.regs a) := by
  unfold stageSet at hc
  split at hc
  · rename_i hl
    simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨i, hi, hi', hy⟩ := hk.scale hc
    have h2 := hy.2.2 rfl
    rw [hn.alu h (ns := [i,AluOp.apply (.mulLo 32) [i/3,3]]) hl
      (by simp [List.mapM_cons,TState.val,hi',h2]) rfl rfl, mod3 hi]
    simp [slotOf, hne, TState.adv]
  · cases hc

end Lachesis.SparseAttention.Shield
