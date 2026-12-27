import Kernels.SparseAttention.ShieldVote
import Kernels.SparseAttention.ShieldKeep

/-! # Maintaining the clock and the election over a prefix -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {m n : Nat} {g : Guard Reg} {tk : Bool}

structure Round (t : Thread k) (n : Nat) (s : State) : Prop extends Bound t s where
  vote : Vote t s
  init : before s.pc = true → n = 0
  par : Knows s (parity s.pc (n%2))

theorem Round.start (h : Setup k d) (hs : At (fun _ => True) s 126 m (common t)) :
    Round t 0 s := by
  refine ⟨Shield.start h hs,?_,fun _ => rfl,?_⟩
  · unfold Vote
    rw [hs.pc]
    simp
  · rw [hs.pc]
    change Knows s []
    intro a b h
    cases h

private theorem par_next (h : Setup k d) (hs : Round t n s)
    (hn : Step (env k d t) t s r z) (hc : parTo s.pc z.pc (n%2) (line s.pc) = true) :
    Knows z (parity z.pc (tally s.pc n%2)) := by
  have he : tally s.pc n%2 = tally s.pc (n%2)%2 := by
    unfold tally
    cases note s.pc <;> simp only [Bool.cond_true,Bool.cond_false] <;> omega
  rw [he]
  intro a y hy
  have ha := List.all_eq_true.1 hc (a,y) (Sym.mem_of_lookup hy)
  rw [Bool.or_eq_true] at ha
  rcases ha with ha | ha
  · rw [Bool.and_eq_true, beq_iff_eq] at ha
    have hf := (next_goes h hn.1).2.1
    rw [hf a]
    · exact hs.par ha.2
    · intro hm
      have hh := ha.1
      rw [show (Instr.dsts (line s.pc).2).any (Nat.beq a) = true from
        List.any_eq_true.2 ⟨_, hm, Nat.beq_refl _⟩] at hh
      cases hh
  · split at ha
    · rename_i hl
      simp only [Bool.and_eq_true,nbeq] at ha
      obtain ⟨⟨rfl,hA⟩,hv⟩ := ha
      obtain ⟨ns,hu,hv⟩ := opt_any hv
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,nbeq] at hv
      rw [hn.alu h hl (hs.par.opds (h.ofText t) hu) hA hv.1, hv.2]
      simp [TState.adv]
    · cases ha

theorem Round.next (h : Setup k d) (hs : Round t n s)
    (hn : Out (env k d t) t s r z) (hr : Route s z g tk) :
    Round t (tally s.pc n) z ∧ after s.pc = part z.pc := by
  have h0 := hs.toBound.next h hn.1 hr
  have hc := hr.ok clockTest (clock_ok hs.pc (next_goes h hn.1.1).1)
  simp only [clockTest, Bool.and_eq_true,Bool.or_eq_true, Bool.not_eq_true',nbeq] at hc
  obtain ⟨⟨⟨⟨hv,hp⟩,hz⟩,he⟩,ho⟩ := hc
  refine ⟨⟨h0,hs.vote.next h hn hv,?_,par_next h hs hn.1 ?_⟩,hp⟩
  · intro hq
    obtain ⟨h₁,h₂⟩ := hz.resolve_left (by simp [hq])
    rw [tally,h₂,hs.init h₁]; rfl
  · rcases Nat.mod_two_eq_zero_or_one n with hmod|hmod
    · rw [hmod]; exact he
    · rw [hmod]
      exact ho.resolve_left (fun h => by rw [hs.init h] at hmod; cases hmod)

end Lachesis.SparseAttention.Shield
