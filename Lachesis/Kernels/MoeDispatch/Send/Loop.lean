import Kernels.MoeDispatch.Entry

/-! # A loop with a variable path length

All three dispatch loops keep the meeting count unchanged. The path
of one iteration depends on its reads. The starting step of the next
iteration follows from those reads. -/

namespace Lachesis.Dispatch.Send.Loop
open Front Lachesis.Flow

variable {A : Type} (next : Nat → Nat → A → Nat)
    (events : Nat → Nat → A → Actions) (i : Nat) (d : Nat → A)

def pos : Nat → Nat
  | 0 => i
  | k+1 => next k (pos k) (d k)

def log (n : Nat) := (List.range n).flatMap fun k => events k (pos next i d k) (d k)

theorem mem {n k : Nat} {r : Record} :
    (k,r) ∈ log next events i d n ↔
      ∃ a < n, (k,r) ∈ events a (pos next i d a) (d a) := by
  simp [log]

variable {next events i d} {n k : Nat}

theorem congr {d' : Nat → A} (agree : ∀ j < n, d j = d' j) :
    pos next i d n = pos next i d' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pos,pos,ih (fun _ h => agree _ (Nat.lt_succ_of_lt h)),agree _ (Nat.lt_succ_self _)]

theorem log_congr {d' : Nat → A} (agree : ∀ j < n, d j = d' j) :
    log next events i d n = log next events i d' n := by
  apply List.flatMap_congr
  intro j hj
  have lt := List.mem_range.mp hj
  rw [congr (d' := d') (fun _ h => agree _ (h.trans lt)),agree j lt]

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {pc : Nat → Nat} {regs : Nat → Regs} {m : Nat}

theorem run (seed : A)
    (body : ∀ k < n, ∀ j, T.Walk j j (pc k) m (regs k) [] →
      ∃ a, T.Walk j (next k j a) (pc (k+1)) m (regs (k+1)) (events k j a))
    (start : T.Walk i i (pc 0) m (regs 0) []) :
    ∃ d, T.Walk i (pos next i d n) (pc n) m (regs n) (log next events i d n) := by
  induction n with
  | zero => exact ⟨fun _ => seed,start⟩
  | succ n ih =>
    obtain ⟨d,w⟩ := ih (fun k hk => body k (Nat.lt_succ_of_lt hk))
    obtain ⟨a,v⟩ := body n (Nat.lt_succ_self _) _ w.resume
    let f := Function.update d n a
    have h : ∀ j < n, f j = d j := fun _ hj => Function.update_of_ne hj.ne ..
    refine ⟨f,?_⟩
    have eq : log next events i f (n+1) =
        log next events i f n ++ events n (pos next i f n) (f n) := by
      simp [log,List.range_succ]
    rw [eq,pos,log_congr h,congr h,show f n = a from Function.update_self ..]
    exact w.join v

end Lachesis.Dispatch.Send.Loop
#print axioms Lachesis.Dispatch.Send.Loop.run
