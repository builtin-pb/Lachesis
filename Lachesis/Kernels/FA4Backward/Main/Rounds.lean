import Kernels.FA4Backward.Main.Begin

/-! # Cluster rounds and the fence that publishes fresh barriers

Each cluster rendezvous advances the counter twice. Keep the actual
word and told value at each half for ordering and wait discharge. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {n pc m k : Nat}
    {b : Regs} {f : List Act} {done : List Record → Prop} {log : List Record}

def send (t : S.Thread) (k : Nat) (o : Wr) (u : Told) : List (List (Ev Place)) :=
  [[.acc ⟨[(S.prog.env t).round k], .rmw (.strong (.relaxed,o) .cluster)
    .rendezvousArrive none (u.own 2)⟩]]

def recv (t : S.Thread) (k : Nat) (u : Told) : List (List (Ev Place)) :=
  [[.acc ⟨[(S.prog.env t).round k], .read (.strong .acquire .cluster)
    (.wait (.reached (S.prog.env t).cluSize)) (u.own 2)⟩]]

theorem clusterArrive (h : Active D t) {o : Wr}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.cluArrive o))
    (cont : ∀ u, (script t done).Walk t (round (2*k+1)) n (pc+1) (m+1) b f
      (sync t m pc 0 false u (send t k o u) :: log)) :
    (script t done).Walk t (round (2*k)) (n+1) pc m b (together t pc false (send t k o)::f) log := by
  refine collective (K':=round (2*k+1)) h hp hc rfl false (send t k o)
    (fun _ => simple_access) ?_ cont
  intro s hs
  have step : s.clu = 2*k := hs.rest
  refine ⟨{s with clu := s.clu+1},⟨hs.next.pc,hs.mt,hs.kn,congrArg (·+1) step⟩,?_⟩
  intro u v
  simp only [Instr.step,step,show 2*k % 2 = 0 by omega,guard,↓reduceIte,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some,show 2*k/2 = k by omega,send]

theorem clusterWait (h : Active D t)
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.cluWait))
    (cont : ∀ u, (script t done).Walk t (round (2*(k+1))) n (pc+1) (m+1) b f
      (sync t m pc 0 false u (recv t k u) :: log)) :
    (script t done).Walk t (round (2*k+1)) (n+1) pc m b (together t pc false (recv t k)::f) log := by
  refine collective (K':=round (2*(k+1))) h hp hc rfl false (recv t k)
    (fun _ => simple_access) ?_ cont
  intro s hs
  have step : s.clu = 2*k+1 := hs.rest
  refine ⟨{s with clu := s.clu+1},⟨hs.next.pc,hs.mt,hs.kn,?_⟩,?_⟩
  · change s.clu+1 = 2*(k+1)
    omega
  intro u v
  simp only [Instr.step,step,show (2*k+1) % 2 = 1 by omega,guard,↓reduceIte,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some,show (2*k+1)/2 = k by omega,recv]

def initFence : Record := ⟨[[.fence (.restricted .mbarInit)]],[]⟩

def fixed (r : Record) : Act := .localStep (· = r)

theorem fixed_step (h : Active D t) {i : Instr Reg} {r : Record} {K : State → Prop}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,i))
    (eq : ∀ s, At K s pc m b → ∀ u v, Instr.step (S.prog.env t) s u v i = some (r,s.adv))
    (clean : Simple r.own)
    (cont : (script t done).Walk t K n (pc+1) m b f (r::log)) :
    (script t done).Walk t K (n+1) pc m b (fixed r::f) log := by
  refine Script.simple h.text hp hc eq rfl ⟨rfl,?_⟩ ?_ cont
  · intro l o ins met
    obtain ⟨st,hs,he⟩ := met.mem
    exact clean.2 st hs l o ins he
  cases hf : r.fails with
  | false => rfl
  | true =>
    obtain ⟨st,hs,he⟩ := StepOut.fails_iff.mp hf
    exact (clean.1 st hs he).elim

theorem publish (h : Active D t) {K : State → Prop}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.fence (.restricted .mbarInit)))
    (cont : (script t done).Walk t K n (pc+1) m b f (initFence::log)) :
    (script t done).Walk t K (n+1) pc m b (fixed initFence::f) log :=
  fixed_step h hp hc (fun _ _ _ _ => rfl) (by simp [Simple,initFence]) cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.clusterWait
