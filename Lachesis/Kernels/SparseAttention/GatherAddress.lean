import Kernels.SparseAttention.GatherCredit

/-! # Cache policies and one-rank cluster addressing -/

namespace Lachesis.SparseAttention
open Front Flow

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pc n m : Nat} {b : Regs} {q : Tree}

theorem policy (h : Setup k d) {a : Src Nat} {x : Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.policy a))
    (ha : opd 0 b a = some x) (hv : cachePolicies.contains (x % 2^64) = true)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b q := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u v) :
      Instr.step (env k d t) s u v (.policy a) = some (⟨[],[]⟩,s.adv) := by
    have ok : (env k d t).policy (x % 2^64) = true := by
      change (cachePolicies.contains _ || k.policy _) = true
      rw [hv]; rfl
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,Option.bind_eq_bind,Option.bind_some,ok]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,huv⟩
  rw [step s hs] at huv
  cases huv
  exact ⟨rfl,b,hs.next,cont⟩

theorem mapa (h : Setup k d) {x r : Nat} {a u : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.mapa r a u))
    (ha : opd 0 b a = some x) (hu : opd 0 b u = some 0) (hx : x < 2 ^ 24)
    (cont : Walk (env k d t) n (pc+1) m ((r,x)::b) q) :
    Walk (env k d t) (n+1) pc m b q := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (v w) :
      Instr.step (env k d t) s v w (.mapa r a u) = some (⟨[],[]⟩,(s.set r x).adv) := by
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,hs.kn.opd (h.ofText t) hu,
      h.mapa t hx,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,huv⟩
  rw [step s hs] at huv
  cases huv
  exact ⟨rfl,_,(hs.set _ _).next,cont⟩

end Walk
end Lachesis.SparseAttention
