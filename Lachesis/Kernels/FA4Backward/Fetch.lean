import Kernels.FA4Backward.ArgLists

/-! # Stepping over an argument list

A plan may ignore loads of the fixed arguments. If any answer differs
from the host field, the simulation stops there. The execution supplies
the answer using History.arg, independently of later steps of the run. -/

namespace Lachesis.Backward.Fields
open Front Flow History Setup

variable {S : Launches} {t : S.Thread}

def read (t : S.Thread) (v : Var) (o w : Nat) (val : Val) : Ev Place :=
  .acc ⟨paramBytes t.1.val v o w, .read .weak .ret val⟩

def Fetch (t : S.Thread) (r : Record) : Prop :=
  r.unit = [] ∧ ∃ st, r.own = [st] ∧ ∀ e ∈ st,
    ∃ v ∈ (job t).d.params, ∃ o w val, e = read t v o w val

def Heard (t : S.Thread) (r : Record) : Prop :=
  ∀ j v, (job t).d.params[j]? = some v → ∀ o w val, read t v o w val ∈ r.own.flatten →
    ∀ f, val.loaded w f = ((job t).ℓ.arg j).field o w

theorem heard (H : History S) (D : Setup S) {i : Nat} {r : Record}
    (hr : (H.runs t)[i]? = some r)
    (done : ∀ {k j e}, ownAt H.runs t i k j = some e → ∃ a, H.X.ev a = .own t (t,i) k e) :
    Heard t r := by
  intro j v hj o w val hv f
  obtain ⟨st,hs,h⟩ := List.mem_flatten.mp hv
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp h
  have place : ownAt H.runs t i k p = some (read t v o w val) := by
    rw [ownAt,hr,Option.bind_some,hk,Option.bind_some,hp]
  obtain ⟨a,ha⟩ := done place
  exact H.arg D hj ha f

variable {Q T : Type} {P : Plan Place Q T}

/-- Both answers of a vector load are in one stage. -/
structure Accepts (t : S.Thread) (P : Plan Place Q T) : Prop where
  did : ∀ m q r, Fetch t r → Heard t r → P.does m q r P.idle m q
  bad : ∀ m q r, Fetch t r → ¬Heard t r → P.stops m q r P.idle

variable {N W n pc m : Nat} {b : Regs} {q : Q}
  {line : Nat → Flow.Line} {K : State → Prop} {Ok : State → Record → Prop}

private theorem act (tx : OfText (S.prog.env t) line N W) (h : Accepts t P)
    {ins : Instr Reg} (hp : pc < N) (hc : line pc = (none,ins))
    (can : ∀ s, At K s pc m b → Can (S.prog.env t) s ins)
    (did : ∀ s r z, At K s pc m b → Took (S.prog.env t) s ins r z →
      Fetch t r ∧ (Heard t r → ∃ b', At K z (pc+1) m b' ∧ Go (S.prog.env t) Ok P K n (pc+1) m b' q)) :
    Go (S.prog.env t) Ok P K (n+1) pc m b q := by
  refine .step tx (Nat.ble_eq_true_of_le hp) hc can fun s r z hs ht _ => ?_
  obtain ⟨fetch,next⟩ := did s r z hs ht
  by_cases yes : Heard t r
  · obtain ⟨b',hz,cont⟩ := next yes
    rw [hz.mt]
    exact .inl ⟨P.idle,q,pc+1,b',K,h.did m q r fetch yes,hz,cont⟩
  exact .inr ⟨P.idle,h.bad m q r fetch yes⟩

theorem one (tx : OfText (S.prog.env t) line N W) (h : Accepts t P)
    {p : Load} (hp : pc < N) (hc : line pc = p.line) (ok : p.matchesAt (job t).d)
    (cont : Go (S.prog.env t) Ok P K n (pc+1) m (p.write (job t).ℓ b) q) :
    Go (S.prog.env t) Ok P K (n+1) pc m b q := by
  obtain ⟨v,hv,elem⟩ := elements ok
  have mem := List.mem_of_getElem? hv
  rcases p with ⟨j,o,w,x,_|y⟩
  · have key (s : State) (a : Told) (u : Pick) :
        Instr.step (S.prog.env t) s a u (.ld .weak (.sp .param) w [x] (.imm (2^18*(j+1)+o))) =
        some (⟨[[read t v o w (a.own 0)]],[]⟩,(s.set x ((a.own 0).loaded w (u.num 0))).adv) := by
      change (S.prog.env t).elems _ w 1 (2^18*(j+1)+o) = some [paramBytes t.1.val v o w] at elem
      simp only [Instr.step,loadStep,TState.val,List.length_singleton,elem,Option.bind_eq_bind,
        Option.bind_some,Option.pure_def]; rfl
    refine act tx h hp hc (fun s _ => ⟨.all,.all,_,_,key s _ _⟩) ?_
    rintro s r z hs ⟨a,u,hr⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((key s a u).symm.trans hr))
    refine ⟨⟨rfl,_,rfl,fun e he => ⟨v,mem,o,w,_,List.mem_singleton.mp he⟩⟩,?_⟩
    intro ans
    have eq := ans j v hv o w (a.own 0) (by simp) (u.num 0)
    rw [eq]
    exact ⟨_,(hs.set _ _).next,cont⟩
  · have key (s : State) (a : Told) (u : Pick) :
        Instr.step (S.prog.env t) s a u (.ld .weak (.sp .param) w [x,y] (.imm (2^18*(j+1)+o))) =
        some (⟨[[read t v o w (a.own 0),read t v (o+w) w (a.own 1)]],[]⟩,
        ((s.set x ((a.own 0).loaded w (u.num 0))).set y ((a.own 1).loaded w (u.num 1))).adv) := by
      change (S.prog.env t).elems _ w 2 (2^18*(j+1)+o) =
        some [paramBytes t.1.val v o w,paramBytes t.1.val v (o+w) w] at elem
      simp only [Instr.step,loadStep,TState.val,show [x,y].length = 2 from rfl,elem,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def]; rfl
    refine act tx h hp hc (fun s _ => ⟨.all,.all,_,_,key s _ _⟩) ?_
    rintro s r z hs ⟨a,u,hr⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((key s a u).symm.trans hr))
    refine ⟨⟨rfl,_,rfl,?_⟩,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with h0 | h1
      · exact ⟨v,mem,o,w,a.own 0,h0⟩
      exact ⟨v,mem,o+w,w,a.own 1,List.mem_singleton.mp h1⟩
    intro ans
    have lo := ans j v hv o w (a.own 0) (by simp) (u.num 0)
    have hi := ans j v hv (o+w) w (a.own 1) (by simp) (u.num 1)
    rw [lo,hi]
    exact ⟨_,((hs.set _ _).set _ _).next,cont⟩

def loaded (k : KLaunch) (ps : List Load) (b : Regs) :=
  ps.foldl (fun r p => p.write k r) b

private theorem atIndex {ps : List Load} {d : KDecoded}
    (ha : checksAt ps d line pc) (j : Nat) (p : Load) (hp : ps[j]? = some p) :
    p.matchesAt d ∧ line (pc+j) = p.line := by
  have hx := List.all_eq_true.mp ha (p,j)
    (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zipIdx,hp]))
  simpa using hx

theorem fetch (tx : OfText (S.prog.env t) line N W) (h : Accepts t P)
    {ps : List Load} (hc : checksAt ps (job t).d line pc) (fit : pc + ps.length ≤ N)
    (cont : Go (S.prog.env t) Ok P K n (pc+ps.length) m (loaded (job t).ℓ ps b) q) :
    Go (S.prog.env t) Ok P K (n+ps.length) pc m b q := by
  have good := atIndex hc
  clear hc
  induction ps generalizing pc b with
  | nil => exact cont
  | cons p ps ih =>
    simp only [List.length_cons,Nat.add_succ] at fit ⊢
    have hg := good 0 p rfl
    refine one tx h (p := p) (by omega) hg.2 hg.1 ?_
    apply ih (by omega)
    · simpa only [List.length_cons, loaded,List.foldl_cons,
        show pc+(ps.length+1) = pc+1+ps.length by omega] using cont
    intro j r hr
    rw [show pc+1+j = pc+(j+1) by omega]
    exact good (j+1) r hr

end Lachesis.Backward.Fields

#print axioms Lachesis.Backward.Fields.heard
#print axioms Lachesis.Backward.Fields.fetch
