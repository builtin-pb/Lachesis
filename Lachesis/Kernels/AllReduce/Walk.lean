import Kernels.AllReduce.Track
import Proofs.Kit.AluTotal

/-! # A path through the text

Keep the instruction numbers of the records with events. A path composes across a branch, a complete iteration of a loop, or a whole subcomputation. The only other instructions it can have skipped in its list are silent. -/

namespace Lachesis.AllReduce
open Front Flow

variable {L : Type} {e : Env Reg L} {good : StepOut L → Prop}

namespace Track

inductive Path (T : Track e good) (i : Nat) : Nat → List (Nat × StepOut L) → Prop
  | nil : Path T i i []
  | silent {j rs} (p : Path T i j rs) (live : ¬Exited e (T.state j))
      (eq : T.recd j = ⟨[],[]⟩) : Path T i (j+1) rs
  | act {j rs r} (p : Path T i j rs) (live : ¬Exited e (T.state j))
      (eq : T.recd j = r) : Path T i (j+1) (rs ++ [(j,r)])

variable {T : Track e good} {i j k : Nat} {rs us : List (Nat × StepOut L)}

namespace Path

theorem le (p : T.Path i j rs) : i ≤ j := by induction p <;> omega

theorem append (p : T.Path i j rs) (q : T.Path j k us) : T.Path i k (rs ++ us) := by
  induction q with
  | nil => rwa [List.append_nil]
  | silent _ hn eq ih => exact ih.silent hn eq
  | act _ hn eq ih => rw [← List.append_assoc]; exact ih.act hn eq

theorem at_step (p : T.Path i j rs) (lo : i ≤ k) (hi : k < j) :
    ¬Exited e (T.state k) ∧ (T.recd k = ⟨[],[]⟩ ∨ (k,T.recd k) ∈ rs) := by
  induction p with
  | nil => omega
  | @silent a _ _ hn eq ih =>
    obtain lt|rfl := (Nat.le_of_lt_succ hi).lt_or_eq
    · exact ih lt
    · exact ⟨hn,.inl eq⟩
  | @act a _ r _ hn eq ih =>
    obtain lt|rfl := (Nat.le_of_lt_succ hi).lt_or_eq
    · exact (ih lt).imp_right (Or.imp_right (List.mem_append_left _))
    · exact ⟨hn,.inr (List.mem_append_right _ (by rw [eq]; exact List.mem_singleton_self _))⟩

theorem record (p : T.Path i j rs) {r} (h : (k,r) ∈ rs) : i ≤ k ∧ k < j ∧ T.recd k = r := by
  induction p with
  | nil => simp at h
  | silent _ _ _ ih =>
    obtain ⟨lo,hi,eq⟩ := ih h
    exact ⟨lo,by omega,eq⟩
  | act p _ eq ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨lo,hi,eq⟩ := ih h
      exact ⟨lo,by omega,eq⟩
    · cases List.mem_singleton.mp h
      exact ⟨p.le,Nat.lt_succ_self _,eq⟩

end Path

/-- Entry state of a segment, or a point reached from it. -/
structure Walk (T : Track e good) (i j pc m : Nat) (b : Regs) (rs : List (Nat × StepOut L)) : Prop where
  path : T.Path i j rs
  here : At (fun _ => True) (T.state j) pc m b

namespace Walk
variable {pc m pc' m' : Nat} {b b' : Regs} {line : Nat → Flow.Line} {N : Nat}
    {a : Src Reg} {x y v w : Nat} {o : AluOp} {as : List (Src Reg)} {ns : List Nat}
    (p : T.Walk i j pc m b rs)

theorem beginAt (h : At (fun _ => True) (T.state j) pc m b) : T.Walk j j pc m b [] :=
  ⟨.nil,h⟩

theorem resume (p : T.Walk i j pc m b rs) : T.Walk j j pc m b [] := beginAt p.here

theorem join (p : T.Walk i j pc m b rs) (q : T.Walk j k pc' m' b' us) :
    T.Walk i k pc' m' b' (rs ++ us) := ⟨p.path.append q.path,q.here⟩

include p

theorem keep (b' : Regs) (hk : Keeps b b') : T.Walk i j pc m b' rs :=
  ⟨p.path,p.here.pc,p.here.mt,fun _ _ hv => p.here.kn (hk.lookup hv),trivial⟩

theorem live (h : OfText e line N 0) (hp : Nat.blt pc N = true) :
    ¬Exited e (T.state j) := by
  have l := p.here.fetch h hp (Eq.refl _)
  exact fun he => by cases l.symm.trans he

theorem any (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.alu o x as)) (hv : vals 0 b as = some ns)
    (hl : as.length = o.arity) (he : ∃ a, o.gives ns a) :
    ∃ u, o.gives ns u ∧ T.Walk i (j+1) (pc+1) m ((x,u)::b) rs := by
  have ht := T.took (p.here.fetch h hp hc) (alu_can h p.here hv hl he.choose_spec)
  obtain ⟨eq,u,hu,hz⟩ := alu_did h p.here hv hl ht
  exact ⟨u,hu,p.path.silent (p.live h hp) eq,hz⟩

theorem float (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.alu o x as)) (hv : vals 0 b as = some ns)
    (hl : as.length = o.arity) (hf : o.supports AluOp.bounded) :
    ∃ u, o.gives ns u ∧ T.Walk i (j+1) (pc+1) m ((x,u)::b) rs :=
  p.any h hp hc hv hl (o.exists_result hf _)

theorem alu (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.alu o x as)) (hv : vals 0 b as = some ns)
    (hl : as.length = o.arity) (hu : o.unspec ns = none) (hw : o.apply ns = w) :
    T.Walk i (j+1) (pc+1) m ((x,w)::b) rs := by
  obtain ⟨u,hg,q⟩ := p.any h hp hc hv hl ⟨w,(gives_apply hu).mpr hw.symm⟩
  rwa [← hw, ← (gives_apply hu).mp hg]

theorem unpack {d : Nat} (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.unpack d [x,y] a)) (ha : opd 0 b a = some v) :
    T.Walk i (j+1) (pc+1) m ((y,bits v (1*d) d)::(x,bits v (0*d) d)::b) rs := by
  have read := p.here.kn.opd h ha
  have can : Can e (T.state j) (.unpack d [x,y] a) :=
    ⟨.all,.all,⟨[],[]⟩,(((T.state j).set x (bits v (0*d) d)).set y (bits v (1*d) d)).adv,
      by rw [Instr.step,read]; rfl⟩
  obtain ⟨_,_,eq⟩ := T.took (p.here.fetch h hp hc) can
  rw [Instr.step,read] at eq
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨p.path.silent (p.live h hp) hr.symm,?_⟩
  rw [← hz]
  exact ((p.here.set _ _).set _ _).next

theorem branch (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (some (x,true),.bra k)) (hx : b.lookup x = some w) :
    T.Walk i (j+1) (if w = 0 then pc+1 else k) m b rs := by
  have l := p.here.fetch h hp hc
  by_cases hw : w = 0
  · obtain ⟨can,after⟩ := Flow.skip l (by rw [p.here.guard hx,hw]; rfl)
    obtain ⟨hr,hz⟩ := after _ _ (T.valid ⟨_,_,can⟩)
    refine ⟨p.path.silent (p.live h hp) hr,?_⟩
    rw [ite_eq_left hw,hz]
    exact p.here.next
  · have on_ : Guard.eval e (T.state j) (some (x,true)) = some true := by
      rw [p.here.guard hx]; simp [hw]
    have can : Can e (T.state j) (.bra k) := ⟨.all,.all,_,_,rfl⟩
    obtain ⟨_,_,hs⟩ := Flow.took l on_ (T.valid (can.valid l on_))
    have eq : some ((⟨[],[]⟩ : StepOut L), {(T.state j) with pc := k}) = _ := hs
    obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
    refine ⟨p.path.silent (p.live h hp) hr.symm,?_⟩
    rw [ite_eq_right hw,← hz]
    exact ⟨rfl,p.here.mt,p.here.kn,trivial⟩

theorem jump (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.bra k)) : T.Walk i (j+1) k m b rs := by
  have can : Can e (T.state j) (.bra k) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,hs⟩ := T.took (p.here.fetch h hp hc) can
  have eq : some ((⟨[],[]⟩ : StepOut L), {(T.state j) with pc := k}) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨p.path.silent (p.live h hp) hr.symm,?_⟩
  rw [← hz]
  exact ⟨rfl,p.here.mt,p.here.kn,trivial⟩

end Walk
end Track
end Lachesis.AllReduce
