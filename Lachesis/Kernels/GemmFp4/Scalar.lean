import Kernels.GemmFp4.Read
import Kernels.GemmFp4.Space

/-! # The scalar loads after the arguments

The address returned by the allocation has one word in each block's shared array.
Which write feeds that word is independent of whether the load can issue. -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State Took)
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

variable {ℓ : KLaunch} {t : Thread ℓ} {s : State}

theorem call_facts {win : Bool} {n : Nat} {c : Slot}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    {rs : List (StepOut Loc)} {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (mem : c ∈ tape t win) (at_ : c.At ((ℓ.prog text.program).env t) (x.st n))
    {i} (eq : c.call (x.st n) = some i) :
    callAt t c.spot (data (x.st n)) = i ∧
    ∀ r, rs[n]? = some r → Took ((ℓ.prog text.program).env t) (x.st n) i r (x.st (n+1)) := by
  obtain ⟨_,op,hm⟩ := Option.bind_eq_some_iff.mp eq
  refine ⟨Option.some.inj (((tape_call h a mem).resolve_left (by simp [op]) (x.st n)).symm.trans eq),?_⟩
  intro r read
  have hit := at_.2
  simp only [op] at hit
  obtain ⟨_,_,_,e,iff⟩ := hit
  obtain rfl := Option.some.inj (hm.symm.trans e)
  exact (iff _ _).mp (x.step read)

private theorem alpha_bytes (h : Contract ℓ text.program) :
    (((ℓ.prog text.program).env t).bytes (.sp .global) 4 4 (alpha ℓ)).isSome := by
  have mem (j : Nat) (lt : j < 4) : (ℓ.allocLoc 1 (alpha ℓ + j)).isSome :=
    h.inputs (alpha ℓ,4) (by simp [loaded]) j lt
  have aligned : (ℓ.allocLoc 4 (alpha ℓ)).isSome := by
    have m := mem 0 (by decide)
    rw [Nat.add_zero,KLaunch.allocLoc,ite_eq_left (Nat.mod_one _)] at m
    rwa [KLaunch.allocLoc,ite_eq_left h.aligned.2.2]
  have locate {k n : Nat} (m : (ℓ.allocLoc k n).isSome) :
      (((ℓ.prog text.program).env t).locate (.sp .global) k n).isSome := by
    change (ℓ.locate text.program t.1 t.2 (.sp .global) k n).isSome
    unfold KLaunch.locate
    split <;> exact m
  simp only [Env.bytes,locate aligned,guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  exact mapM_isSome fun j hj => locate (mem j (List.mem_range.mp hj))

/-- All scalar loads besides the arguments, with the site fixing which value is used. -/
private theorem scalar_line (h : Contract ℓ text.program) {p i k n : Nat} {f : Nat → Nat}
    {sp : Win} {ds : List Reg} {addr : Src Reg} {o : Strength Rd}
    (site : call ℓ (rank t) t.2.val (pair t) i k f p = .ld o sp n ds addr) (runtime : sp ≠ .sp .param) :
    ∃ a d, addr = .imm a ∧ ds = [d] ∧ n = 4 ∧
      (((ℓ.prog text.program).env t).bytes sp 4 4 a).isSome ∧
      (Role.param' p = [] ∨ ((p = 367 ∨ p = 650) ∧ Role.param' p = [some (.lit 0)] ∧
        o = .weak ∧ sp = .sp .shared ∧ a = place (rank t) hand)) := by
  suffices cls : sp = .sp .param ∨ ∃ d, n = 4 ∧ ds = [d] ∧
      ((p = 147 ∧ sp = .sp .global ∧ addr = .imm (alpha ℓ)) ∨
       ((p = 367 ∨ p = 650) ∧ sp = .sp .shared ∧ addr = .imm (place (rank t) hand) ∧ o = .weak)) by
    obtain ⟨d,rfl,rfl,H⟩ := cls.resolve_left runtime
    rcases H with ⟨rfl,rfl,rfl⟩ | ⟨pc,rfl,rfl,rfl⟩
    · exact ⟨_,_,rfl,rfl,rfl,alpha_bytes h,.inl rfl⟩
    refine ⟨_,_,rfl,rfl,rfl,?_,.inr ⟨pc,by rcases pc with rfl|rfl <;> rfl,rfl,rfl,rfl⟩⟩
    rw [h.stretch (t := t) (o := hand) (k := 4) (m := 4) .own (by decide) (by decide) (by decide) (by decide)]
    rfl
  clear runtime
  revert site
  by_lines
    intro site
    cases site
  all_goals first
      | exact .inl rfl
      | exact .inr ⟨_,rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
      | exact .inr ⟨_,rfl,rfl,.inr ⟨by decide,rfl,rfl,rfl⟩⟩

/-- The two loads of the address of Tensor Memory must read the base of the 512-column allocation. -/
def Handle (t : Thread ℓ) (rs : List (StepOut Loc)) (n : Nat) (c : Slot) : Prop :=
  (c.spot.pc = 367 ∨ c.spot.pc = 650) →
  ∀ r, rs[n]? = some r → ∀ v, r.own = [[.acc ⟨bytes t.1 hand 4,.read .weak .ret v⟩]] → v = .num 0

theorem scalar_answer {win : Bool} {n : Nat} {c : Slot}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    {rs : List (StepOut Loc)} {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (mem : c ∈ tape t win) (at_ : c.At ((ℓ.prog text.program).env t) (x.st n))
    {o sp k ds src} (op : c.op = some (.ld o sp k ds src)) (runtime : sp ≠ .sp .param)
    (reply : c.reply = Role.param' c.spot.pc) (zero : Handle t rs n c) :
    Answer x n c := by
  intro i eq
  obtain ⟨table,took⟩ := call_facts h a mem at_ eq
  simp only [op,Option.bind_some,made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨addr,_,rfl⟩ := eq
  obtain ⟨u,d,rfl,ds',rfl,room,kind⟩ := scalar_line h table runtime
  rw [ds'] at took ⊢
  obtain ⟨l,here⟩ := Option.isSome_iff_exists.mp room
  have elem : ((ℓ.prog text.program).env t).elems sp 4 1 u = some [l] := by
    rw [Env.elems_one,here]; rfl
  constructor
  · simp only [Took,Instr.step,loadStep,TState.val,Option.bind_eq_bind,Option.bind_some,List.length_singleton,elem,Option.pure_def]
    exact ⟨_,_,.all,.all 0,rfl⟩
  intro r read
  obtain ⟨told,pick,step⟩ := took r read
  obtain ⟨er,ez⟩ := Instr.step_ld step elem
  refine ⟨by rw [er]; rfl,?_⟩
  rw [reply,ez]
  intro b hold
  rcases kind with e | ⟨pc,e,rfl,rfl,rfl⟩
  · rw [e]
    exact hold.set (Flow.fits_unknown _ ((told.own 0).loaded 4 (pick.num 0))) d
  · have addr := h.stretch (t := t) (o := hand) (k := 4) (m := 4) .own
      (by decide) (by decide) (by decide) (by decide)
    obtain rfl := Option.some.inj (here.symm.trans addr)
    have z := zero pc _ read (told.own 0) (by rw [er]; rfl)
    rw [e]
    have val : Flow.Fits c.ρ (some (.lit 0)) ((told.own 0).loaded 4 (pick.num 0)) := by
      rw [z]; exact Flow.fits_term.mpr rfl
    exact hold.set val d


private theorem map_line (h : Contract ℓ text.program) {p i k d : Nat} {f : Nat → Nat}
    {a b : Src Reg}
    (site : call ℓ (rank t) t.2.val (pair t) i k f p = .mapa d a b) :
    ∃ x y, a = .imm x ∧ b = .imm y ∧
      ((ℓ.prog text.program).env t).mapa x y = some (ofInt 32 (x + ((y : Int) - rank t) * PTX.ctaSharedWindow)) := by
  have hr := rank_lt t
  revert site
  by_lines intro site; cases site
  all_goals
    refine ⟨_,_,rfl,rfl,(h.mapa hr (by omega) (by first | decide | (unfold full'; omega))).trans (congrArg some ?_)⟩
    simp only [place,ofInt,full',accEmpty,paired,PTX.ctaSharedWindow]; omega

/-- The shared address seen from the other member of a pair. -/
theorem map_answer {win : Bool} {n : Nat} {c : Slot}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    {rs : List (StepOut Loc)} {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (mem : c ∈ tape t win) (at_ : c.At ((ℓ.prog text.program).env t) (x.st n))
    {d u v} (op : c.op = some (.mapa d u v))
    (reply : c.reply = (role t win).reply c.spot.pc (.mapa d u v)) :
    Answer x n c := by
  intro i eq
  obtain ⟨table,took⟩ := call_facts h a mem at_ eq

  simp only [op,Option.bind_some,made,carry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨p,hp,q,hq,rfl⟩ := eq
  obtain ⟨a,b,rfl,rfl,map⟩ := map_line h table
  constructor
  · simp only [Took,Instr.step,TState.val,map,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    exact ⟨_,_,.all,.all 0,rfl⟩
  intro r read
  obtain ⟨told,pick,step⟩ := took r read
  simp only [Instr.step,TState.val,map,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨rfl,ez⟩ := step
  refine ⟨rfl,?_⟩
  rw [reply,← ez]
  intro bank hold
  have unknown (he : (role t win).reply c.spot.pc (.mapa d u v) = []) :
      Static.Holds c.ρ (write bank [d.eval c.ρ] (replies [d.eval c.ρ] ((role t win).reply c.spot.pc (.mapa d u v))))
        ((x.st n).set (d.eval c.ρ) (ofInt 32 (a + ((b : Int) - rank t) * PTX.ctaSharedWindow))).adv := by
    rw [he]
    exact hold.set (Flow.fits_unknown _ _) _
  unfold Role.reply at unknown ⊢
  split at unknown <;> rename_i eq <;> try cases eq
  · cases hp; cases hq
    exact hold.set (Flow.disp_fits (fun _ => rfl) (Flow.fits_term.mpr rfl) _ _) (d.eval c.ρ)
  · exact unknown rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.scalar_answer
#print axioms Lachesis.GemmFp4.map_answer
