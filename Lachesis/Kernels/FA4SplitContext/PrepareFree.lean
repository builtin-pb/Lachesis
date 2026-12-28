import Kernels.FA4SplitContext.PrepareLaunch

/-! # Address independence of the scheduler after the arguments

For the proof that the two prefix words really come from the host,
follow even a lane which received arbitrary data, or suffered a
failed shuffle. This weaker script forgets payloads but keeps every
address. Keeping the meeting ordinal suffices for the second barrier. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {pc m n : Nat} {b : Regs}
  {es tail : List (Entry L)}

def unknown (pc : Nat) (bytes : List L) : Entry L where
  pc := pc
  shape := (read pc bytes 0).shape

theorem anyRead (text : OfText env scheduler.line 117 0)
    {sp : Win} {addr : Src Reg} {x a : Nat} {bytes : List L}
    (hp : Nat.blt pc 117 = true) (hc : scheduler.line pc = (none,.ld .weak sp 4 [x] addr))
    (address : opd 0 b addr = some a) (mem : env.bytes sp 4 4 a = some bytes)
    (next : ∀ v, Walk env n (pc+1) m ((x,v)::b) tail) :
    Walk env (n+1) pc m b (unknown pc bytes :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step env s u d (.ld .weak sp 4 [x] addr) =
        some (⟨[[.acc ⟨bytes,.read .weak .ret (u.own 0)⟩]],[]⟩,(s.set x ((u.own 0).loaded 4 (d.num 0))).adv) := by
    simp only [Instr.step,loadStep,hs.kn.opd text address,List.length_singleton,Env.elems_one,
      mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨_,rfl⟩,fun _ => ⟨_,_,(hs.set x _).next,next _⟩⟩

inductive Wider : List (Entry L) → List (Entry L) → Prop where
  | nil : Wider [] []
  | cons {x y : Entry L} {es ys} (count : x.meets = y.meets)
      (weaken : ∀ m r, x.shape m r → y.shape m r ∧ (x.reply r ↔ y.reply r))
      (rest : Wider es ys) : Wider (x::es) (y::ys)

theorem Wider.refl (es : List (Entry L)) : Wider es es := by
  induction es with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl (fun _ _ h => ⟨h,Iff.rfl⟩) ih

private theorem Wider.sim {s : State} (h : Wider es tail)
    (sim : Sim env (fun _ _ => True) (script env) n s es) :
    Sim env (fun _ _ => True) (script env) n s tail := by
  induction n generalizing s es tail with
  | zero => contradiction
  | succ n ih =>
    rcases sim with ⟨⟨rfl,ex⟩,stuck⟩|⟨_,skip,_⟩|⟨can,did⟩
    · cases h; exact .inl ⟨⟨rfl,ex⟩,stuck⟩
    · exact False.elim skip
    refine .inr (.inr ⟨can,fun r z step ok => ?_⟩)
    rcases did r z step ok with ⟨_|x,rest,hd,next⟩|⟨_,x,rest,rfl,_,shape,no⟩
    · obtain ⟨rfl,rfl,mt⟩ := hd
      exact .inl ⟨none,tail,⟨rfl,rfl,mt⟩,ih h next⟩
    · obtain ⟨rfl,shape,yes,mt⟩ := hd
      cases h with
      | @cons _ y _ ys count weaken rest =>
        obtain ⟨shape,eq⟩ := weaken _ _ shape
        exact .inl ⟨some y,ys,⟨rfl,shape,eq.mp yes,by rwa [←count]⟩,ih rest next⟩
    · cases h with
      | @cons _ y _ ys count weaken _ =>
        obtain ⟨shape,eq⟩ := weaken _ _ shape
        exact .inr ⟨some y,y,ys,rfl,rfl,shape,mt eq.mpr no⟩

theorem Wider.walk (h : Wider es tail) (w : Walk env n pc m b es) :
    Walk env n pc m b tail := fun s hs => h.sim (w s hs)

def sending (e : Env Reg L) (pc : Nat) : Entry L where
  pc := pc
  shape m r := ∃ v, (offered e pc v (fun _ => 0)).shape m r
  meets := 1

private theorem past_regs {s : State} (hs : Knows s b) (x p : Nat) (d : Pick)
    {i : Instr Reg} (ds : i.dsts = [x,p]) :
    Knows (s.past env i d) ((p,d.num ([x,p].idxOf p))::(x,d.num ([x,p].idxOf x))::b) := by
  intro y r hr
  have held := (hs.add x (d.num ([x,p].idxOf x))).add p (d.num ([x,p].idxOf p)) hr
  simp only [TState.past,ds,List.mem_cons,List.not_mem_nil,or_false,TState.set] at *
  by_cases hp : y = p
  · subst y; simpa using held
  by_cases hx : y = x
  · subst y; simpa [hp] using held
  simpa [hp,hx] using held

set_option maxHeartbeats 1100000 in
theorem anySend (text : OfText env scheduler.line 117 0)
    {mode : ShflMode} {x p k val : Nat} {src : Src Reg}
    (hp : Nat.blt pc 117 = true)
    (hc : scheduler.line pc = (none,.shfl mode x p src (.imm k) (.imm 31) (.imm full)))
    (operand : opd 0 b src = some val)
    (next : ∀ v w, Walk env n (pc+1) (m+1) ((p,w)::(x,v)::b) tail) :
    Walk env (n+1) pc m b (sending env pc :: tail) := by
  let i : Instr Reg := .shfl mode x p src (.imm k) (.imm 31) (.imm full)
  let idx : Fin 32 := ⟨(shflSrc mode env.lane k 31).1 % 32,Nat.mod_lt _ (by decide)⟩
  let f := if (shflSrc mode env.lane k 31).2 then 1 else 0
  let after := fun (s : State) (u : Told) => (u.ins idx).map fun o => (s.set x o.arg).set p f
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step env s u d i = meetStep env s i (val % 2^32) false u d [] (after s u) := by
    change ((s.val env src).bind fun _ => _) = _
    rw [hs.kn.opd text operand]
    rfl
  refine act text hp hc (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  constructor
  · refine ⟨val % 2^32,s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases e : MeetOk s u.ins
    · exact .inr (.inr ⟨rfl,rfl⟩)
    cases hu : after s u
    · refine .inr (.inl ⟨rfl,idx,?_⟩)
      cases hx : u.ins idx
      · rfl
      simp [after,hx] at hu
    · exact .inl rfl
  intro _
  rw [← h.2]
  have fallback := past_regs (env:=env) (i:=i) hs.kn x p d rfl
  cases e : MeetOk s u.ins
  · exact ⟨_,_,⟨hs.next.pc,congrArg (· + 1) hs.mt,fallback,trivial⟩,next _ _⟩
  unfold after
  cases he : u.ins idx
  · exact ⟨_,_,⟨hs.next.pc,congrArg (· + 1) hs.mt,fallback,trivial⟩,next _ _⟩
  next y => exact ⟨_,_,⟨hs.next.pc,congrArg (· + 1) hs.mt,((hs.set x y.arg).set p f).kn,trivial⟩,next _ _⟩

end Lachesis.FA4SplitContext.Prepare
