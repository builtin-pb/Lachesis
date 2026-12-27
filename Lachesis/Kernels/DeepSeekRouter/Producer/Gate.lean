import Kernels.DeepSeekRouter.Producer.Cuts
import Kernels.DeepSeekRouter.Producer.Approx

/-! # The logit, PCs 99 through the first multiply

The grid wait is after the optional scratch stores. The inputs are
contiguous, with the same logical element index in either format.
Only the BF16 path has the additional widening conversion. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j c : Nat} {rs : Acts}

private def logitRegs (t : S.Thread) (k : KLaunch) (c : Nat) : Regs :=
  (86,slot t)::(84,Arr.logits.addr k)::(14,c)::routeRegs t

private theorem setup (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 99 1 (inputs t (rows a.ℓ) c) rs) :
    W T g i (j+12) 111 1 (logitRegs t a.ℓ c) (rs ++ preGate (S:=S) g a.ℓ t j) := by
  obtain ⟨hr,hi⟩ := limits H ht
  have hn := H.contract.tokens.2
  have p := p.get H ht 0 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.flags.1
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  have step : W T g i (j+4) 103 1 (inputs t (rows a.ℓ) c)
      ((rs ++ [(j,param (S:=S) g t 0 1 1)]) ++ [(j+3,gridWait)]) := by
    have p := p.keep (inputs t (rows a.ℓ) c)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have hs : Site 102 fun _ => (none,.asyncWait .grid) := site_ok
    refine ⟨p.text,?_⟩
    rw [show pos g 103 = pos g 102 + 1 from hs.next g]
    exact p.run.one p.text (hs.bound g) (hs.real g) (fun _ _ => rfl)
  have p := step.get H ht 88 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (rfl : field a.ℓ 88 8 = Arr.logits.addr a.ℓ)
  producer_alu p 1
  have p := p.pin (pointer_ne H .logits)
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 2
  have p := p.pin (w := tid t) (by rw [a_cvt]; omega)
  producer_alu p 1
  have p := p.pin (w := slot t) (by rw [a_add]; unfold slot; omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at p
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem rawLoad {e : Env Reg Location} {good} {U : Track e good}
    {b : Regs} {line : Nat → Flow.Line} {N n pc addr : Nat} {fp : List Location}
    (p : U.Walk i j pc 1 b rs)
    (h : OfText e line N 0)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .global) n [89] (.disp 88 64 0)))
    (ha : opd 0 b (.disp 88 64 0) = some addr)
    (he : e.bytes (.sp .global) n n addr = some fp) :
    ∃ v x, Loaded n v x ∧ U.Walk i (j+1) (pc+1) 1 ((89,x)::b)
      (rs ++ [(j,read fp v)]) := by
  have step (u : Told) (c : Pick) : Instr.step e (U.state j) u c
      (.ld .weak (.sp .global) n [89] (.disp 88 64 0)) =
      some (read fp (u.own 0), ((U.state j).set 89 ((u.own 0).loaded n (c.num 0))).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,he,Option.map_some]
    rfl
  obtain ⟨u,c,hs⟩ := U.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  exact ⟨_,_,Val.loads _ _ (c.num 0),p.path.act (p.live h hp) hr,
    by rw [hz]; exact (p.here.set _ _).next⟩

private theorem logit_addr {width shift ptr idx : Nat}
    (w : 2^Nat.min (shift%2^32) 64 = width)
    (h : ptr + width*idx < 2^64) :
    ofInt 64 ((AluOp.apply (.add 64) [ptr,AluOp.apply (.shl 64) [idx,shift]] : Nat) + (0 : Int)) =
      ptr+width*idx := by
  rw [a_add,a_shl w,Nat.mul_comm idx width,Nat.mod_eq_of_lt (by omega : width*idx < 2^64),
    Nat.mod_eq_of_lt h,disp_zero h]

private theorem load (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 111 1 (logitRegs t a.ℓ c) rs) :
    ∃ v raw x, Loaded g.width v raw ∧ Widen g raw x ∧
      W T g i (j+3+extra g) 114 1 ((89,x)::(14,c)::routeRegs t)
        (rs ++ [(j+2,read (logitBytes (S:=S) g a.ℓ t) v)]) := by
  obtain ⟨hr,hi⟩ := limits H ht
  have hal : g.width ∣ Arr.logits.addr a.ℓ := (H.contract.arrays .logits).2.1
  obtain ⟨mem,hw⟩ := H.array_bytes .logits t (.inr rfl)
    (off:=g.width*slot t) (n:=g.width) (by cases g <;> decide)
    (Nat.mod_eq_zero_of_dvd (dvd_add hal (dvd_mul_right _ _)))
    (by change _ ≤ g.width*(256*rows a.ℓ); rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by unfold slot; omega))
  cases g with
  | fp32 =>
    have q := p.run.alu p.text rfl rfl rfl rfl rfl rfl
    have q := q.alu p.text rfl rfl rfl rfl rfl rfl
    obtain ⟨v,x,hx,q⟩ := rawLoad q p.text rfl rfl
      (congrArg some (logit_addr (shift:=2) rfl hw)) mem
    exact ⟨v,x,x,hx,rfl,p.text,q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  | bf16 =>
    have q := p.run.alu p.text rfl rfl rfl rfl rfl rfl
    have q := q.alu p.text rfl rfl rfl rfl rfl rfl
    obtain ⟨v,x,hx,q⟩ := rawLoad q p.text rfl rfl
      (congrArg some (logit_addr (shift:=1) rfl hw)) mem
    obtain ⟨y,hy,q⟩ := q.float p.text rfl rfl rfl rfl (by decide)
    exact ⟨v,x,y,hx,hy,p.text,q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem gate (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 99 1 (inputs t (rows a.ℓ) c) rs) :
    ∃ v raw x u, Loaded g.width v raw ∧ Widen g raw x ∧ Times x 0x3f000000 u ∧
      W T g i (j+15+extra g+1) 115 1 ((83,u)::(14,c)::routeRegs t)
        ((rs ++ preGate (S:=S) g a.ℓ t j) ++ [(j+14,read (logitBytes (S:=S) g a.ℓ t) v)]) := by
  obtain ⟨v,raw,x,hr,hx,p⟩ := load H ht (setup H ht p)
  obtain ⟨u,hu,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  exact ⟨v,raw,x,u,hr,hx,hu,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Lachesis.Router.Producer
