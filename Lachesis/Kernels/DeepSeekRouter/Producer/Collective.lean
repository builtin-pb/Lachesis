import Kernels.DeepSeekRouter.Producer.Meet
import Proofs.Kit.Launch

/-! # The full-mask instructions

Each record includes the actual offered word and the incoming table.
The first shuffle copies the group number from lane zero. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {t : S.Thread} {T : LaneTrack (S := S) t}
    {i j pc m : Nat} {b : Regs} {rs : Acts} {x y v : Nat} {a : Src Reg}

def warp (g : Gate) (t : S.Thread) (m pc x : Nat) (u : Told) : Record :=
  meeting (S := S) t m (pos g pc) x u []

theorem W.shuffle (p : W T g i j pc m b rs) {md : ShflMode} {n : Nat}
    (_hc : fp32.line pc = (none,.shfl md x y a (.imm n) (.imm 31) (.imm full)))
    (hs : Site pc fun f => (none,.shfl md (reg f x) (reg f y) (src f a)
      (.imm n) (.imm 31) (.imm full)))
    (hv : opd 0 b a = some v) (q : Fin 32)
    (hq : shflSrc md (S.prog.env t).lane n 31 = (q.val,true)) :
    ∃ u o, u.ins q = some o ∧
      Allow (S := S) t (warp (S := S) g t m pc (v%2^32) u) ∧
      W T g i (j+1) (pc+1) (m+1) ((y,1)::(x,o.arg)::b)
        (rs ++ [(j,warp (S := S) g t m pc (v%2^32) u)]) := by
  let post (u : Told) := (u.ins q).map fun o =>
    ((T.state j).set (reg g x) o.arg).set (reg g y) 1
  let op : Instr Reg := .shfl md (reg g x) (reg g y) (src g a)
    (.imm n) (.imm 31) (.imm full)
  have step (u c) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op (v%2^32) false u c [] (post u) true := by
    have hh := p.run.here.kn.opd p.text ((bank_opd g b a).trans hv)
    have hq' : (⟨q.val % 32,Nat.mod_lt _ (by decide)⟩ : Fin 32) = q :=
      Fin.ext (Nat.mod_eq_of_lt q.isLt)
    simp only [op,Instr.step,hh,show ∀ w, (T.state j).val (S.prog.env t) (.imm w) =
        some w from fun _ => rfl,
      Option.bind_eq_bind,Option.bind_some,hq,hq']
    rfl
  obtain ⟨u,w,hw,ha,hp,hz⟩ := p.meet (hs.bound g) (hs.real g) (v%2^32) post
    (fun _ => []) (fun _ => true) rfl step rfl rfl rfl
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hw
  refine ⟨u,o,ho,ha,p.text,hp,?_⟩
  rw [hz,hs.next]
  exact ⟨p.run.here.next.pc,congrArg (·+1) p.run.here.mt,
    ((p.run.here.set _ _).set _ _).kn,trivial⟩

theorem W.copyGroup (p : W T g i j 7 0 b rs)
    (hv : b.lookup 10 = some (group t)) (ht : tid t < 256) :
    ∃ u : Told, (∃ o, u.ins 0 = some o ∧ o.arg = group t) ∧ W T g i (j+1) 8 1 ((12,1)::(11,group t)::b)
      (rs ++ [(j,warp (S := S) g t 0 7 (group t) u)]) := by
  have hq : shflSrc .idx (S.prog.env t).lane 0 31 = (0,true) := by
    simp [shflSrc]
  obtain ⟨u,o,ho,ha,h⟩ := p.shuffle rfl site_ok hv 0 hq
  obtain ⟨z,hz,harg⟩ := ha.group _ _ _ _ (by
    unfold warp meeting Dispatch.rendezvous
    rfl)
  have eq : o = z := Option.some.inj (ho.symm.trans hz)
  subst z
  have hw : group t < 2^32 := by unfold group; omega
  rw [Nat.mod_eq_of_lt hw,show o.arg = group t from harg] at h
  exact ⟨u,⟨o,ho,harg⟩,h⟩

theorem W.redux (p : W T g i j pc m b rs)
    (_hc : fp32.line pc = (none,.redux (.max 32 false) 0 x a (.imm full)))
    (hs : Site pc fun f => (none,.redux (.max 32 false) 0 (reg f x) (src f a) (.imm full)))
    (hv : opd 0 b a = some v) :
    ∃ u, W T g i (j+1) (pc+1) (m+1) ((x,reduxOf (.max 32 false) 0 u.ins)::b)
      (rs ++ [(j,warp (S := S) g t m pc (v%2^32) u)]) := by
  let post (u : Told) := some ((T.state j).set (reg g x) (reduxOf (.max 32 false) 0 u.ins))
  let op : Instr Reg := .redux (.max 32 false) 0 (reg g x) (src g a) (.imm full)
  have step (u c) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op (v%2^32) false u c [] (post u) true := by
    unfold op
    rw [Instr.step,p.run.here.kn.opd p.text ((bank_opd g b a).trans hv)]
    rfl
  obtain ⟨u,w,hw,_,hp,hz⟩ := p.meet (hs.bound g) (hs.real g) (v%2^32) post
    (fun _ => []) (fun _ => true) rfl step rfl rfl rfl
  have h := Option.some.inj hw
  subst w
  refine ⟨u,p.text,hp,?_⟩
  rw [hz,hs.next]
  exact ⟨p.run.here.next.pc,congrArg (·+1) p.run.here.mt,(p.run.here.set _ _).kn,trivial⟩

def leader (t : S.Thread) : Fin 32 :=
  Fin.ofNat 32 (S.launches[t.1].ℓ.leader (row t) (group t) full)

theorem elected {A B : Launched} (H : History g S A B) (ht : t.1.val = 0) :
    (S.prog.env t).elected full = some (leader t) := by
  have h : tid t / 32 * 32 + 32 ≤ S.launches[t.1].ℓ.nthreads := by
    have := (limits H ht).2
    rw [KLaunch.nthreads,(shape H ht).2.2]
    change _ ≤ 256
    omega
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> exact KLaunch.env_elected _ S.launches[κ].d _ h

theorem lane_eq (t : S.Thread) : (S.prog.env t).lane.val = lane t := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem W.elect {A B : Launched} (p : W T g i j pc m b rs)
    (H : History g S A B) (ht : t.1.val = 0)
    (_hc : fp32.line pc = (none,.elect x y a))
    (hs : Site pc fun f => (none,.elect (reg f x) (reg f y) (src f a)))
    (hv : opd 0 b a = some full) :
    ∃ u, W T g i (j+1) (pc+1) (m+1)
      ((y,if (leader t).val = lane t then 1 else 0)::(x,(leader t).val)::b)
      (rs ++ [(j,warp (S := S) g t m pc 0 u)]) := by
  let post := some (((T.state j).set (reg g x) (leader t).val).set (reg g y)
    (if (leader t).val = lane t then 1 else 0))
  let op : Instr Reg := .elect (reg g x) (reg g y) (src g a)
  have hr := p.run.here.kn.opd p.text ((bank_opd g b a).trans hv)
  have step (u c) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op 0 false u c [] post true := by
    simp only [op,Instr.step,hr,Option.bind_eq_bind,Option.bind_some,
      show full % 2^32 = full from rfl,elected H ht,Fin.ext_iff,lane_eq]
    rfl
  have mask : (op.mask.bind ((T.state j).val (S.prog.env t))) = some full := hr
  obtain ⟨u,w,hw,_,hp,hz⟩ := p.meet (hs.bound g) (hs.real g) 0 (fun _ => post)
    (fun _ => []) (fun _ => true) mask step rfl rfl rfl
  have h := Option.some.inj hw
  subst w
  refine ⟨u,p.text,hp,?_⟩
  rw [hz,hs.next]
  exact ⟨p.run.here.next.pc,congrArg (·+1) p.run.here.mt,
    ((p.run.here.set _ _).set _ _).kn,trivial⟩

theorem W.sync (p : W T g i j pc m b rs) (hm : m ≠ 0)
    (hs : Site pc fun _ => (none,.bar (.imm 0) (.imm 0) .sync)) :
    ∃ u, W T g i (j+1) (pc+1) (m+1) b
      (rs ++ [(j,Dispatch.barrier (S := S) t m (pos g pc) u)]) := by
  let env := S.prog.env t
  let rest (u : Told) := barEvs (env.bar 0) (0,none) 0 env.ctaSize (weight env) true
    (u.own 2) (u.own 3)
  obtain ⟨u,w,hw,_,hp,hz⟩ := p.meet (hs.bound g) (hs.real g) 0 (fun _ => some (T.state j))
    rest (fun u => ArgOk 0 u.ins) rfl (fun _ _ => rfl) rfl
    (by unfold dummy; rw [ite_eq_right hm]; exact Dispatch.arg_offer _ _) rfl
  have h := Option.some.inj hw
  subst w
  refine ⟨u,p.text,hp,?_⟩
  rw [hz,hs.next]
  exact ⟨p.run.here.next.pc,congrArg (·+1) p.run.here.mt,p.run.here.kn,trivial⟩

end Lachesis.Router.Producer
