import Kernels.SparseAttention.GlobalTrack
import Kernels.SparseAttention.CancelResult
import Kernels.SparseAttention.Entrance
import Kernels.SparseAttention.Parameters

/-! # Address operands derived from returned bytes

No assumptions on the inputs at global addresses. A row change needs
a scheduler reply, and each statistics base needs a parameter load. -/

namespace Lachesis.SparseAttention.Outward
open Front Flow Shield

structure Advance {k : KLaunch} {d : KDecoded} (H : History k d)
    (t : Thread k) (i : Nat) (r : Rec) (s z : State) : Prop where
  start : CLC.Started H H.start
  here : H.Here t i
  hr : (H.runs t)[i]? = some r
  hn : Step (env k d t) t s r z
  safe : Bound t s
  old : Track t s
  hc : Checked s z

namespace Advance

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {s z : State} {r : Rec} {i p x : Nat} (a : Advance H t i r s z)

include a

private theorem takes {g : Guard Reg} {inst : Instr Reg} (hp : s.pc = p)
    (hl : line p = (g,inst)) (hg : g.eval (env k d t) s = some true)
    {R : Told → Pick → Rec} {f : Told → Pick → State}
    (key : ∀ u v, Instr.step (env k d t) s u v inst = some (R u v,f u v)) :
    ∃ u v, r = R u v ∧ z = f u v := by
  have hc := a.hn.code H.setup (show line s.pc = (g,inst) by rw [hp,hl])
  rcases a.hn.1 with hv | hf
  · obtain ⟨u,v,hr⟩ := took hc hg hv
    exact ⟨u,v,Prod.mk.inj (Option.some.inj (hr.symm.trans (key u v)))⟩
  · have can : Can (env k d t) s inst := ⟨.all,.all,_,_,key _ _⟩
    obtain ⟨_,_,hv⟩ := can.valid hc hg
    exact (hf.noStep.2 _ _ hv).elim

theorem param {o w : Nat} (hp : s.pc = p)
    (hl : line p = (none,.ld .weak (.sp .param) w [x] (.disp 3 64 o)))
    (live : 126 ≤ p ∧ p < 2145)
    (fit : o+w ≤ 152 ∧ 0 < w ∧ o%w = 0 ∧ 8%w = 0) :
    z.regs x = some (field k o w) := by
  have ha : s.val (env k d t) (.disp 3 64 o) = some (2^18+o) := by
    have hv := a.old.arg (by omega) (by omega)
    simp only [TState.val,hv]
    exact congrArg some (ofInt_add (by push_cast; rfl) (by omega))
  have hx := H.setup.parBytes t (i := 0) (pars[0]'(by decide)) rfl (o := o) (n := w)
    fit.1 fit.2.1 fit.2.2.1 fit.2.2.2
  rw [show 2^18 * (0 + 1) = (2^18 : Nat) from rfl] at hx
  obtain ⟨u,v,hr,hz⟩ := a.takes hp hl rfl
    (R := fun u _ => ⟨[[.acc ⟨parFp o w,.read .weak .ret (u.own 0)⟩]],[]⟩)
    (f := fun u v => (s.set x ((u.own 0).loaded w (v.num 0))).adv) (by
      intro u v
      simp only [Instr.step,loadStep,ha,List.length_singleton,Env.elems_one,hx,
        Option.bind_eq_bind,Option.bind_some]
      rfl)
  have eq := H.params a.here (a.hr.trans (congrArg some hr)) (v.num 0)
  rw [hz,eq]
  simp [TState.adv]

set_option maxHeartbeats 500000 in
theorem reply (hp : s.pc = 2134) : Valid k (z.regs 2483) := by
  have hl : line 2134 = (none,.ld .weak (.sp .shared) 16 [2483] (.disp 2482 32 0)) := rfl
  have ha : s.val (env k d t) (.disp 2482 32 0) = some (adr 230688) :=
    a.safe.known.src H.setup (key := 0) (lane := false) (by rw [hp]; rfl)
  obtain ⟨u,v,hr,hz⟩ := a.takes hp hl rfl
    (R := fun u _ => toldRec t.1 (u.own 0))
    (f := fun u v => (s.set 2483 ((u.own 0).loaded 16 (v.num 0))).adv) (by
      intro u v
      simp only [Instr.step,loadStep,ha,List.length_singleton,Env.elems_one,H.setup.replyBytes t,
        Option.bind_eq_bind,Option.bind_some]
      rfl)
  have here := a.here
  obtain ⟨e,he⟩ := here i le_rfl (p := 0) (q := 0)
    (z := CLC.loaded t.1 (u.own 0)) (by rw [own_at a.hr,hr]; rfl)
  obtain ⟨_,raw,_,ha,hv,_⟩ := a.start.clock.read_result he
  obtain ⟨j,hj⟩ := H.setup.answer_request (List.mem_of_getElem? ha)
  have ok : (clcAnswer k.clusters raw).isSome := H.issued.2.2.1 _ j 0 raw hj
  have width : raw < 2^128 := by
    by_contra! hn
    simp only [clcAnswer,hn,↓reduceIte,Option.isSome_none] at ok
    cases ok
  refine ⟨raw,?_,ok⟩
  rw [hz,show (u.own 0).loaded 16 (v.num 0) = raw from CLC.reply_check v hv width 0 (by decide)]
  rfl

theorem predicate : Holds z 2484 2136 2138 (fun v =>
    ∀ raw, z.regs 2483 = some raw → v = some (raw.testBit 64).toNat) := by
  intro lo hi raw hr
  have hv := a.hc.origin 2483 2135 2138 (by decide +kernel) (by omega) hi
  have hp := a.hc.origin 2484 2136 2138 (by decide +kernel) lo hi
  have hx : s.pc = 2135 ∨ 2136 ≤ s.pc := by omega
  have he : z.regs 2483 = s.regs 2483 :=
    (hv.resolve_left (by omega)).2.2.resolve_left (by omega)
  rw [he] at hr
  rcases hp with h|⟨lb,ub,⟨e,_⟩|e⟩
  · have hp : s.pc = 2135 := by omega
    obtain ⟨_,_,_,hz⟩ := a.takes hp (inst := .clcQuery 2484 (.reg 2483) 64 none)
      (g := none) rfl rfl (R := fun _ _ => ⟨[],[]⟩)
      (f := fun _ _ => (s.set 2484 (raw.testBit 64).toNat).adv) (by
        intro u v
        simp only [Instr.step,TState.val,hr,Option.bind_eq_bind,Option.bind_some]
        rfl)
    rw [hz]; rfl
  · cases e
  · rw [e]; exact a.old.pred lb ub raw hr

theorem replace (hp : s.pc = 2137) : Row k (z.regs 85) := by
  obtain ⟨raw,hr,hv⟩ := a.old.raw (by omega) (by omega)
  have hg := a.old.pred (by omega) (by omega) raw hr
  have hl : line 2137 = (some (2484,true),.clcQuery 85 (.reg 2483) 64 (some (0,32))) := rfl
  cases he : clcAnswer k.clusters raw with
  | none => rw [he] at hv; cases hv
  | some next =>
    cases next with
    | none =>
      rw [answer_no he] at hg
      have h0 := skip (a.hn.code H.setup (show line s.pc =
        (some (2484,true),.clcQuery 85 (.reg 2483) 64 (some (0,32))) by rw [hp,hl]))
        (by simp [Guard.eval,TState.val,hg])
      rcases a.hn.1 with ht|ht
      · rw [(h0.2 _ _ ht).2]
        exact a.old.row (by omega) (by omega)
      · exact (ht.noStep.2 _ _ h0.1).elim
    | some j =>
      obtain ⟨yes,ex,_,_,lt⟩ := H.setup.answer_yes he
      rw [yes] at hg
      obtain ⟨_,_,_,hz⟩ := a.takes hp hl (by simp [Guard.eval,TState.val,hg])
        (R := fun _ _ => ⟨[],[]⟩) (f := fun _ _ => (s.set 85 j).adv) (by
          intro u v
          simp only [Instr.step,TState.val,hr,Option.bind_eq_bind,Option.bind_some,
            guard,yes,↓reduceIte,ex]
          rfl)
      exact ⟨j,lt,by rw [hz]; rfl⟩

theorem row : Holds z 85 134 2145 (Row k) := by
  intro lo hi
  rcases a.hc.origin 85 134 2145 (by decide +kernel) lo hi with h|⟨lb,ub,⟨_,eq⟩|eq⟩
  · have hp : s.pc = 133 := by omega
    have hv := a.old.cta (by omega) (by omega)
    have hl : line s.pc = (none,.alu .mov 85 [.reg 1]) := by rw [hp]; rfl
    rw [a.hn.alu H.setup (ns := [t.1.val]) hl (by simp [List.mapM_cons,TState.val,hv]) rfl rfl]
    exact ⟨_,H.setup.cta t,rfl⟩
  · exact a.replace eq
  · rw [eq]; exact a.old.row lb ub

end Advance
end Lachesis.SparseAttention.Outward
