import Kernels.DeepSeekRouter.Origin
import Kernels.MoeDispatch.Meeting
import Proofs.Kit.Warp.LaneStep

/-! # Boundary responses

The model can refuse an incompatible warp or let an incomplete shuffle
arrive and wait before failing. In the second case admission of the wait
will show the missing source was present. Keep the two cases separate. -/

namespace Lachesis.Router.Meet
open Front Warp

variable {e : Env Reg Location} {s z : Flow.State} {r : Record}
  {l : Location} {o : Offer} {ins : Offers}

def Same (e : Env Reg Location) (pc : Nat) (o : Offer) : Prop :=
  o.site = pc ∧ (e.code[pc]? = some (none,.bar (.imm 0) (.imm 0) .sync) → o.arg = 0)

def First (r : Record) (l : Location) (o : Offer) (ins : Offers) : Prop :=
  (r.own[0]?).bind (·[0]?) = some (.meet l o ins)

/-- A compatible reply begins with the two stages of the rendezvous. -/
structure Reply (e : Env Reg Location) (r : Record) (l : Location) (o : Offer) (ins : Offers) : Prop where
  arrive : ∃ sem v, r.own[0]? = some [.meet l o ins, .acc ⟨[l],.rmw sem .rendezvousArrive none v⟩]
  wait : ∃ sem v, r.own[1]? = some [.acc ⟨[l],.read sem (.wait (.reached (e.peers full))) v⟩]
  pass : (∀ i, ∃ x, ins i = some x) → r.fails = false

private theorem resolve {op : Instr Reg} {x : Nat} {ord ok : Bool} {u : Told} {c : Pick}
    {rest : List (List (Ev Location))} {post : Option Flow.State}
    (hs : meetStep e s op x ord u c rest post ok = some (r,z))
    (sync : First r l o ins) (loc : l = e.meet full s.meets)
    (shape : op.maskAt e s = full)
    (allowed : (∀ i p, ins i = some p → Same e s.pc p) → u.ins = ins → ok = true)
    (clean : ∀ st ∈ rest, ∀ x ∈ st, x ≠ .fail)
    (avail : (∀ i, ∃ x, ins i = some x) → u.ins = ins → post.isSome = true)
    (compatible : r ≠ refused l o ins ∨ ∀ i p, ins i = some p → Same e s.pc p) : Reply e r l o ins := by
  obtain ⟨_,h,_⟩ := meetStep_read hs
  rw [shape] at h
  have eq : e.meet full s.meets = l ∧ (⟨s.pc,x⟩ : Offer) = o ∧ u.ins = ins := by
    rw [← h] at sync
    simp only [First] at sync
    split at sync <;> split at sync <;>
      simpa [syncEvs,meetEv,StepOut.fail] using sync
  obtain ⟨_,rfl,eq⟩ := eq
  subst ins l
  have good : (MeetOk s u.ins && ok) = true := by
    rcases compatible with ne|all
    · by_contra bad
      simp only [ite_eq_right bad] at h
      exact ne h.symm
    have eq : MeetOk s u.ins = true := Dispatch.all_offers fun i p h =>
      beq_iff_eq.mpr (all i p h).1
    rw [eq,allowed all rfl]; rfl
  simp only [good,↓reduceIte] at h
  refine ⟨?_,?_,?_⟩
  · rw [← h]; split <;> exact ⟨_,_,rfl⟩
  · rw [← h]; split <;> exact ⟨_,_,rfl⟩
  intro all
  rw [← h,ite_eq_left (avail all rfl)]
  simp [StepOut.fails,syncEvs,meetEv]
  intro st hs y hy
  have := clean st hs y hy
  cases y <;> simp_all only [not_true_eq_false,ne_eq]

variable {S : Launches} {gate : Gate} {A B : Launched} {t : S.Thread}

private theorem bar_clean (n : Nat) (v : Told) :
    ∀ st ∈ barEvs (e.bar 0) (0,none) 0 n (weight e) true (v.own 2) (v.own 3),
      ∀ x ∈ st, x ≠ .fail := by
  intro st hs y hy
  simp [barEvs] at hs
  rcases hs with rfl|rfl <;> cases List.mem_singleton.mp hy <;> simp

set_option maxHeartbeats 1200000 in
theorem reply (H : History gate S A B) (v : Valid (S.prog.env t) s r z)
    (first : First r l o ins)
    (mask : l = (S.prog.env t).meet full s.meets)
    (compat : r ≠ refused l o ins ∨ ∀ i p, ins i = some p → Same (S.prog.env t) s.pc p) :
    Reply (S.prog.env t) r l o ins := by
  obtain ⟨g,op,hl,facts⟩ := stepFacts v
  obtain ⟨hm,hg,loc,_⟩ := facts.meet l o ins ⟨0,0,first⟩
  have shape : op.maskAt (S.prog.env t) s = full := by
    have := loc.symm.trans mask
    simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at this
    tauto
  rw [Valid,hl] at v
  obtain ⟨u,c,h⟩ := v
  simp only [step,hg,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at h
  rcases line H hl with hi|hi|hi
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    have eq : meetStep (S.prog.env t) s (.bar (.imm 0) (.imm 0) .sync) 0 false u c
        (barEvs ((S.prog.env t).bar 0) (0,none) 0 (S.prog.env t).ctaSize (weight (S.prog.env t))
          true (u.own 2) (u.own 3)) (some s) (ArgOk 0 u.ins) = some (r,z) := h
    apply resolve eq first mask shape _ (bar_clean _ _) (by intros; rfl) compat
    intro all hu
    rw [hu]
    exact Dispatch.all_offers fun i p h => beq_iff_eq.mpr ((all i p h).2 hl)
  all_goals cases op <;> cases hi <;> try contradiction
  all_goals simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  all_goals repeat' obtain ⟨_,_,h⟩ := h
  all_goals apply resolve h first mask shape (by intros; rfl) (by simp) _ compat
  all_goals try intros; rfl
  intro all hu
  rw [hu,Option.isSome_map]
  exact Option.isSome_iff_exists.mpr (all _)

end Lachesis.Router.Meet
#print axioms Lachesis.Router.Meet.reply
