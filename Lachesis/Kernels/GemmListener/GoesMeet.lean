import Kernels.GemmListener.GoesTouch
import Kernels.GemmListener.GoesList
import Kernels.GemmListener.HeldMeets
import Proofs.Kit.Warp.Valid

/-! # Meetings and the cluster's round let the first of their waits go -/

namespace Lachesis.GemmListener
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-- A record at a meeting that is not a failure's holds the lane's arrival, before its waits. -/
theorem Did.comes {c w l p m : Nat} {act : Act} {q : St} {r : Rec} {m' : Nat} {q' : St} (h : Did k d c w l p m act q r m' q') (h0 : q.ptr = 0) (hs : act.isMeet = true) :
    (∃ j s v, j ≤ 1 ∧ (r.own[j]?).bind (·[1]?) = some (.acc ⟨[.meet c w full m], .rmw s .rendezvousArrive none v⟩) ∧ ∀ {j' n' : Nat} {a : Access Loc Empty .thread}, (r.own[j']?).bind (·[n']?) = some (.acc a) → a.op.blocks = true → j < j') ∨
      r.fails = true ∧ ∀ {j' n' : Nat} {a : Access Loc Empty .thread}, (r.own[j']?).bind (·[n']?) = some (.acc a) → a.op.blocks = false := by
  have three {rest : List (List (Ev Loc))} {site arg : Nat} {ord : Bool} {told : Told} {j' n' : Nat} {a : Access Loc Empty .thread} (ha : ((met c w m site arg ord told ++ rest)[j']?).bind (·[n']?) = some (.acc a)) (hb : a.op.blocks = true) : 0 < j' := by
    rcases j' with _ | j'
    · rcases n' with _ | _ | n' <;> simp [met] at ha; subst ha; cases hb
    · omega
  cases h
  case loose hp _ _ _ => exact absurd h0 hp
  case tcld => 
    refine .inl ⟨1, _, _, Nat.le_refl _, rfl, fun {j' n' a} ha hb => ?_⟩
    rcases j' with _ | _ | j' <;> rcases n' with _ | _ | n' <;> simp [met] at ha
    · subst ha; cases hb
    all_goals omega
  case bad => exact .inr ⟨rfl, fun {j' n' a} ha => by rcases j' with _ | _ | j' <;> rcases n' with _ | n' <;> simp at ha⟩
  case badLd => exact .inr ⟨rfl, fun {j' n' a} ha => by rcases j' with _ | _ | _ | j' <;> rcases n' with _ | n' <;> simp at ha⟩
  all_goals first
    | (exact .inl ⟨0, _, _, Nat.zero_le _, rfl, fun ha hb => three (rest := []) (by simpa using ha) hb⟩; done)
    | (exact .inl ⟨0, _, _, Nat.zero_le _, rfl, fun ha hb => three (by simpa [List.append_assoc] using ha) hb⟩; done)
    | cases hs

/-! ## Counted words -/

/-- A counted word holds the number of its arrivals last. -/
theorem counted_last {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {l : Loc} (hC : H.Counted l) (hH : H.Admitted) {w0 : E} (hw0 : H.IsInit w0) (hl0 : H.In w0 l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ H.Arrival l a) :
    (∃ w, H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') ∧ ∀ w, H.Writes w → H.In w l → (∀ w', H.Writes w' → H.In w' l → ¬H.co w w') → H.wv w = .arrived A.card := by
  classical
  have hw : ∀ x, H.Writes x → H.In x l → H.IsInit x ∨ x ∈ A := fun x hx hl => (hC.writes hx hl).imp_right (hA x).2
  have harr : ∀ x ∈ A, ∃ t r k s u, H.ev x = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) := fun x hx => (hA x).1 hx
  have hcnt := bar_count hH (fun x l' h1 h2 => hC.one h1 h2) hw harr hC.init
  have hev : ∀ x ∈ A, H.Writes x ∧ H.In x l ∧ ¬H.IsInit x := fun x hx => by
    obtain ⟨t, r, k, s, u, he⟩ := harr x hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp [Exec.In, Exec.fp, he, Ev.fp], not_init_own he⟩
  refine ⟨last_write hH hw (fun x hx => ⟨(hev x hx).1, (hev x hx).2.1⟩) hw0 hl0, fun w hww hwl hlast => ?_⟩
  rcases hw w hww hwl with hi | ha
  · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨hwx, hlx, hix⟩ := hev x hx
      exact hlast x hwx hlx (hH.wf.co_init w x hi hwx ⟨l, hwl, hlx⟩ fun e => by subst e; exact hix hi)
    rw [hA0, hC.init w hi hwl]; rfl
  · rw [hcnt w ha]
    have hf : A.filter (H.co · w) = A.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact hH.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨hwx, hlx, -⟩ := hev x hx
        exact ⟨hx, (hH.wf.co_total x w hwx hww ⟨l, hlx, hwl⟩ hne).resolve_right (hlast x hwx hlx)⟩
    rw [hf, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨w, ha⟩
    congr 1; omega

namespace World

variable {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {W : World k d {e // D e}} (R : W.Right) (S : W.Stall G)
  {t u : Thread k} {i j : Nat} {x y : Entry} {a : Access Loc Empty .thread} {b : E}
include S

theorem init_ (z : Loc) : ∃ e, W.H.IsInit e ∧ W.H.In e z := by
  obtain ⟨e, he⟩ := S.whole.initial z
  have hd : D e := S.hang.1 e ⟨_, _, he⟩
  exact ⟨⟨e, hd⟩, (S.part.IsInit _).2 ⟨_, _, he⟩, (S.part.In _ _).2 (by simp [Exec.In, Exec.fp, he])⟩

include R in
/-- A counted wait goes when as many have come. -/
theorem counted_goes {z : Loc} (hz : (∃ c w m, z = .meet c w full m) ∨ ∃ c, z = .cround c 0) {r : Thread k × Nat} {s : Strength Rd} {n : Nat} {v : Val} (hb : G.ev b = .own t r j (.acc ⟨[z], .read s (.wait (.reached n)) v⟩)) {A : Finset {e // D e}} (hA : ∀ a ∈ A, W.H.Arrival z a) (hn : n ≤ A.card) :
    G.AnswersLast W.H b := by
  classical
  have hC := R.counted (hz.imp_right fun ⟨c, h⟩ => ⟨c, 0, h⟩)
  let F := (Exec.Counted.finite W.he z).toFinset
  have hF : ∀ a, a ∈ F ↔ W.H.Arrival z a := by simp [F]
  have hle : n ≤ F.card := hn.trans (Finset.card_le_card fun a ha => (hF a).2 (hA a ha))
  obtain ⟨w0, h1, h2⟩ := init_ S z
  obtain ⟨⟨wl, h3, h4, h5⟩, hval⟩ := counted_last hC W.ha h1 h2 hF
  refine ⟨.arrived F.card, rfl, ⟨wl, z, by simp [Exec.In, Exec.fp, hb, Ev.fp], h3, h4, h5⟩, fun w' l' hbl hw1 hw2 hw3 => ?_, by simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers, Cond.eval, hle]⟩
  obtain rfl : l' = z := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hbl
  exact hval w' hw1 hw2 hw3

omit S in
/-- A meeting is every lane's. -/
theorem meet_all (hx : x ∈ W.prog t) (hs : x.act.isMeet = true) (hc : u.1 = t.1) (hw : wp u = wp t) : x ∈ W.prog u ∧ Does u x := by
  refine ⟨?_, fun h => by rw [(kind hx).1 h] at hs; cases hs⟩
  have : clu u = clu t := by unfold clu; rw [hc]
  unfold prog el; rw [hc, hw, this]
  exact meet_mem hx hs (.inl rfl)

/-- What a lane that waits at a meeting, or is past it, has done there. -/
theorem Halt.come (h : W.Halt G t i x j a b) (hs : x.act.isMeet = true) : ∃ e j' s v, W.H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩) := by
  rcases h.what with ⟨r, n, hr, hn⟩ | ⟨-, -, h⟩
  · obtain ⟨m, hd⟩ := hr.did
    have hb := blocks_own h.ev h.waits.2.1
    rcases hd.comes hr.ptr hs with ⟨j', s, v, -, h1, h2⟩ | ⟨-, h1⟩
    · obtain ⟨e, he⟩ := h.done hr.rec_ (h2 hn hb) h1
      exact ⟨e, _, _, _, he⟩
    · rw [h1 hn] at hb; cases hb
  · exact h

omit S in
theorem Over.come {r : Rec} (h : W.Over t i x r) (hs : x.act.isMeet = true) : ∃ e j' s v, W.H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨m, hd⟩ := h.did
  rcases hd.comes h.ptr hs with ⟨j', s, v, -, h1, h2⟩ | ⟨h1, -⟩
  · obtain ⟨e, he⟩ := h.all h1; exact ⟨e, _, _, _, he⟩
  · rw [h.fine] at h1; cases h1

/-- **At a meeting that is not later, every lane has come.** -/
theorem Least.all_come (h : W.Least G t i x j a b) (hs : x.act.isMeet = true) :
    ∃ A : Finset {e // D e}, A.card = 32 ∧ (∀ e ∈ A, W.H.Arrival (.meet t.1 (wp t) full x.m) e) ∧ ∀ e ∈ A, ∀ e' ∈ A, W.H.thOf e = W.H.thOf e' → e = e' := by
  classical
  have ht := t.2.isLt
  have hn := W.set.nthreads
  let lane (q : Fin 32) : Thread k := (t.1, ⟨wp t * 32 + q.val, by have := q.isLt; have := W.set.tid t; unfold wp; omega⟩)
  have hw (q : Fin 32) : wp (lane q) = wp t := by change (wp t * 32 + q.val) / 32 = _; have := q.isLt; omega
  have come (q : Fin 32) : ∃ e i' j' s v, W.H.ev e = .own (lane q) (lane q, i') j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩) := by
    obtain ⟨h1, h2⟩ := meet_all h.mem hs (u := lane q) rfl (hw q)
    have hr : tau k (rk k (lane q).1) (wp (lane q)) x = tau k (rk k t.1) (wp t) x := by rw [hw]
    have hu : clu (lane q) = clu t := by unfold clu; rfl
    rcases h.reach S (u := lane q) hu h1 h2 (by rw [hr]; exact Nat.le_add_right _ _) with ⟨i', r, h'⟩ | ⟨i', j', a', b', h', -⟩
    · obtain ⟨e, j', s, v, he⟩ := h'.come hs; rw [hw] at he; exact ⟨e, _, _, _, _, he⟩
    · obtain ⟨e, j', s, v, he⟩ := h'.come S hs; rw [hw] at he; exact ⟨e, _, _, _, _, he⟩
  choose f i' j' s v hf using come
  have inj : ∀ q q', W.H.thOf (f q) = W.H.thOf (f q') → q = q' := fun q q' h => by
    simp only [Exec.thOf, hf, Option.some.injEq] at h
    have := congrArg (fun t : Thread k => t.2.val) h
    simp only [lane] at this; exact Fin.ext (by omega)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' h => inj q q' (by rw [h])]; rfl
  · intro e he; obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he; exact ⟨_, _, _, _, _, hf q⟩
  · intro e he e' he' h; obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he; obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 he'
    rw [inj q q' h]

include R in
/-- A warp's meeting. -/
theorem Least.meet_goes {s : Strength Rd} {v : Val} (h : W.Least G t i x j ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩ b) (hs : x.act.isMeet = true) : G.AnswersLast W.H b := by
  obtain ⟨A, h1, h2, -⟩ := h.all_come S hs
  exact counted_goes R S (.inl ⟨_, _, _, rfl⟩) h.ev h2 h1.ge

include R in
/-- The cluster's round. -/
theorem Least.round_goes {s : Strength Rd} {v : Val} (h : W.Least G t i x j ⟨[.cround (bl k t.1 0) 0], .read s (.wait (.reached 1024)) v⟩ b) (ha : x.act = .clu false) : G.AnswersLast W.H b := by
  classical
  have hk := (kind h.mem).2; rw [ha] at hk; obtain ⟨hv, hi⟩ := hk
  have hn := W.set.nthreads
  let th (q : Fin 1024) : Thread k := (⟨bl k t.1 (q.val / 256), W.set.bl_lt t.1.isLt (by have := q.isLt; omega)⟩, ⟨q.val % 256, by omega⟩)
  have hth (q : Fin 1024) : clu (th q) = clu t := W.set.bl_bl t.1.isLt (by have := q.isLt; omega) (by decide)
  have come (q : Fin 1024) : ∃ e i' j' s v, W.H.ev e = .own (th q) (th q, i') j' (.acc ⟨[.cround (bl k t.1 0) 0], .rmw s .rendezvousArrive none v⟩) := by
    have hy : op 249 (u6 (wp (th q))) (.clu true) ∈ W.prog (th q) := mem_acts.2 (.inl (by unfold opening; simp))
    obtain ⟨i', r, h'⟩ := h.over S (hth q) hy nofun (by unfold tau phase; rw [hv]; simp only [op, ↓reduceIte, hi, Bool.false_eq_true]; omega)
    obtain ⟨m, hd⟩ := h'.did
    have hd' : ∃ v, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[.cround (bl k (th q).1 0) 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none v⟩) := by
      generalize hq : W.told (th q) i' = q0 at hd
      generalize hq' : W.told (th q) (i' + 1) = q1 at hd
      have hf := h'.fine
      cases hd with
      | arr => exact ⟨_, rfl⟩
      | bad => cases hf
      | loose _ hl => rcases hl with hl | ⟨_, hl⟩ | ⟨_, _, _, _, hl⟩ <;> cases hl
    obtain ⟨v, hd'⟩ := hd'
    obtain ⟨e, he⟩ := h'.all hd'
    rw [show bl k (th q).1 0 = bl k t.1 0 from hth q] at he
    exact ⟨e, _, _, _, _, he⟩
  choose f i' j' s' v' hf using come
  refine counted_goes R S (.inr ⟨_, rfl⟩) h.ev (A := Finset.univ.image f) (fun e he => ?_) ?_
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he; exact ⟨_, _, _, _, _, hf q⟩
  · rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    intro q q' h
    have h1 := hf q; rw [h, hf q'] at h1
    have h3 := (Event.own.inj h1).1
    have h4 : bl k t.1 (q'.val / 256) = bl k t.1 (q.val / 256) := congrArg (fun u : Thread k => u.1.val) h3
    have h5 : q'.val % 256 = q.val % 256 := congrArg (fun u : Thread k => u.2.val) h3
    have h6 := congrArg (rk k) h4
    rw [W.set.rk_bl t.1.isLt (by have := q'.isLt; omega), W.set.rk_bl t.1.isLt (by have := q.isLt; omega)] at h6
    exact Fin.ext (by omega)
end World
end Lachesis.GemmListener
