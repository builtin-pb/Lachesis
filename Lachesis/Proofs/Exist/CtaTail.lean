import Proofs.Exist.TailTimeline
import Proofs.Kit.Realizable.Batch

/-!
# Arrivals and waits at one CTA barrier word

The representative names the word and supplies its size. Two visits
using the same word have the same size by the launch condition.
-/

namespace Lachesis.Exist.Batch

open Lachesis.Realizable.Batch

/-! ## Scanning the arrivals of a CTA barrier

Each arrival reads the word left by the preceding one. Its new value is
Batch.join, including an incompatible count's fallback. The line's last
stage may be supplied after all these updates if they pass the phase. -/

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {M : Mem L} {s : BarState}
  {c : Th} {b : Fin 16} {us : List Th} {k : Th → Nat} {wait : Bool}

def weightAt (P : Prog Th Cta Clu L R) (u : Th) := weight (P.env u)

def rowsAt (P : Prog Th Cta Clu L R) (c : Th) (b : Fin 16) (k : Th → Nat)
    (wait : Bool) (u : Th) (v w : Val) :=
  barEvs ((P.env c).bar b) (k u, none) 0 (target (P.env c).ctaSize (k u))
    (weightAt P u) wait v w

omit [DecidableEq Th] [DecidableEq L] [DecidableEq R] in
theorem bar_read (eq : (M ((P.env c).bar b)).2 = .bar s) : Mem.Read P.space M [(P.env c).bar b] (.bar s) := by
  rw [← eq]
  exact Mem.read_obj (List.mem_singleton_self _) (by rw [eq]; rfl)

omit [DecidableEq R] in
/-- For every participating lane, recover the value of its own
arrival. With same-phase evidence this gives its wait's operand. -/
theorem arrivals (k : Th → Nat) (nd : us.Nodup) (eq : (M ((P.env c).bar b)).2 = .bar s) :
    ∃ xs : Timeline Th L,
      let cta := (P.env c).ctaSize
      let ls := us.map fun u => (k u,weightAt P u)
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan P.space M (Timeline.events xs) ∧ (∀ l, l ≠ (P.env c).bar b → N l = M l) ∧
      (N ((P.env c).bar b)).2 = .bar (ls.foldl (join cta) s) ∧
      (∀ u ∈ us, ∃ v, Timeline.column xs u = Lane.rows (rowsAt P c b k false u (.bar v) .leftover) ∧
        ∀ p, same cta p s ls → v.phase = p) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  induction us generalizing M s with
  | nil => exact ⟨[],trivial,fun _ _ => rfl,eq,by simp,fun _ _ => rfl⟩
  | cons u us ih =>
    let cta := (P.env c).ctaSize
    let w := weightAt P u
    let z := join cta s (k u,w)
    let N := M.put [(P.env c).bar b] (.bar z)
    let first := Timeline.atThread u (Lane.rows (rowsAt P c b k false u (.bar s) .leftover))
    have scan : Scan P.space M (Timeline.events first) := by
      rw [Timeline.events_at]
      exact ⟨Single.okRead (bar_read eq) rfl rfl,trivial⟩
    have adv : (Timeline.events first).foldl Effect.advance M = N := by
      rw [Timeline.events_at]
      change M.put [(P.env c).bar b] (((Upd.bar ((k u), none) 0 (target cta (k u)) w).eval (.bar s)).getD (.bar s)) = N
      rw [write_eq]
    have hit : (N ((P.env c).bar b)).2 = .bar z := by simp [N,Mem.put]
    obtain ⟨hu,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨xs,hs,away,last,on,off⟩ := ih nd hit
    refine ⟨first ++ xs,?_⟩
    simp only [Timeline.events_append,scan_append,List.foldl_append,adv,List.map_cons,List.foldl_cons]
    refine ⟨⟨scan,hs⟩,?_,last,?_,?_⟩
    · intro l ne
      rw [away l ne]
      simp [N,Mem.put,ne]
    · intro t ht
      rw [Timeline.column_append,Timeline.column_at]
      rcases List.mem_cons.mp ht with he | ht
      · subst t
        rw [ite_eq_left rfl,off _ hu,List.append_nil]
        exact ⟨s,rfl,fun _ h => h.1⟩
      · obtain ⟨v,hv,hp⟩ := on t ht
        rw [ite_eq_right (show u ≠ t from fun he => hu (he.symm ▸ ht)),List.nil_append]
        exact ⟨v,hv,fun p h => hp p h.2⟩
    · intro t ht
      obtain ⟨ne,hn⟩ : t ≠ u ∧ t ∉ us := by simpa using ht
      rw [Timeline.column_append,Timeline.column_at,ite_eq_right (Ne.symm ne),off _ hn]
      rfl

/-! ## Serial schedules at one CTA word

An arriving warp needs no wait. Waiting lanes first arrive in order.
If the phase has turned, every lane sees the new state. Otherwise
every wait stalls as long as its word stays unchanged. -/

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

omit [DecidableEq Th] in
private theorem after_credit (fit : Basis P) {N : Mem L} {z : BarState} (hc : Cut.Credit P M)
    (away : ∀ l, l ≠ (P.env c).bar b → N l = M l) (last : (N ((P.env c).bar b)).2 = .bar z)
    (good : z.arrived % 32 = 0 ∧
      (z.arrived = 0 ∨ z.arrived < target (P.env c).ctaSize z.form.1)) :
    Cut.Credit P N := by
  intro c' b'
  by_cases he : (P.env c').bar b' = (P.env c).bar b
  · rw [he,(fit.barriers c' b').2 c b he]
    exact ⟨z,last,good⟩
  · rw [away _ he]
    exact hc _ _

def Returned (P : Prog Th Cta Clu L R) (M : Mem L) (c : Th) (b : Fin 16) (us : List Th)
    (k : Th → Nat) (wait : Bool) : Prop :=
  ∃ xs : Timeline Th L, Scan P.space M (Timeline.events xs) ∧
    Cut.Credit P ((Timeline.events xs).foldl Effect.advance M) ∧
    (∀ u ∈ us, ∃ v w, Timeline.column xs u = Lane.rows (rowsAt P c b k wait u v w)) ∧
    (∀ u ∉ us, Timeline.column xs u = [])

theorem arrive (fit : Basis P) (nd : us.Nodup) (credit : Cut.Credit P M)
    (eq : (M ((P.env c).bar b)).2 = .bar s) (sum : (us.map (weightAt P)).sum = 32)
    (pos : ∀ u ∈ us, 0 < weightAt P u)
    (raw : ∀ u ∈ us, 0 < k u ∧ k u % 32 = 0)
    (sameKey : ∀ u ∈ us, ∀ v ∈ us, k u = k v) :
    Returned P M c b us k false := by
  obtain ⟨xs,scan,away,last,on,off⟩ := arrivals k nd eq
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil us (by intro h; simp [h] at sum)
  obtain ⟨t,ht,aligned,openPhase⟩ := credit c b
  obtain rfl : t = s := Val.bar.inj (ht.symm.trans eq)
  let ls := us.map fun v => (k v,weightAt P v)
  have keys : ∀ a ∈ ls, a.1 = k u ∧ 0 < a.2 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact ⟨sameKey v hv u hu,pos _ hv⟩
  have mass : Realizable.Batch.credit (k u) ls = 32 := by
    unfold ls
    rw [← sum,Realizable.Batch.credit,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    simp [sameKey v hv u hu]
  refine ⟨xs,scan,after_credit fit credit away last
    (warp_credit aligned openPhase (raw u hu) keys mass),?_,off⟩
  intro v hv
  obtain ⟨r,h,_⟩ := on v hv
  exact ⟨.bar r,.leftover,h⟩

theorem release (fit : Basis P) (nd : us.Nodup) (credit : Cut.Credit P M) (eq : (M ((P.env c).bar b)).2 = .bar s)
    (samePhase : same (P.env c).ctaSize s.phase s
      (us.map fun u => (k u,weightAt P u)))
    (fill : (us.map fun u => (k u,weightAt P u)).foldl
      (join (P.env c).ctaSize) s = ⟨s.done ++ [0], 0, (0, none), 0⟩) :
    Returned P M c b us k true := by
  obtain ⟨xs,scan,away,last,on,off⟩ := arrivals k nd eq
  rw [fill] at last
  obtain ⟨ys,reads,unchanged,cols⟩ := Lane.shared_wait (d := P.space) (e := .past s.phase) nd
    (fun _ => .strong .acquire .cta) (bar_read last) (by simp [Cond.eval])
  refine ⟨xs ++ ys,?_,?_,?_,?_⟩
  · rw [Timeline.events_append]
    exact scan.append reads
  · rw [Timeline.events_append,List.foldl_append,unchanged]
    exact after_credit fit credit away last ⟨rfl,.inl rfl⟩
  · intro u hu
    obtain ⟨v,hv,hp⟩ := on u hu
    refine ⟨.bar v,.bar ⟨s.done ++ [0], 0, (0, none), 0⟩,?_⟩
    rw [Timeline.column_append,cols,ite_eq_left hu,hv]
    simp only [rowsAt,barEvs,ite_true,Val.phase,BarState.phase_next,hp _ samePhase]
    rfl
  · intro u hu
    rw [Timeline.column_append,cols,ite_eq_right hu,off _ hu]
    rfl

omit [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R] in
theorem pending (nd : us.Nodup) (eq : (M ((P.env c).bar b)).2 = .bar s)
    (samePhase : same (P.env c).ctaSize s.phase s
      (us.map fun u => (k u,weightAt P u)))
    (short : ((us.map fun u => (k u,weightAt P u)).foldl
      (join (P.env c).ctaSize) s).phase = s.phase) :
    ∃ xs : Timeline Th L,
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan P.space M (Timeline.events xs) ∧ (∀ l, l ≠ (P.env c).bar b → N l = M l) ∧
      (∀ u ∈ us, ∃ v w, Timeline.column xs u = (Lane.rows (rowsAt P c b k true u v w)).take 1 ∧
        ∀ Z : Mem L, Z ((P.env c).bar b) = N ((P.env c).bar b) → Stalled P.space Z ⟨rowsAt P c b k true u v w,[]⟩ 1) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  obtain ⟨xs,scan,away,last,on,off⟩ := arrivals k nd eq
  let z := (us.map fun u => (k u,weightAt P u)).foldl
    (join (P.env c).ctaSize) s
  refine ⟨xs,scan,away,?_,off⟩
  intro u hu
  obtain ⟨v,hv,hp⟩ := on u hu
  refine ⟨.bar v,.bar z,hv,?_⟩
  intro Z hl
  have he : v.phase = z.phase := (hp _ samePhase).trans short.symm
  refine ⟨_,.bar z,rfl,rfl,by simp,bar_read (by rw [hl]; exact last),?_⟩
  simp [Op.withVal,Op.answers,Cond.eval,Val.phase,he]

end Lachesis.Exist.Batch
