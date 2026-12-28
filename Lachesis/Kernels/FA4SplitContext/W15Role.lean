import Kernels.FA4SplitContext.TileLaunch
import Kernels.FA4SplitContext.TileSync
import Kernels.FA4SplitContext.PrepareReply

/-! # Mapping the entries of a warp prefix to the ordinals they offer

Only the entries preceding the first disagreement need be described.
All lanes share the ordinal table. Loads and skipped work may differ.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)

/-- A warp barrier returns an acquire wait. All other exchanges in
the scan use a weak wait. -/
def Report (e : Env Reg Location) (m pc : Nat) (values : Nat → Nat) (r : Record) : Prop :=
  let l := e.meet full m
  let o : Offer := ⟨pc,values e.lane⟩
  ∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) ∧
    ((∃ sem v, (r.own[1]?).bind (·[0]?) = some
      (.acc ⟨[l], .read sem (.wait (.reached (e.peers full))) v⟩)) ∨
     (r = ⟨[[.meet l o ins],[.fail]],[]⟩ ∧ ¬Compatible pc values ins))

theorem Report.of_weak {e : Env Reg Location} {m pc : Nat} {v : Nat → Nat} {r : Record}
    (h : Prepare.Report e m pc v r) : Report e m pc v r := by
  obtain ⟨ins,h,left|right⟩ := h
  · exact ⟨ins,h,.inl ⟨.weak,left⟩⟩
  exact ⟨ins,h,.inr right⟩

structure Table where
  site : Nat → Nat
  value : Nat → Nat → Nat
  accepts : List (Entry Location) → Prop := fun _ => True

inductive Role {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
    (t : S.Thread) (K : Table) (m : Nat) (x : Entry Location) : Prop where
  | plain (count : x.meets = 0)
      (quiet : ∀ r, x.shape m r → ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten)
      (value : H.Forced t x)
  | pinned (count : x.meets = 0)
      (quiet : ∀ r, x.shape m r → ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten)
      (value : ∀ {xs z n} (P : Segment (S.prog.env t) (S.prog.env t).start xs (H.runs t) z n),
        K.accepts xs → xs[P.done.length]? = some x → ∀ r, (H.runs t)[P.pre.length]? = some r →
          x.shape m r → H.Visible t P.pre.length r → x.reply r)
  | speaks (count : x.meets = 1)
      (announce : ∀ r, x.shape m r →
        Report (S.prog.env t) m (K.site m) (K.value m) r ∧
          x.reply r = heard (K.site m) (K.value m) r)
      (identify : ∀ r, x.shape m r → ∀ n o ins,
        Ev.meet ((S.prog.env t).meet full n) o ins ∈ r.own.flatten →
        n = m ∧ o = ⟨K.site m,K.value m (S.prog.env t).lane⟩)

inductive Script {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
    (t : S.Thread) (K : Table) (stop : Nat) : Nat → List (Entry Location) → Prop where
  | nil : Script H t K stop stop []
  | step {m x es} (role : Role H t K m x) (rest : Script H t K stop (m+x.meets) es) :
    Script H t K stop m (x::es)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n pc stop : Nat} {x : Entry Location} {K : Table}
  {es xs : List (Entry Location)} {v : Nat → Nat} {r : Record}

theorem Role.one (q : Role H t K m x) : x.meets ≤ 1 := by
  cases q with
  | plain e | pinned e => rw [e]; decide
  | speaks e => exact e.le

theorem Role.report (q : Role H t K m x) (ne : x.meets ≠ 0) (shape : x.shape m r) :
    Report (S.prog.env t) m (K.site m) (K.value m) r := by
  cases q with
  | plain e | pinned e => contradiction
  | speaks _ h => exact (h _ shape).1

theorem Role.predict (q : Role H t K m x) (shape : x.shape m r) {n o ins}
    (hit : Ev.meet ((S.prog.env t).meet full n) o ins ∈ r.own.flatten) :
    n = m ∧ o = ⟨K.site m,K.value m (S.prog.env t).lane⟩ := by
  cases q with
  | plain _ h | pinned _ h => exact (h _ shape _ _ _ hit).elim
  | speaks _ _ h => exact h _ shape _ _ _ hit

theorem Script.locate (q : Script H t K stop m es) {j : Nat} (hx : es[j]? = some x) :
    Role H t K (m + meetings (es.take j)) x := by
  induction q generalizing j with
  | nil => simp at hx
  | @step m y xs role _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hx
      exact role
    | succ j =>
      simpa [meetings,Nat.add_assoc] using ih (j:=j) hx

theorem Script.total (q : Script H t K stop m es) : m + meetings es = stop := by
  induction q with
  | nil => rfl
  | step _ _ ih => simpa [meetings,Nat.add_assoc] using ih

theorem Script.limit (q : Script H t K stop m es) {j : Nat} (hx : es[j]? = some x) :
    m + meetings (es.take j) + x.meets ≤ stop := by
  induction q generalizing j with
  | nil => simp at hx
  | @step m y ys role rest ih =>
    cases j with
    | zero =>
      cases Option.some.inj hx
      have e := rest.total
      simp only [List.take_zero,meetings,List.map_nil,List.sum_nil,Nat.add_zero]
      exact e ▸ Nat.le_add_right _ _
    | succ j =>
      simpa [meetings,Nat.add_assoc] using ih (j:=j) hx

theorem Script.append (A : Script H t K n m es) (B : Script H t K stop n xs) :
    Script H t K stop m (es ++ xs) := by
  induction A with
  | nil => exact B
  | step role _ ih => exact .step role ih

theorem Script.load {n : Nat} {fp : List Location}
    (value : H.Forced t (read pc fp n)) (A : Script H t K stop m es) :
    Script H t K stop m (read pc fp n :: es) := by
  refine .step (.plain rfl ?_ value) A
  rintro _ ⟨_,rfl⟩
  simp

theorem Role.shfl (site : K.site m = pc) (arg : K.value m = v) :
    Role H t K m (exchange (S.prog.env t) pc v) := by
  subst pc v
  refine .speaks rfl (fun _ h => ⟨.of_weak (reported h),rfl⟩) ?_
  rintro _ ⟨s,u,hs,hm,h⟩ n o ins hit
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,hs,hm,History.meet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

theorem Role.bar (site : K.site m = pc) (arg : K.value m = fun _ => 0) :
    Role H t K m (barrier (S.prog.env t) pc) := by
  subst pc
  refine .speaks rfl ?_ ?_
  · rw [arg]
    exact fun _ h => ⟨.of_weak (reported_bar h),rfl⟩
  rintro _ ⟨s,u,hs,hm,h⟩ n o ins hit
  rw [arg]
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,barEvs,hs,hm,History.meet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

theorem Role.adjust {l : Location} (site : K.site m = pc) (arg : K.value m = fun _ => 0) :
    Role H t K m (Tile.adjust (S.prog.env t) pc l) := by
  subst pc
  refine .speaks rfl ?_ ?_
  · rw [arg]
    rintro _ ⟨s,u,hs,hm,h⟩
    refine ⟨⟨u.ins,?_,?_⟩,rfl⟩
    · rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv,hs,hm]
    rcases h with rfl|⟨rfl,conflict⟩
    · rw [← hm]; exact .inl ⟨.weak,u.own 1,rfl⟩
    · refine .inr ⟨?_,fun agree => ?_⟩
      · simp [StepOut.fail,syncEvs,meetEv,hs,hm]
      · rw [agree.site hs] at conflict; contradiction
  rintro _ ⟨s,u,hs,hm,h⟩ n o ins hit
  rw [arg]
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,hs,hm,History.meet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

theorem Role.warp (site : K.site m = pc) (arg : K.value m = fun _ => 0) :
    Role H t K m (Tile.warpSync (S.prog.env t) pc) := by
  subst pc
  refine .speaks rfl ?_ ?_
  · rw [arg]
    rintro _ ⟨s,u,hs,hm,h⟩
    refine ⟨⟨u.ins,?_,?_⟩,rfl⟩
    · rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv,hs,hm]
    rcases h with rfl|⟨rfl,conflict⟩
    · rw [← hm]; exact .inl ⟨.strong .acquire .cta,u.own 1,rfl⟩
    · refine .inr ⟨?_,fun agree => ?_⟩
      · simp [StepOut.fail,syncEvs,meetEv,hs,hm]
      · rw [agree.site hs] at conflict; contradiction
  rintro _ ⟨s,u,hs,hm,h⟩ n o ins hit
  rw [arg]
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,hs,hm,History.meet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Role.adjust
