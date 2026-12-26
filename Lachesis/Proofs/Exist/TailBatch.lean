import Proofs.Exist.Grant

/-!
# Completing a warp after synchronization

A lead lane which can finish its grant issues the extra arrival.
If it has to wait, the rest of its warp waits for that arrival.
The extra arrival therefore releases every lane's final wait.
-/

namespace Lachesis.Exist.Lane

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} {t : Th} {M : Mem L}

omit [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th] in
/-- Schedule the lead lane's grant first and then all waits, including
that lane's own wait. -/
theorem signal {us : List Th} {lead : Th} {l : L}
    (nd : us.Nodup) (hl : lead ∈ us) {first : List (List (Ev L))}
    (scan : Scan P.space M (rows first).flatten)
    (arr : ((rows first).flatten.foldl Effect.advance M l).2 = .arrived (us.length + 1))
    (keep : ∀ c j, (rows first).flatten.foldl Effect.advance M ((P.env c).bar j) = M ((P.env c).bar j))
    {accept : Th → List (List (Ev L)) → Prop}
    (post : accept lead (first ++ [[.acc ⟨[l], .read .weak (.wait (.reached (us.length + 1)))
      (.arrived (us.length + 1))⟩]]))
    (other : ∀ u ∈ us, u ≠ lead → accept u [[.acc ⟨[l], .read .weak (.wait (.reached (us.length + 1)))
      (.arrived (us.length + 1))⟩]]) :
    ∃ xs : Timeline Th L, Scan P.space M (Timeline.events xs) ∧
      PreservesBar P M ((Timeline.events xs).foldl Effect.advance M) ∧
      (∀ u ∈ us, ∃ ys, accept u ys ∧ Timeline.column xs u = rows ys) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  obtain ⟨xs,hs,eq,col⟩ := shared_wait (d := P.space) (e := .reached (us.length + 1)) nd (fun _ => .weak)
    (arrived arr) (by simp [Cond.eval])
  refine ⟨Timeline.atThread lead (rows first) ++ xs,?_,?_,?_,?_⟩
  · rw [Timeline.events_append,Timeline.events_at]
    exact scan.append hs
  · rw [Timeline.events_append,Timeline.events_at,List.foldl_append,eq]
    exact fun c j _ e => by rw [keep c j,e]
  · intro u hu
    rw [Timeline.column_append,Timeline.column_at,col,ite_eq_left hu]
    by_cases e : u = lead
    · subst u
      exact ⟨_,post,by simp [rows]⟩
    · exact ⟨_,other _ hu e,by simp [Ne.symm e]⟩
  · intro u hu
    have ne : lead ≠ u := by rintro rfl; exact hu hl
    rw [Timeline.column_append,Timeline.column_at,col,ite_eq_right ne,ite_eq_right hu]
    rfl

/-! ## Tail decision for a whole warp

The common waits are behind the warp. CTA barriers are batched across
warps elsewhere. Of the remaining instructions only cluster waits and
allocation can block. Their failed reads persist in any final memory
agreeing on the corresponding words. -/

variable {j : Duty}

def Ready (a : Cut P) (t lead : Th) (M : Mem L) : Duty → Prop
  | .immediate => True
  | .cluster => ∃ v, Mem.Read P.space M [(P.env t).round ((a.s t).clu / 2)] v ∧
      (Cond.reached (P.env t).cluSize).eval v = some true
  | .grant k => CanGrant P lead M k
  | .cta .. => False

theorem Ready.before {lead : Th} {N : Mem L} {zone : Set L}
    (typed : Typed P M) (ret : Retains P zone M N) (h : Ready a t lead N j) :
    Ready a t lead M j := by
  cases j with
  | immediate | cta => exact h
  | grant => exact CanGrant.before typed ret h
  | cluster =>
    obtain ⟨v,hr,yes⟩ := h
    refine ⟨v,hr.congr ?_,yes⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact ret.keep _ (.inr (.inl ⟨t,_,rfl⟩))

def Paused (P : Prog Th Cta Clu L R) (M : Mem L) (slot : L) (us : List Th)
    (accept : Th → List (List (Ev L)) → Prop) :=
  ∃ xs : Timeline Th L,
    let N := (Timeline.events xs).foldl Effect.advance M
    Scan P.space M (Timeline.events xs) ∧ Consumes P M N ∧
    (∀ l, ¬Mutable P l → N l = M l) ∧
    (∀ u ∈ us, ∃ ys i, accept u ys ∧ Timeline.column xs u = (rows ys).take i ∧
      ∀ Z, Retains P {slot} N Z → Stalled P.space Z ⟨ys,[]⟩ i) ∧
    (∀ u ∉ us, Timeline.column xs u = [])

theorem tails (geo : Basis P) {M : Mem L} (typed : Typed P M)
    (us : List Th) (nd : us.Nodup)
    (slot : ∀ u ∈ us, a.slot u = a.slot t)
    (peers : ∀ u ∈ us, (P.env u).peers (a.mask u) = us.length)
    (lead : Th) (hl : lead ∈ us) (unique : j ≠ .immediate → ∀ u ∈ us, (P.env u).leads = true ↔ u = lead)
    (arr : (M (a.slot t)).2 = .arrived us.length)
    (noncta : ∀ b k wait, j ≠ .cta b k wait)
    (accept : Th → List (List (Ev L)) → Prop)
    (tail : ∀ u ∈ us, Tail P (P.env u) (a.s u) (accept u) j) :
    (Ready a t lead M j → ∃ xs : Timeline Th L, Scan P.space M (Timeline.events xs) ∧
      PreservesBar P M ((Timeline.events xs).foldl Effect.advance M) ∧
      (∀ u ∈ us, ∃ ys, accept u ys ∧ Timeline.column xs u = rows ys) ∧
      (∀ u ∉ us, Timeline.column xs u = [])) ∧
    (¬Ready a t lead M j → Paused P M (a.slot t) us accept) := by
  cases j with
  | cta b k wait => exact (noncta b k wait rfl).elim
  | immediate =>
    refine ⟨fun _ => ?_,fun h => (h trivial).elim⟩
    let Q := fun (_ : Nat) (N : Mem L) => PreservesBar P M N
    let S := fun u zs => ∃ ys, accept u ys ∧ zs = rows ys
    have step (u) (hu : u ∈ us) (i : Nat) (N : Mem L) (hn : Q i N) :
        ∃ zs, S u zs ∧ Scan P.space N zs.flatten ∧ Q (i+1) (zs.flatten.foldl Effect.advance N) := by
      obtain ⟨ys,hp,scan,keep⟩ := tail _ hu N
      exact ⟨rows ys,⟨ys,hp,rfl⟩,scan,fun c b y e => keep c b y (hn c b y e)⟩
    exact visit nd (Q := Q) (fun _ _ _ e => e) step
  | cluster =>
    let env := P.env t
    let l := env.round ((a.s t).clu / 2)
    have use (u) (hu : u ∈ us) (v : Val) :
        accept u [[.acc ⟨[l],.read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) v⟩]] := by
      have h := tail _ hu v
      have warp := a.warp (slot u hu)
      obtain ⟨_,_,round,_⟩ := geo.shared u t warp
      rw [round,geo.cluSize warp.1,(a.sync (slot u hu)).2] at h
      exact h
    constructor
    · rintro ⟨v,hv,yes⟩
      obtain ⟨xs,hs,eq,col⟩ := shared_wait nd (fun _ => .strong .acquire .cluster) hv yes
      exact ⟨xs,hs,fun _ _ _ e => by rw [eq,e],fun u hu => ⟨_,use _ hu v,(col u).trans (ite_eq_left hu)⟩,
        fun u hu => (col u).trans (ite_eq_right hu)⟩
    · intro no
      obtain ⟨v,hv,fail⟩ := denied (d := P.space) (l := l) (e := .reached env.cluSize) no
      refine ⟨[],trivial,Consumes.same (fun _ _ => rfl),fun _ _ => rfl,?_,fun _ _ => rfl⟩
      intro u hu
      refine ⟨_,0,use _ hu v,rfl,?_⟩
      intro Z ret
      have eq : Z l = M l := ret.keep _ (.inr (.inl ⟨t,_,rfl⟩))
      have read : Mem.Read P.space Z [l] v := hv.congr (by simpa using eq.symm)
      exact ⟨_,v,rfl,rfl,by simp,read,fail⟩
  | grant k =>
    have unique := unique (by simp)
    have use := tail _ hl
    simp only [Tail,(unique _ hl).mpr rfl,ite_true] at use
    obtain ⟨done,stop⟩ := Lead.decideGrant geo typed use.1 use.2
    have eq : slotAt (P.env lead) (a.s lead) = a.slot t := slot _ hl
    have follower (u) (hu : u ∈ us) (ne : u ≠ lead) (v : Val) :
        accept u [[.acc ⟨[a.slot t], .read .weak (.wait (.reached (us.length + 1))) v⟩]] := by
      have h := tail _ hu
      simp only [Tail,last] at h
      have he : slotAt (P.env u) (a.s u) = a.slot t := slot _ hu
      rw [ite_eq_right ((unique _ hu).not.mpr ne),he,show (P.env u).peers (lineMask (P.env u) (a.s u)) = _ from peers _ hu] at h
      exact h v
    constructor
    · intro yes
      obtain ⟨ys,post,scan,keep⟩ := done yes
      let N := (rows ys).flatten.foldl Effect.advance M
      have he : (N (a.slot t)).2 = .arrived us.length := by
        have word := geo.words.1 t (a.mask t) (a.s t).meets
        exact (congrArg Prod.snd (keep _ word.1 (fun h => (geo.meeting t _ _).1 (.inr h)))).trans arr
      let increment := [Ev.acc ⟨[a.slot t],.rmw .weak .rendezvousArrive none (.arrived us.length)⟩]
      let first := ys ++ [increment]
      have step : Scan P.space M (rows first).flatten := by
        simp only [first,rows,List.map_append,List.flatten_append]
        exact scan.append ⟨Single.okRead (arrived he) rfl rfl,trivial⟩
      have after : (rows first).flatten.foldl Effect.advance M =
          N.put [a.slot t] (.arrived (us.length+1)) := by
        simp only [first,rows,List.map_append,List.flatten_append,List.foldl_append]
        rfl
      apply signal (P := P) (accept := accept) (l := a.slot t) nd hl step
      · rw [after]; simp [Mem.put]
      · intro c b
        have word := geo.words.2.1 c b
        have ne : (P.env c).bar b ≠ a.slot t := Ne.symm (geo.meet_bar t _ _ c b)
        rw [after,Mem.put,ite_eq_right (by simpa using ne)]
        exact keep _ word.1 (fun h => (geo.bar c b).1 (.inr h))
      · simpa [first,increment,List.append_assoc,announce,last,eq,show (P.env lead).peers (lineMask (P.env lead) (a.s lead)) = _ from peers _ hl] using
          post (.arrived us.length) (.arrived (us.length+1))
      · exact fun u hu ne => follower u hu ne _
    · intro no
      obtain ⟨ys,i,post,lt,scan,less,keep,wait⟩ := stop no
      let taken := (rows ys).take i
      let N := taken.flatten.foldl Effect.advance M
      refine ⟨Timeline.atThread lead taken,?_⟩
      dsimp only
      rw [Timeline.events_at]
      refine ⟨scan,less,keep,?_,?_⟩
      · intro u hu
        rw [Timeline.column_at]
        by_cases e : u = lead
        · subst u
          let rest := [announce (P.env lead) (a.s lead) .leftover,last (P.env lead) (a.s lead) .leftover]
          refine ⟨ys ++ rest,i,post _ _,?_,?_⟩
          · simp only [rows,List.map_append,ite_true]
            exact (List.take_append_of_le_length (by simpa [rows] using lt.le)).symm
          exact fun Z ret => (wait Z (ret.mono (Set.empty_subset _))).append rest
        · rw [ite_eq_right (Ne.symm e)]
          refine ⟨_,0,follower _ hu e (.arrived us.length),rfl,?_⟩
          intro Z ret
          have he : Z (a.slot t) = M (a.slot t) :=
            (ret.keep _ (.inl rfl)).trans (keep _ (geo.meeting t _ _).1)
          refine ⟨_,.arrived us.length,rfl,rfl,by simp,arrived ((congrArg Prod.snd he).trans arr),?_⟩
          simp [Op.withVal,Op.answers,Cond.eval]
      · intro u hu
        rw [Timeline.column_at,ite_eq_right (show lead ≠ u by rintro rfl; exact hu hl)]

end Lachesis.Exist.Lane
