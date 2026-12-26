import Proofs.Exist.LaneCore
import Proofs.Exist.Timeline
import Proofs.Exist.Meetings

/-!
# Timelines for the stages of a meeting

Visit each participant once, maintaining a memory invariant indexed by
the number already served. When all take the same successful wait the
memory stays fixed throughout.
-/

namespace Lachesis.Exist.Lane

section Stages

variable {T L : Type} [DecidableEq L] [DecidableEq T] {d : L → Space} {M : Mem L} {us : List T}

theorem visit (nd : us.Nodup) {Q : Nat → Mem L → Prop} (start : Q 0 M)
    {P : T → List (List (Effect L)) → Prop}
    (choose : ∀ u ∈ us, ∀ i (N : Mem L), Q i N → ∃ ys, P u ys ∧ Scan d N ys.flatten ∧
      Q (i+1) (ys.flatten.foldl Effect.advance N)) :
    ∃ xs : Timeline T L, Scan d M (Timeline.events xs) ∧
      Q us.length ((Timeline.events xs).foldl Effect.advance M) ∧
      (∀ u ∈ us, P u (Timeline.column xs u)) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  induction us generalizing Q M with
  | nil => exact ⟨[],trivial,start,by simp,by simp [Timeline.column]⟩
  | cons t us ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp choose
    obtain ⟨ys,hp,step,hnext⟩ := head 0 M start
    obtain ⟨xs,scan,final,ins,out⟩ := ih nd (Q := fun i => Q (i+1)) hnext
      (fun u hu i => tail u hu (i+1))
    refine ⟨Timeline.atThread t ys ++ xs,?_,?_,?_,?_⟩
    · rw [Timeline.events_append,Timeline.events_at]
      exact step.append scan
    · rw [Timeline.events_append,Timeline.events_at,List.foldl_append]
      exact final
    · intro u hu
      rw [Timeline.column_append,Timeline.column_at]
      rcases List.mem_cons.mp hu with rfl | hu
      · simpa [out _ ht] using hp
      · have ne : t ≠ u := by rintro rfl; exact ht hu
        simpa [ne] using ins u hu
    · intro u hu
      obtain ⟨ne,off⟩ : u ≠ t ∧ u ∉ us := by simpa using hu
      rw [Timeline.column_append,Timeline.column_at,ite_eq_right (Ne.symm ne),out _ off]
      rfl

theorem shared_wait (nd : us.Nodup) {l : L} {v : Val} {e : Cond} (ord : T → Strength Rd)
    (hr : Mem.Read d M [l] v) (ok : e.eval v = some true) :
    ∃ xs : Timeline T L, Scan d M (Timeline.events xs) ∧
      (Timeline.events xs).foldl Effect.advance M = M ∧
      ∀ u, Timeline.column xs u = if u ∈ us then
        rows [[Ev.acc ⟨[l], .read (ord u) (.wait e) v⟩]] else [] := by
  let ys := fun u => rows [[Ev.acc ⟨[l], .read (ord u) (.wait e) v⟩]]
  have scan (u) : Scan d M (ys u).flatten := by
    refine ⟨⟨?_,fun _ => beq_iff_eq.mpr ok⟩,trivial⟩
    intro y hy
    obtain rfl : v = y := Option.some.inj hy
    exact hr
  obtain ⟨xs,hs,eq,inside,out⟩ := visit (d := d) nd (Q := fun _ N => N = M) rfl
    (P := fun u zs => zs = ys u) (by
      rintro u _ _ _ rfl
      exact ⟨ys u,rfl,scan u,rfl⟩)
  refine ⟨xs,hs,eq,fun u => ?_⟩
  split
  · exact inside u (by assumption)
  · exact out u (by assumption)

omit [DecidableEq L] in
theorem arrived {l : L} {n : Nat} (h : (M l).2 = .arrived n) :
    Mem.Read d M [l] (.arrived n) := by
  rw [← h]
  exact Mem.read_obj (List.mem_singleton_self _) (by rw [h]; rfl)

theorem denied {l : L} {e : Cond}
    (no : ¬∃ v, Mem.Read d M [l] v ∧ e.eval v = some true) :
    ∃ v, Mem.Read d M [l] v ∧ (e.eval v == some true) = false := by
  obtain ⟨v,hv⟩ := Mem.read_exists d M [l]
  exact ⟨v,hv,Bool.eq_false_iff.mpr (fun yes => no ⟨_,hv,beq_iff_eq.mp yes⟩)⟩

end Stages

/-! ## Synchronizing a list of lanes

Every participant issues its arrival before any checks the count. The
lane ordering argument works even when strengths differ. A missing lane
leaves every participant at its first wait. -/

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} {t : Th}

omit [Inhabited L] in
private theorem arrivals {d : L → Space} {T : Type} [DecidableEq T] {us : List T} {l : L} {M : Mem L}
    (nd : us.Nodup) (arr : (M l).2 = .arrived 0) (ord : T → Bool) :
    ∃ xs : Timeline T L,
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan d M (Timeline.events xs) ∧ (∀ m, m ≠ l → N m = M m) ∧
      (N l).2 = .arrived us.length ∧
      (∀ u ∈ us, ∃ v, Timeline.column xs u = rows [[Ev.acc ⟨[l],
        .rmw (if ord u then .strong (.relaxed,.release) .cta else .weak) .rendezvousArrive none v⟩]]) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  let Q := fun (i : Nat) (N : Mem L) =>
    (∀ m, m ≠ l → N m = M m) ∧ (N l).2 = .arrived i
  let first := fun u v => rows [[Ev.acc ⟨[l],
    .rmw (if ord u then .strong (.relaxed,.release) .cta else .weak) .rendezvousArrive none v⟩]]
  have step (u) (_ : u ∈ us) (i : Nat) (N : Mem L) (hn : Q i N) :
      ∃ zs, (∃ v, zs = first u v) ∧ Scan d N zs.flatten ∧ Q (i+1) (zs.flatten.foldl Effect.advance N) := by
    refine ⟨first u (.arrived i),⟨_,rfl⟩,⟨Single.okRead (arrived hn.2) rfl rfl,trivial⟩,?_⟩
    change Q (i+1) (N.put [l] (.arrived (i+1)))
    exact ⟨fun m ne => by simp [Mem.put,ne,hn.1 m ne],by simp [Mem.put]⟩
  obtain ⟨xs,scan,ok,inside,out⟩ := visit nd (Q := Q) ⟨fun _ _ => rfl,arr⟩
    (P := fun u zs => ∃ v, zs = first u v) step
  exact ⟨xs,scan,ok.1,ok.2,inside,out⟩

theorem sync_batch {M : Mem L}
    {us : List Th} (nd : us.Nodup) (slot : ∀ u ∈ us, a.slot u = a.slot t)
    {p : Nat} (peers : ∀ u ∈ us, (P.env u).peers (a.mask u) = p)
    (hlen : us.length ≤ p) (arr : (M (a.slot t)).2 = .arrived 0)
    (x : Th → Nat) (ins : Th → Offers) (ord : Th → Bool) :
    ∃ xs : Timeline Th L,
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan P.space M (Timeline.events xs) ∧ (∀ l, l ≠ a.slot t → N l = M l) ∧
      (N (a.slot t)).2 = .arrived us.length ∧
      (∀ u ∈ us, ∃ v w,
        let ys := syncEvs (P.env u) (a.s u) (a.mask u) (x u) (ord u) (answer (ins u) v w)
        (us.length = p → Timeline.column xs u = rows ys) ∧
        (us.length < p → Timeline.column xs u = (rows ys).take 1 ∧
          ∀ Z : Mem L, Z (a.slot t) = N (a.slot t) → Stalled P.space Z ⟨ys,[]⟩ 1)) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  obtain ⟨xs,scan,keep,count,first,out⟩ := arrivals (d := P.space) nd arr ord
  have loc (u) (hu : u ∈ us) :
      (P.env u).meet (a.mask u) (a.s u).meets = a.slot t := slot u hu
  let sem := fun u => if ord u then (Strength.strong .acquire .cta : Strength Rd) else .weak
  rcases hlen.eq_or_lt with rfl | lt
  · obtain ⟨ys,hs,eq,col⟩ := shared_wait (d := P.space) (e := .reached us.length) nd sem
      (arrived count) (by simp [Cond.eval])
    refine ⟨xs ++ ys,?_⟩
    dsimp only
    rw [Timeline.events_append,List.foldl_append,eq]
    refine ⟨scan.append hs,keep,count,?_,?_⟩
    · intro u hu
      obtain ⟨v,hv⟩ := first u hu
      refine ⟨v,.arrived us.length,?_⟩
      dsimp only [syncEvs]
      rw [loc u hu,peers u hu,Timeline.column_append,hv,col,ite_eq_left hu]
      exact ⟨fun _ => rfl,fun h => (lt_irrefl _ h).elim⟩
    · intro u hu
      rw [Timeline.column_append,out _ hu,col,ite_eq_right hu]
      rfl
  · refine ⟨xs,scan,keep,count,?_,out⟩
    intro u hu
    obtain ⟨v,hv⟩ := first u hu
    refine ⟨v,.arrived us.length,?_⟩
    dsimp only [syncEvs]
    rw [loc u hu,peers u hu,hv]
    refine ⟨fun h => (lt.ne h).elim,fun _ => ⟨rfl,?_⟩⟩
    intro Z he
    refine ⟨_,.arrived us.length,rfl,rfl,by simp,arrived ((congrArg Prod.snd he).trans count),?_⟩
    simp [Op.withVal,Op.answers,Cond.eval,Nat.not_le.mpr lt]

end Lachesis.Exist.Lane
