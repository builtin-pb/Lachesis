import Proofs.Exist.TailTimeline
import Proofs.Kit.Loops

/-!
# The leader's allocation

The even leader has to find a base that fits the allocators' word. If it can,
it takes the units before testing the hand-over byte. A full byte can
stop it there. A later grant may consume more room, but cannot give
back room to a grant already blocked.
-/

namespace Lachesis.Exist.Lane

variable {Th Cta Clu L R : Type}
  {P : Prog Th Cta Clu L R} {t : Th} {M N : Mem L} {b k : Nat} {l : L}

/-- The allocators of `l` have room for `k` units. -/
def Room (M : Mem L) (l : L) (k : Nat) : Prop := (Cond.room k).eval (M l).2 = some true

theorem Room.before (typed : Typed P M) (less : Consumes P M N) (word : Allocator P l)
    (h : Room N l k) : Room M l k := by
  obtain ⟨s,hs⟩ := typed l word
  obtain ⟨s',hs',le⟩ := less l word s hs
  unfold Room at h ⊢
  rw [hs'] at h
  rw [hs]
  simp only [Cond.eval,Option.some.injEq,List.any_eq_true] at h ⊢
  exact h.imp fun b hb => ⟨hb.1,le _ _ hb.2⟩

private theorem Room.base (h : Room M l k) (size : k ≤ allocUnits) :
    ∃ s b, (M l).2 = .tmem s ∧ b + k ≤ allocUnits ∧ (Val.tmem s).fits b k := by
  unfold Room at h
  cases hv : (M l).2 <;> rw [hv] at h <;> simp only [Cond.eval,reduceCtorEq] at h
  rename_i s
  cases s with
  | nil => exact ⟨[],0,rfl,by omega,rfl⟩
  | cons x xs =>
    obtain ⟨b,_,hb⟩ := List.any_eq_true.mp (Option.some.inj h)
    refine ⟨_,b,rfl,?_,hb⟩
    simp only [Val.fits,List.all_cons,Bool.and_eq_true,TmemState.fits,decide_eq_true_eq] at hb
    exact hb.1.1.2

variable [DecidableEq L] [DecidableEq R]

/-- The hand-over byte passes the test `c` against 0. -/
def Passes (P : Prog Th Cta Clu L R) (M : Mem L) (l : L) (c : Cmp) : Prop :=
  ∃ v, Mem.Read P.space M [l] v ∧ (Cond.cmp c 8 false 0 false).eval v = some true

def CanGrant (P : Prog Th Cta Clu L R) (t : Th) (M : Mem L) (k : Nat) : Prop :=
  if (P.env t).side = 1 then ∀ p ∈ (P.env t).pair, Passes P M p.hand .ne
  else (∀ l ∈ (P.env t).alloc, Room M l k) ∧ ∀ p ∈ (P.env t).pair, Passes P M p.hand .eq

omit [DecidableEq L] [DecidableEq R] in
theorem CanGrant.before {zone : Set L} (typed : Typed P M) (ret : Retains P zone M N)
    (h : CanGrant P t N k) : CanGrant P t M k := by
  have hand {c} (h : ∀ p ∈ (P.env t).pair, Passes P N p.hand c) : ∀ p ∈ (P.env t).pair, Passes P M p.hand c :=
    fun p hp => (h p hp).imp fun _ h => ⟨h.1.congr (by simpa using ret.keep _ (.inr (.inr ⟨t,p,hp,rfl⟩))),h.2⟩
  unfold CanGrant at *
  split at h
  · rename_i odd
    rw [ite_eq_left odd]
    exact hand h
  · rename_i even
    rw [ite_eq_right even]
    exact ⟨fun l hl => (h.1 l hl).before typed ret.less ⟨t,hl⟩,hand h.2⟩

omit [DecidableEq L] in
theorem allocator_read {s : List TmemState} {d : L → Space} (h : (M l).2 = .tmem s) :
    Mem.Read d M [l] (.tmem s) := by
  rw [← h]
  exact Mem.read_obj (List.mem_singleton_self _) (by rw [h]; rfl)

private def take (M : Mem L) (l : L) (s : List TmemState) (b k : Nat) : Mem L :=
  M.put [l] (((Upd.alloc b k).eval (.tmem s)).getD (.tmem s))

omit [DecidableEq R] in
private theorem update_word {s : List TmemState} (hk : 0 < k) (hs : (M l).2 = .tmem s) (room : Room M l k)
    (h : (Val.tmem s).fits b k) :
    Effect.Ok P.space M (effect Empty.elim (⟨[l],.rmw .weak (.alloc b k) (some (.wait (.room k)))
      (.tmem s)⟩ : Access L Empty .thread)) ∧ Consumes P M (take M l s b k) := by
  refine ⟨⟨?_,fun _ => beq_iff_eq.mpr (hs ▸ room)⟩,?_⟩
  · intro v hv
    obtain rfl : Val.tmem s = v := Option.some.inj hv
    exact allocator_read hs
  · intro m _ u hu
    by_cases eq : m = l
    · subst m
      obtain rfl := Val.tmem.inj (hu.symm.trans hs)
      simpa only [take,Mem.put,List.mem_singleton,ite_true] using Occupancy.take hk h
    exact ⟨u,by simp [take,Mem.put,eq,hu],fun _ _ x => x⟩

/-- A grant can write the allocator and data, never a meeting word. -/
def Filled (P : Prog Th Cta Clu L R) (M : Mem L) (use : List (List (Ev L)) → Prop) : Prop :=
  ∃ ys, use ys ∧ Scan P.space M (rows ys).flatten ∧
    let N := (rows ys).flatten.foldl Effect.advance M
    ∀ l, P.space l = .res → ¬Allocator P l → N l = M l

/-- Only a wait for the hand-over byte can have work before it. -/
def Held (P : Prog Th Cta Clu L R) (M : Mem L) (use : List (List (Ev L)) → Prop) : Prop :=
  ∃ ys i, use ys ∧ i < ys.length ∧
    let es := ((rows ys).take i).flatten
    let N := es.foldl Effect.advance M
    Scan P.space M es ∧ Consumes P M N ∧ (∀ l, ¬Mutable P l → N l = M l) ∧
      ∀ Z, Retains P ∅ N Z → Stalled P.space Z ⟨ys,[]⟩ i

variable {use : List (List (Ev L)) → Prop}

omit [DecidableEq R] in
private theorem Held.now {ys : List (List (Ev L))} (hy : use ys) (ne : ys ≠ [])
    (wait : ∀ Z, Retains P ∅ M Z → Stalled P.space Z ⟨ys,[]⟩ 0) :
    Held P M use := by
  exact ⟨ys,0,hy,List.length_pos_iff.mpr ne,trivial,Consumes.same (fun _ _ => rfl),
    fun _ _ => rfl,wait⟩

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

private theorem serve_told (fit : Basis P) (word : Hand P l) {ld : List L}
    (dest : ∀ x ∈ ld, P.space x ≠ .res)
    (choose : ∀ h : Val, use [test l .ne h, publish ld (h.loaded 1 0 - 1), put l 0]) :
    (Passes P M l .ne → Filled P M use) ∧ (¬Passes P M l .ne → Held P M use) := by
  constructor
  · rintro ⟨b,hb,ne⟩
    refine ⟨_,choose b,⟨⟨?_,fun _ => beq_iff_eq.mpr ne⟩,Single.okWrite rfl rfl,
      Single.okWrite rfl rfl,trivial⟩,?_⟩
    · intro v hv
      obtain rfl : b = v := Option.some.inj hv
      exact hb
    · intro _ x res _
      have nx : x ≠ l := by rintro rfl; exact Space.noConfusion (res.symm.trans (fit.hand word))
      have nd : x ∉ ld := fun hx => dest x hx res
      change ((M.put ld _).put [l] _ x) = M x
      simp [Mem.put,nx,nd]
  · intro no
    obtain ⟨v,read,fail⟩ := denied no
    refine Held.now (choose v) (by simp) ?_
    intro Z ret
    exact ⟨_,v,rfl,rfl,by simp,read.congr (by simpa using (ret.keep _ (.inr (.inr word))).symm),fail⟩

private theorem serve_take (fit : Basis P) (typed : Typed P M) {ld : List L}
    (word : (P.env t).alloc = some l) (even : (P.env t).side ≠ 1) (size : 0 < k ∧ k ≤ allocUnits)
    (data : ∀ x ∈ ld, P.space x ≠ .res)
    (choose : ∀ b, b + k ≤ allocUnits → ∃ cs, (∀ x ∈ cs, Cell P x) ∧
      ∀ v u h : Val, ((Cond.room k).eval v = some true → v.fits b k) →
        use ([[grantWord l b k v],mark cs b k u] ++ handed (P.env t) h (b+1) ++ [publish ld b])) :
    (CanGrant P t M k → Filled P M use) ∧ (¬CanGrant P t M k → Held P M use) := by
  have al : Allocator P l := ⟨t,word⟩
  simp only [CanGrant,even,ite_false,word,Option.mem_some_iff,forall_eq']
  by_cases room : Room M l k
  swap
  · refine ⟨fun h => (room h.1).elim,fun _ => ?_⟩
    obtain ⟨cs,_,make⟩ := choose 0 (by simpa using size.2)
    refine Held.now (make .leftover .leftover .leftover (by simp [Cond.eval])) (by simp) ?_
    intro Z ret
    obtain ⟨s,hs⟩ := ret.less.typed typed l al
    refine ⟨_,.tmem s,rfl,rfl,by simp,allocator_read hs,?_⟩
    exact beq_eq_false_iff_ne.mpr fun yes => room (Room.before typed ret.less al (show _ = _ by rw [hs]; exact yes))
  obtain ⟨s,b,hs,bound,f⟩ := room.base size.2
  obtain ⟨cs,cell,make⟩ := choose b bound
  obtain ⟨ok,less⟩ := update_word (P := P) size.1 hs room f
  let A := take M l s b k
  obtain ⟨u,read⟩ := Mem.read_exists P.space A cs
  let ys := [[grantWord l b k (.tmem s)],mark cs b k u]
  let N := (rows ys).flatten.foldl Effect.advance M
  have body (h) : use (ys ++ handed (P.env t) h (b+1) ++ [publish ld b]) := make _ _ _ fun _ => f
  have scan : Scan P.space M (rows ys).flatten := ⟨ok,Single.okRead read rfl rfl,trivial⟩
  have keep (x) (hn : ¬Mutable P x) : N x = M x := by
    have nl : x ≠ l := by rintro rfl; exact hn (.inr al)
    have nc : x ∉ cs := fun i => hn (.inl (cell _ i))
    change A.put cs _ x = M x
    simp [A,take,Mem.put,nl,nc]
  have away (x) (res : P.space x = .res) (no : ¬Allocator P x) : ¬Mutable P x ∧ x ∉ ld :=
    ⟨fun h => h.elim (fun hc => Space.noConfusion (res.symm.trans hc)) no,fun hx => data x hx res⟩
  cases pair : (P.env t).pair with
  | none =>
    have eq (h) : ys ++ handed (P.env t) h (b+1) ++ [publish ld b] = ys ++ [publish ld b] := by simp [handed,pair]
    simp only [eq] at body
    refine ⟨fun _ => ⟨_,body .leftover,?_,?_⟩,fun no => (no ⟨room,by simp⟩).elim⟩
    · rw [rows,List.map_append,List.flatten_append]
      exact scan.append ⟨Single.okWrite rfl rfl,trivial⟩
    · intro _ x res no
      obtain ⟨nm,nd⟩ := away x res no
      change N.put ld _ x = M x
      rw [Mem.put,ite_eq_right nd,keep x nm]
  | some p =>
    have word : Hand P p.hand := ⟨t,p,pair,rfl⟩
    have steady := keep _ (fit.separate (.inr word))
    have eq (h) : ys ++ handed (P.env t) h (b+1) ++ [publish ld b] =
        ys ++ [test p.hand .eq h,put p.hand (b+1),publish ld b] := by simp [handed,pair]
    simp only [eq] at body
    simp only [Option.mem_some_iff,forall_eq']
    constructor
    · rintro ⟨_,h,read,yes⟩
      refine ⟨_,body h,?_,?_⟩
      · rw [rows,List.map_append,List.flatten_append]
        exact scan.append ⟨⟨by
          intro z hz
          obtain rfl : h = z := Option.some.inj hz
          exact read.congr (by simpa using steady.symm),fun _ => beq_iff_eq.mpr yes⟩,Single.okWrite rfl rfl,
          Single.okWrite rfl rfl,trivial⟩
      · intro _ x res no
        obtain ⟨nm,nd⟩ := away x res no
        have nh : x ≠ p.hand := by rintro rfl; exact Space.noConfusion (res.symm.trans (fit.hand word))
        change ((N.put [p.hand] _).put ld _ x) = M x
        rw [Mem.put,ite_eq_right nd,Mem.put,ite_eq_right (by simpa using nh),keep x nm]
    · intro no
      obtain ⟨h,read,fail⟩ := denied fun read => no ⟨room,read⟩
      refine ⟨_,2,body h,by simp [ys],scan,less.trans (Consumes.same ?_),keep,?_⟩
      · intro x hx
        have nc : x ∉ cs := fun i => Space.noConfusion ((fit.alloc hx).symm.trans (cell x i))
        change A.put cs _ x = A x
        simp [Mem.put,nc]
      · intro Z ret
        exact ⟨_,h,rfl,rfl,by simp,read.congr
          (by simpa using ((ret.keep _ (.inr (.inr word))).trans steady).symm),fail⟩

/-- The lead lane returns exactly when the current states permit it.
If it cannot return, keep just the prefix before its failed test. -/
theorem Lead.decideGrant (fit : Basis P) (typed : Typed P M) (size : 0 < k ∧ k ≤ allocUnits)
    (lead : Lead P (P.env t) k use) :
    (CanGrant P t M k → Filled P M use) ∧ (¬CanGrant P t M k → Held P M use) := by
  cases lead with
  | take word even data choose => exact serve_take fit typed word even size data choose
  | told pair odd dest choose =>
    simpa [CanGrant,odd,pair] using serve_told (M := M) fit ⟨t,_,pair,rfl⟩ dest choose

end Lachesis.Exist.Lane
