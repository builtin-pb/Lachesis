import Kernels.AllReduce.Push.Plan
import Kernels.AllReduce.CountApart

/-! # The push and the early start

Every listed action has a strictly greater position than every action to its left. In the first block any trigger follows the release, since all the records through the release are explicit. An exited thread has a trigger in its completed prefix. -/

namespace Lachesis.AllReduce
open Front Exec

theorem Track.Path.ordered {e : Env Reg Location} {good : Record → Prop}
    {T : Track e good} {i j : Nat} {rs : Actions} (p : T.Path i j rs) :
    rs.Pairwise (fun a b => a.1 < b.1) := by
  induction p with
  | nil => simp
  | silent _ _ _ ih => exact ih
  | act q _ _ ih =>
    rw [List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    rintro ⟨_,_⟩ ha y hy
    obtain rfl := List.mem_singleton.mp hy
    exact (q.record ha).2.1

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t}
    {j r n x y u i k : Nat} {g : H.E}

/-- A recorded exit is the last step in the walk, even if the walk was extended beyond the prefix. -/
theorem History.Prefix.exit_at_end (P : H.Prefix t) (ha : P.Aligned)
    (he : H.X.ev g = .own t (t,i) k .exit) {m l : Nat} {rs : Actions}
    (w : P.toTrack.Walk 0 l (S.prog.env t).code.length m [] rs) : i+1 = l := by
  have hi := P.seen ha he
  have lt := hi.trans_le (P.upper w)
  obtain ⟨p,eq,hr,_⟩ := H.exit_pos he
  obtain rfl : i = p := (Prod.mk.inj eq).2
  have h := Option.some.inj (((P.agree _ hi).symm).trans hr)
  by_contra ne
  have live := (w.path.at_step (k := i+1) (Nat.zero_le _) (by omega)).1
  rcases P.next i (P.running _ hi) with valid|fail
  · exact live ((valid.rare (k := 0) (st := [.exit]) (by rw [h]; rfl)).1 (by simp))
  · rw [h] at fail
    rcases fail.record with h|⟨_,q,_,_,h⟩
    · cases h
    · have last := congrArg (fun a => a.own.getLast?) h
      simp [StepOut.fail] at last

namespace Push.Plan
variable (K : Plan P j r n x y u)
include K

private theorem listed {a} (mem : (i,a) ∈ before (S := S) t.1 C j r x y u K.w K.v K.z K.first) :
    P.recd i = a :=
  (K.walk.path.record (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ mem))))).2.2

theorem grid : P.recd (entry t.1.val+11) = ⟨[[.asyncWait .grid]],[]⟩ := by
  apply K.listed
  simp only [before,List.mem_append,Push.grid,List.mem_cons]
  exact .inl (.inl (.inl (.inl (.inl (.inr (.inr (.inl trivial)))))))

theorem controls :
    P.recd (turnAt t.1.val x y+4) = readVec (heapVec t.1.val 8 0 4 4) .weak K.w.first.told ∧
    P.recd (turnAt t.1.val x y+5) = readVec (heapVec t.1.val 8 16 4 2) .weak K.w.lengths.told := by
  constructor <;> apply K.listed <;> simp only [before,List.mem_append,turnReads,List.mem_cons]
  · exact .inl (.inl (.inl (.inr (.inr (.inr (.inl trivial))))))
  · exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl trivial)))))))

theorem announced (ha : P.Aligned) (he : H.X.ev g = .own t (t,i) k .exit) :
    ∃ w q k' first, H.X.ev w = .own t q k' (.launchDependents first) := by
  have eq := P.exit_at_end ha he K.walk
  have ht := K.through
  have last := K.order
  have h : P.recd (triggerAt C r x (128*y+u) K.w K.z) = ⟨[[.launchDependents K.first]],[]⟩ := by
    apply K.listed
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨w,hw⟩ := P.earlier ha he h (b := 0) (y := .launchDependents K.first)
    ⟨0,rfl⟩ (.inl (by omega))
  exact ⟨w,_,_,K.first,hw⟩

theorem fenced (ha : P.Aligned) (hx : x = 0) (hy : y = 0)
    (he : H.X.ev g = .own t (t,i) k (.launchDependents true)) :
    ∃ f q k', H.X.ev f = .own t q k' (.fence (.thread .release .gpu)) ∧
      H.PastGrid f ∧ H.X.po f g := by
  let a := admission t.1.val ++ Push.grid (S := S) t.1 (entry t.1.val) ++ release (entry t.1.val+12) x y
  let b := turnReads (S := S) t.1 C r (turnAt t.1.val x y) K.w ++
    shardReads (S := S) t.1 C j r x (128*y+u) (turnAt t.1.val x y+15) K.v ++
    send t.1.val C r x (K.w.shard x r (128*y+u)) K.z K.v ++
    trigger (triggerAt C r x (128*y+u) K.w K.z) K.first ++ K.clr ++ K.sums ++ K.clr' ++
    [(K.last,⟨[[.exit]],[]⟩)]
  have run : P.toTrack.Walk 0 (K.last+1) (S.prog.env t).code.length 0 [] (a ++ b) := by
    simpa only [a,b,before,List.append_assoc] using K.walk
  have mem : (entry t.1.val+15,⟨[[.fence (.thread .release .gpu)]],[]⟩) ∈ a := by
    apply List.mem_append_right
    rw [release,ite_eq_left (And.intro hx hy)]
    exact List.mem_singleton_self _
  obtain ⟨here,act⟩ := P.observed ha he run
  have lt : entry t.1.val+15 < i := by
    rcases List.mem_append.mp here with h|h
    · obtain ⟨stage,hs,hm⟩ := act.mem
      simp only [a,admission,Push.grid,release,ite_eq_left (And.intro hx hy),List.mem_append] at h
      rcases h with ((ad|gr)|fr)
      · split at ad
        · simp at ad
        · rw [(Prod.mk.inj (List.mem_singleton.mp ad)).2] at hs
          obtain rfl := List.mem_singleton.mp hs
          simp at hm
      · rcases List.mem_cons.mp gr with e|e
        · rw [(Prod.mk.inj e).2] at hs
          obtain rfl := List.mem_singleton.mp hs
          simp at hm
        · rw [(Prod.mk.inj (List.mem_singleton.mp e)).2] at hs
          obtain rfl := List.mem_singleton.mp hs
          simp at hm
      · rw [(Prod.mk.inj (List.mem_singleton.mp fr)).2] at hs
        obtain rfl := List.mem_singleton.mp hs
        simp at hm
    · exact (List.pairwise_append.mp run.path.ordered).2.2 _ mem _ h
  have fr := (run.path.record (List.mem_append_left _ mem)).2.2
  obtain ⟨f,hf⟩ := P.earlier ha he fr (b := 0) (y := .fence (.thread .release .gpu)) ⟨0,rfl⟩ (.inl lt)
  obtain ⟨w,hw⟩ := P.earlier ha hf K.grid (b := 0) (y := .asyncWait .grid) ⟨0,rfl⟩ (.inl (by omega))
  exact ⟨f,_,_,hf,⟨w,t,_,_,hw,.inl (H.po hw hf (.inl (by omega)))⟩,H.po hf he (.inl lt)⟩

end Push.Plan

namespace History

abbrev PushPlans (path : ∀ t, H.Prefix t) :=
  ∀ t : S.Thread, t.1.val % 16 < 8 →
    let n := C.rows.getD (t.1.val/16) 0
    Push.Plan (path t) (t.1.val/16) (t.1.val%8) n (t.2.1.val%n) (t.2.1.val/n) t.2.2.val

theorem released_of_push (path : ∀ t, H.Prefix t)
    (aligned : ∀ t, (path t).Aligned) (K : PushPlans path) : H.Released where
  exit := by
    intro t e q k ht _ he
    obtain ⟨i,_,rfl,_⟩ := H.own he
    exact (K t ht).announced (aligned t) he
  fence := by
    intro t g q k ht first he
    obtain ⟨i,_,rfl,_⟩ := H.own he
    apply (K t ht).fenced (aligned t) _ _ he
    · simp [first]
    · simp [first]

end History
end Lachesis.AllReduce
