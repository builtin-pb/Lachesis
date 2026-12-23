import Proofs.Snapshot.Fp8Gemm.Grant.Handle

/-! # The records that give Tensor Memory back

One lane of each CTA relinquishes the allocation permit after the last commit and frees all its CTA's columns at the end;
every lane may wait for the other CTA to have done so. -/
namespace Lachesis.Gemm.Grant
open Front Project Flow Prog

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog program) t
local notation "U" => Fin.val (Prod.fst t)

/-- The events after the rendezvous: the performing lane's, then a lane's wait for the peer CTA, if it takes one. -/
def closing (m : Nat) (lead : Bool) (own : List (Ev Loc)) (done : Cond) (blk : Bool) (w : Val) : List (List (Ev Loc)) :=
  (if lead then [own] else []) ++ if blk then [[.acc ⟨[.alloc m],.read .weak (.wait done) w⟩]] else []

def free (u : Nat) (x y : Val) : List (Ev Loc) :=
  [.acc ⟨[.alloc u],.rmw .weak (.dealloc 0 16) none x⟩,.acc ⟨cells u,.rmw .weak (.dealloc 0 16) none y⟩]

def quit (u : Nat) (x : Val) : List (Ev Loc) := [.acc ⟨[.alloc u],.rmw .weak .relinquish none x⟩]

include h in
theorem waits_peer (blk : Bool) (o : Cond) (w : Val) : (Eₜ).peerWait (.alloc U) blk o w =
    if blk then [[.acc ⟨[.alloc (mate ℓ U)],.read .weak (.wait o) w⟩]] else [] := by
  have other := (paired h (t := t)).other
  simp only [Env.peerWait,pair (t := t),Option.bind_some,other]
  rfl

omit h in
/-- The free's record in any environment with a CTA's allocator and its peer. -/
theorem free_record {e : Env Nat Loc} {u m a' n' k : Nat} {x' n : Src Nat} (al : e.alloc = some (.alloc u))
    (peer : ∀ blk o w, e.peerWait (.alloc u) blk o w = if blk then [[.acc ⟨[.alloc m],.read .weak (.wait o) w⟩]] else [])
    (hx : s.val e x' = some a') (hn : s.val e n = some n') (units : nUnits n' = some k) (run : Took e s (.dealloc x' n) r z) :
    ((∃ i, r = ⟨[[meetEv e s (Nat.pair n' a') i]],[]⟩) ∧ z.fault = true) ∨ ∃ mt x y blk w cs,
      (e.leads = true → e.span a' tmemLanes (unitCols*k) = some cs) ∧ r = ⟨syncEvs e s (Nat.pair n' a') false mt ++
        closing m e.leads [.acc ⟨[.alloc u],.rmw .weak (.dealloc a' k) none x⟩,.acc ⟨cs,.rmw .weak (.dealloc a' k) none y⟩]
          (.freed a' k) blk w,[]⟩ ∧ z = {s with meets := s.meets+1}.adv := by
  obtain ⟨⟨mt,x,y,w,blk⟩,step⟩ := run
  simp only [Instr.step,hx,hn,units,al,Option.bind_eq_bind,Option.bind_some,peer] at step
  obtain ⟨rest,go,fin⟩ := tcStep_cases step
  rcases fin with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  swap; · exact .inl ⟨⟨_,rfl⟩,rfl⟩
  right
  unfold closing
  cases lead : e.leads with
  | true =>
    simp only [lead,ite_true,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at go
    obtain ⟨cs,span,rfl⟩ := go
    exact ⟨mt,x,y,blk,w,cs,fun _ => span,by simp,rfl⟩
  | false =>
    simp only [lead,Bool.false_eq_true,ite_false,Option.some.injEq] at go
    subst go
    exact ⟨mt,x,y,blk,w,[],nofun,by simp,rfl⟩

include h in
/-- The free of this kernel, from any address. -/
theorem freed_from {x n : Src Nat} {a' : Nat} (hx : s.val Eₜ x = some a') (hn : s.val Eₜ n = some 512) (run : Took Eₜ s (.dealloc x n) r z) :
    ((∃ i, r = ⟨[[meetEv Eₜ s (Nat.pair 512 a') i]],[]⟩) ∧ z.fault = true) ∨ ∃ mt x y blk w cs,
      (t.2.val % 32 = 0 → (Eₜ).span a' tmemLanes (unitCols*16) = some cs) ∧ r = ⟨syncEvs Eₜ s (Nat.pair 512 a') false mt ++
        closing (mate ℓ U) (t.2.val % 32 == 0) [.acc ⟨[.alloc U],.rmw .weak (.dealloc a' 16) none x⟩,.acc ⟨cs,.rmw .weak (.dealloc a' 16) none y⟩]
          (.freed a' 16) blk w,[]⟩ ∧ z = {s with meets := s.meets+1}.adv := by
  have := free_record (u := U) (m := mate ℓ U) rfl (waits_peer h) hx hn (k := 16) rfl run
  rw [leads (h := h)] at this
  simp only [decide_eq_true_eq] at this
  exact this

include h in
theorem freed {x n : Src Nat} (hx : s.val Eₜ x = some 0) (hn : s.val Eₜ n = some 512) (run : Took Eₜ s (.dealloc x n) r z) :
    ((∃ i, r = ⟨[[meetEv Eₜ s (Nat.pair 512 0) i]],[]⟩) ∧ z.fault = true) ∨ ∃ mt x y blk w, r = ⟨syncEvs Eₜ s (Nat.pair 512 0) false mt ++
      closing (mate ℓ U) (t.2.val % 32 == 0) (free U x y) (.freed 0 16) blk w,[]⟩ ∧ z = {s with meets := s.meets+1}.adv := by
  refine (freed_from h hx hn run).imp_right ?_
  rintro ⟨mt,x,y,blk,w,cs,span,rfl,rfl⟩
  refine ⟨mt,x,y,blk,w,?_,rfl⟩
  by_cases lead : t.2.val % 32 = 0
  · rw [show cs = cells U from Option.some.inj ((span lead).symm.trans (locate_span ℓ program t.1 t.2 le_rfl le_rfl))]; rfl
  simp [closing,lead]

include h in
theorem quits (run : Took Eₜ s .relinquish r z) :
    ((∃ i, r = ⟨[[meetEv Eₜ s 0 i]],[]⟩) ∧ z.fault = true) ∨ ∃ mt x blk w, r = ⟨syncEvs Eₜ s 0 false mt ++
      closing (mate ℓ U) (t.2.val % 32 == 0) (quit U x) .relinquished blk w,[]⟩ ∧ z = {s with meets := s.meets+1}.adv := by
  obtain ⟨⟨mt,x,w,blk⟩,step⟩ := run
  have al : (Eₜ).alloc = some (.alloc U) := rfl
  simp only [Instr.step,al,Option.bind_eq_bind,Option.bind_some,waits_peer h] at step
  obtain ⟨rest,go,fin⟩ := tcStep_cases step
  rcases fin with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  swap; · exact .inl ⟨⟨_,rfl⟩,rfl⟩
  right
  refine ⟨mt,x,blk,w,?_,rfl⟩
  congr 2
  rw [leads (h := h)] at go
  unfold closing
  by_cases lead : t.2.val % 32 = 0
  · simp only [lead,decide_true,ite_true,Option.some.injEq] at go
    subst go
    simp [lead,quit]
  simp only [lead,decide_false,Bool.false_eq_true,ite_false,Option.some.injEq] at go
  subst go
  simp [lead]

end Lachesis.Gemm.Grant
