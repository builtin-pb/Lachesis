import Proofs.Snapshot.Fp8Gemm.Accum.Ledger

/-! # Every reuse waits for its credit, and every record is the word's update or query

A commit follows its lane's wait for an empty accumulator, which every epilogue lane of the pair answered after its own
wait for the commit a lap earlier. A give-back follows its lane's wait for that commit. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Prologue
open Inputs (group lead)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {u : Fin ℓ.nctas} {win : Nat → Nat → Fin 32}
  {x : Actor} {t : Thread ℓ} {i j k m n : Nat} {e f q : E} {w : Word} {r : Fin 4} {p : Fin 2} {s : Fin 4}
local notation "T" => place h u
local notation "B" => ledger v u win

/-- The election's facts about a cluster's MMA lanes. -/
structure Team (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32) : Prop extends Workers v u win where
  votes : ∀ t, InCluster ℓ u t → View.assigned t .mma → ℓ.clusters.rank t.1 % 2 = 0 → Voted v t

/-- The order and scope of each word's waits. -/
def Word.waits : Word → Rd × Scope
  | .full .. => (.acquire,.cta)
  | .empty .. => (.relaxed,.cluster)
  | .close _ => (.acquire,.cluster)

theorem Polls.event {o : Rd} {sc : Scope} {ls : List Loc} {b' : Bool} (ask : Polls (runs t) k o sc ls b')
    (pos : v.name q = .own t k 1 0) : ∃ z, G.ev q = .own t (t,k) 1 (.acc ⟨ls,.read (.strong o sc) (.wait (.parity b')) z⟩) := by
  have row := List.getElem?_eq_getElem (v.index.record (e := q) (t := t) (i := k) (by rw [pos]; rfl))
  obtain ⟨_,z,eq⟩ := ask row
  exact ⟨z,v.index.own pos row (by rw [eq]; rfl)⟩

theorem turn_slot (s : Fin 4) (n : Nat) : slot (turn s n) = s.val ∧ turn s n/4 = n := by
  unfold slot turn; omega

theorem home (x : Actor) : (T x).1.val = ℓ.clusters.cta u x.1.1 := rfl

/-- The record of an issued event ran in the thread's role. -/
theorem begun {ev : Ev Loc} {st jj : Nat} (at_ : ownAt runs t k st jj = some ev)
    (lo : 372 < ((v.run t).st k).pc) (hi : ((v.run t).st k).pc < 1853) : v.entry t ≤ k := by
  obtain ⟨row,atR,_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨_,sel⟩ := (v.log t).chose
  exact (sel.range lo hi atR (by rintro rfl; simp [ownAt,atR] at at_)).1

theorem before_entry (at_ : Before v t i k) (pos : v.name q = .own t k 1 0) :
    v.entry t ≤ k := by
  have occ := v.index.atName q
  rw [pos] at occ
  obtain ⟨ev,occ,_⟩ := Option.map_eq_some_iff.mp occ
  rcases at_ with at_|⟨m,_,_,pc⟩
  · exact begun occ (by rw [at_.pc]; decide) (by rw [at_.pc]; decide)
  exact begun occ (by omega) (by omega)

section
variable (team : Team v u win)
include team

theorem worker (hx : x.1 = (lead p,0)) : Mma.Worker v win (T x) ∧ Voted v (T x) := by
  have role := role_mma (h := h) (u := u) (x := x) (by rw [hx])
  have even : ℓ.clusters.rank (T x).1 % 2 = 0 := by
    rw [Gemm.place_rank h u x,hx]; simp [lead]
  exact ⟨team.multiply _ (local_to h u x) role even,team.votes _ (local_to h u x) role even⟩

/-- What each asking record asks. -/
theorem before_poll (hx : x.1 = (lead p,0)) (at_ : Before v (T x) i k) (pos : v.entry (T x) ≤ k) :
    Polls (runs (T x)) k .relaxed .cluster (bytes (T x).1 (272+8*slot i) 8) (i/4%2 == 0) := by
  obtain ⟨work,_⟩ := worker team hx
  rcases at_ with at_|⟨m,rfl,live,pc⟩
  · exact empty_poll work at_
  exact (tail_poll work pos live pc).2

theorem before_prior (hx : x.1 = (lead p,0)) (at_ : Before v (T x) i k) (pos : v.entry (T x) ≤ k) (lt : j < i)
    (le : j ≤ (v.book (T x)).last) : ∃ m < k, v.At (T x) 887 j m := by
  obtain ⟨work,_⟩ := worker team hx
  have cross := crosses_empty work le
  rcases at_ with at_|⟨m,rfl,live,pc⟩
  · exact at_.prior work.role lt cross (by decide)
  refine cross.done work.role le ?_ live (by decide)
  exact ((v.grows _).monotone (by omega)).trans (tail_poll work pos live pc).1

theorem previous (ask : Asked v u w (n+2) q) : ∃ a, Asked v u w (n+1) a ∧ G.po a q := by
  generalize eq : n+2 = N at ask
  cases ask with
  | @full r s x n' k q hr high at_ pos =>
    obtain rfl : n' = n+1 := by omega
    have role := role_output (h := h) (u := u) high
    obtain ⟨m,lt,past⟩ := at_.prior (i := turn s n) role (by unfold turn; omega)
      (crosses_wait role (by have := at_.bound; unfold turn at *; omega)) (by decide)
    obtain ⟨a,stamp,ord⟩ := v.index.query_order pos (full_poll role at_).query lt (full_poll role past).query
    exact ⟨a,.full hr high past stamp,ord⟩
  | @empty p s x n' k q hx at_ pos =>
    subst eq
    have start := before_entry at_ pos
    obtain ⟨m,lt,past⟩ := before_prior team hx at_ start (j := turn s (n+1)) (by unfold turn; omega) (by
      rcases at_ with at_|⟨m,eq,_,_⟩
      · have := at_.bound; unfold turn at *; omega
      unfold turn at *; omega)
    obtain ⟨a,stamp,ord⟩ := v.index.query_order pos (before_poll team hx at_ start).query lt
      (empty_poll (worker team hx).1 past).query
    exact ⟨a,.empty hx (.inl past) stamp,ord⟩
  | close => omega

/-- **A wait's thread and record.** -/
theorem asked_row (ask : Asked v u w n q) : ∃ x k, v.name q = .own (T x) k 1 0 ∧
    Polls (runs (T x)) k w.waits.1 w.waits.2 (location ℓ u w) (n%2 == 0) ∧ (T x).1.val = ℓ.clusters.cta u w.rank := by
  cases ask with
  | @full r s x n k q hr high at_ pos =>
    have ask := full_poll (role_output (h := h) (u := u) high) at_
    rw [(turn_slot s n).1,(turn_slot s n).2,home,hr] at ask
    exact ⟨x,k,pos,ask,by rw [home,hr]; rfl⟩
  | @empty p s x n k q hx at_ pos =>
    have ask := before_poll team hx at_ (before_entry at_ pos)
    rw [(turn_slot s n).1,(turn_slot s n).2,home,hx] at ask
    exact ⟨x,k,pos,ask,by rw [home,hx]; rfl⟩
  | @close r x k q hx live pc pos =>
    have ask := close_poll live pc
    rw [home,hx] at ask
    exact ⟨x,k,pos,ask,by rw [home,hx]; rfl⟩

theorem asked_event (ask : Asked v u w n q) : ∃ x k z,
    G.ev q = .own (T x) (T x,k) 1 (.acc ⟨location ℓ u w,.read (.strong w.waits.1 w.waits.2) (.wait (.parity (n%2 == 0))) z⟩) ∧
    (T x).1.val = ℓ.clusters.cta u w.rank := by
  obtain ⟨x,k,pos,ask,home⟩ := asked_row team ask
  obtain ⟨z,ev⟩ := ask.event pos
  exact ⟨x,k,z,ev,home⟩

omit team in
theorem full_event {w : Mma.Worker v win t} (votes : Voted v t) (at_ : v.At t 1013 i k) (pos : v.name e = .unit t k m j) :
    j = 0 ∧ m < 2 ∧ ∃ f z, v.name f = .own t k 0 m ∧ G.ev f = .own t (t,k) 0 (.issue .commit) ∧
      G.ev e = .unit f (.signal (bytes (ℓ.clusters.cta t.1 (ℓ.clusters.rank t.1/2*2+m)) (240+8*slot i) 8) (.mb 1 0) z) := by
  have row := List.getElem?_eq_getElem (v.index.record (e := e) (t := t) (i := k) (by rw [pos]; rfl))
  obtain ⟨j0,lt,f,z,fp,word,name,ev,hit⟩ := v.index.completion v.units pos row ((full_row w votes at_).2 _ row)
  simp only [pairWords,List.length_map,List.length_range] at lt
  rw [pairWords,List.getElem?_map,List.getElem?_range lt] at word
  cases word
  exact ⟨j0,lt,f,z,name,ev,hit⟩

/-- **A payment's record.** The commit follows its visit's fence. -/
theorem pays (pay : (B).Post w n x e) : ∃ i, Pays v u e (T x) i (location ℓ u w) 1 0 := by
  have here := local_to h u x
  obtain ⟨due,mark⟩ := pay
  cases mark with
  | @full r s x n k e at_ _ pos =>
    have hx : x.1 = (lead (group r),0) := congrArg Prod.fst (Finset.mem_singleton.mp due)
    obtain ⟨work,votes⟩ := worker team hx
    obtain ⟨_,_,f,z,name,issue,ev⟩ := full_event (w := work) votes at_ pos
    have live := v.index.record (e := e) (t := T x) (i := k) (by rw [pos]; rfl)
    obtain ⟨m,lt,fence⟩ := at_.earlier (crosses_fence work at_.bound) (by decide)
    have site : program.body[901]? = some (none,.fence .tcAfter) := by
      set_option maxRecDepth 64000 in by_reduction
    rw [← fence.pc] at site
    have yes := Trace.atFence (v.start (T x)) (lt.trans live).le site
    obtain ⟨g,_,atG⟩ := v.index.fence (v.index.heldUnit (v.run _) pos) live lt yes.2
    refine ⟨k,.unit (z := z) here pos name issue ?_ (.inr ⟨g,m,0,lt,by rw [fence.pc]; decide,atG⟩)⟩
    have eq : (lead (group r)).val/2*2+r.val%2 = r.val := by simp only [lead,Inputs.group]; omega
    rw [ev,Gemm.place_rank h u x,hx,(turn_slot s n).1,eq,place_home h u x r.isLt]
    rfl
  | @empty p s x n k e at_ high pos =>
    have same : group x.1.1 = p := (Finset.mem_filter.mp due).2.1
    have row := List.getElem?_eq_getElem (v.index.record (e := e) (t := T x) (i := k) (by rw [pos]; rfl))
    obtain ⟨z,eq⟩ := empty_row (role_output high) at_ row
    have ev := v.index.own pos row (by rw [eq]; rfl)
    have eq : x.1.1.val/2*2 = (lead p).val := by rw [← same]; rfl
    rw [Gemm.place_rank h u x,(turn_slot s n).1,eq,place_home h u x (lead p).isLt] at ev
    exact ⟨k,.own here pos ev⟩
  | @close r x k e live pc pos =>
    have hx : x.1 = (mate r,0) := (Finset.mem_filter.mp due).2
    have row := List.getElem?_eq_getElem (v.index.record (e := e) (t := T x) (i := k) (by rw [pos]; rfl))
    have line : ((v.run (T x)).st k).pc = 1065 ∨ ((v.run (T x)).st k).pc = 1078 := by
      rw [pc]; unfold payAt; split <;> simp
    obtain ⟨o,z,eq⟩ := close_row live line row
    have ev := v.index.own pos row (by rw [eq]; rfl)
    have eq : (mate r).val ^^^ 1 = r.val := (by decide : ∀ r : Fin 4, (mate r).val ^^^ 1 = r.val) r
    rw [Gemm.place_rank h u x,hx,eq,place_home h u x r.isLt] at ev
    exact ⟨k,.own here pos ev⟩

theorem posted (pay : (B).Post w n x e) (rec_ : (v.name e).record = some (T x,k)) : Project.Held G (T x) k e := by
  obtain ⟨i,p⟩ := pays team pay
  obtain rfl : i = k := (Prod.mk.inj (Option.some.inj (p.2.1.symm.trans rec_))).2
  exact p.held

theorem full_after (pay : (B).Post (.full r s) n x e) : (B).Pull G ((B).Ask (.empty (group r) s) n) e := by
  have both := pay
  obtain ⟨due,mark⟩ := pay
  cases mark with
  | @full _ _ x n k e at_ zero pos =>
    have hx : x.1 = (lead (group r),0) := congrArg Prod.fst (Finset.mem_singleton.mp due)
    obtain ⟨work,_⟩ := worker team hx
    have at_rec : (v.name e).record = some (T x,k) := by rw [pos]; rfl
    obtain ⟨m,lt,wait⟩ := at_.earlier (crosses_empty work at_.bound) (by decide)
    obtain ⟨q,stamp,ord⟩ := v.index.wait_before (posted team both at_rec) (v.index.record at_rec) lt (empty_poll work wait).query
    exact .direct (Asked.empty hx (.inl wait) stamp) ord

/-- A give-back follows its own lane's wait for the commit. -/
theorem empty_after (pay : (B).Post (.empty p s) n x e) :
    (B).Pull G (fun q => ∃ k, v.At (T x) 1401 (turn s n) k ∧ v.name q = .own (T x) k 1 0) e := by
  have both := pay
  cases pay.2 with
  | @empty _ _ x n k e at_ high pos =>
    have role := role_output (h := h) (u := u) high
    have at_rec : (v.name e).record = some (T x,k) := by rw [pos]; rfl
    obtain ⟨m,lt,wait⟩ := at_.earlier (crosses_wait role at_.bound) (by decide)
    obtain ⟨q,stamp,ord⟩ := v.index.wait_before (posted team both at_rec) (v.index.record at_rec) lt (full_poll role wait).query
    exact .direct ⟨m,wait,stamp⟩ ord

theorem guard (pay : (B).Post w (n+1) x e) : (B).Pull G ((B).Ask w (n+1)) e := by
  cases w with
  | full r s =>
    refine .via (full_after team pay) (i := ((r,4),0)) ?_ fun _ prior =>
      (empty_after team prior).map fun _ ⟨_,wait,stamp⟩ => .full rfl le_rfl wait stamp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,le_rfl⟩
  | empty p s =>
    obtain ⟨same,high⟩ := (Finset.mem_filter.mp pay.1).2
    refine .via ((empty_after team pay).map fun _ ⟨_,wait,stamp⟩ => .full rfl high wait stamp) (i := committer u win (group x.1.1)) (Finset.mem_singleton_self _) fun _ prior => ?_
    exact same ▸ full_after team prior
  | close r => cases pay.2

end
end Lachesis.Gemm.Accum
