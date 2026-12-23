import Proofs.Snapshot.Fp8Gemm.Permit.Ledger
import Proofs.Snapshot.Shared.Project.Query
import Proofs.Snapshot.Fp8Gemm.Scheduler.Request

/-! # The two sides obey the same row laws -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {n i : Nat}
open CLC (turn cell slot_turn turn_index turn_inj advance)
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E} {s : Fin 2} {d : Side}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)
local notation "F" => fun l => place h u (loader 0 l)

theorem offered (hi : i ≤ (B (loader 0 l)).last) :
    (v.run (F l)).Replay (v.head (F l) i)
      (laws ((ℓ.prog program).env (F l)) (requests i)) :=
  (offers v (place_rank h u (loader 0 l)) (place_job h u (loader 0 l)) hi).1

theorem waiting (hi : turn s n ≤ (B (writer d l)).last) :
    Query (runs (T (writer d l))) (probe v u d l (turn s n))
      (location ℓ u (other d,s)) ((n+due (other d))%2 == 0) := by
  cases d
  · have ask : (v.run (F l)).Says (v.head (F l) (turn s n)+7)
        (.wait .acquire .cta (localAt 320 (turn s n)) (credit (turn s n))) :=
      (offered v u hi).says (i := 7) rfl
    apply ask.query
    · have root : ℓ.clusters.rank (F l).1 = 0 := place_rank h u (loader 0 l)
      refine (localWord h root (t := (F l).2) (tag := 320) (turn s n)
        (by decide) (by decide)).trans ?_
      simp only [Scheduler.word,slot_turn]
      rfl
    apply Bool.eq_iff_iff.mpr
    simp only [Phase.odd,other,due,credit,phase,CLC.turn,beq_iff_eq]
    omega
  apply ((v.schedule u l).1.sends hi).wait.query
  · have root : ℓ.clusters.rank (S l).1 = 0 := place_rank h u (manager l)
    refine (localWord h root (t := (S l).2) (tag := 304) (turn s n)
      (by decide) (by decide)).trans ?_
    simp only [Scheduler.word,slot_turn]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Phase.odd,other,due,phase,CLC.turn,beq_iff_eq]
  omega

def order : Side → Strength (Rd × Wr)
  | .offer => .strong (.relaxed,.release) .cta
  | .refund => .strong (.relaxed,.relaxed) .cluster

def receipt (d : Side) (ls : List Loc) (b : Val) : Ev Loc :=
  .acc ⟨ls,.rmw (order d) (.mb 1 0) (some .ret) b⟩

theorem posted_row {out} (hi : turn s n ≤ (B (writer d l)).last)
    (row : (runs (T (writer d l)))[post v u d l (turn s n)]? = some out) :
    ∃ b, out = ⟨[[receipt d (location ℓ u (d,s)) b]],[]⟩ := by
  cases d
  · have give : (v.run (F l)).Says (v.head (F l) (turn s n)+9)
        (send (localAt 304 (turn s n))) := (offered v u hi).says (i := 9) rfl
    have root : ℓ.clusters.rank (F l).1 = 0 := place_rank h u (loader 0 l)
    have bar := localWord h root (t := (F l).2) (tag := 304) (turn s n) (by decide) (by decide)
    obtain ⟨b,rfl⟩ := give.arrive row bar (by decide) (by decide)
    refine ⟨b,?_⟩
    simp only [Scheduler.word,slot_turn]
    rfl
  have bar := h.barrier (u := (S l).1) (t := (S l).2) (off := Scheduler.word 320 (turn s n))
    layout (.there 0 (by decide)) (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
  rw [place_home h u _ (by decide : 0 < 4)] at bar
  obtain ⟨b,rfl⟩ := ((v.schedule u l).1.sends hi).done.arrive row bar (by decide) (by decide)
  refine ⟨b,?_⟩
  simp only [Scheduler.word,slot_turn]
  rfl

theorem event (p : pay v u d l (turn s n) e) :
    ∃ b, G.ev e = .own (T (writer d l)) (T (writer d l),post v u d l (turn s n)) 0
      (receipt d (location ℓ u (d,s)) b) := by
  have live := v.index.record (e := e) (t := T (writer d l))
    (i := post v u d l (turn s n)) (by rw [p.2]; rfl)
  have hr := List.getElem?_eq_getElem live
  obtain ⟨b,row⟩ := posted_row v u p.1 hr
  rw [row] at hr
  exact ⟨b,v.index.own p.2 hr rfl⟩

end Lachesis.Gemm.Permit
