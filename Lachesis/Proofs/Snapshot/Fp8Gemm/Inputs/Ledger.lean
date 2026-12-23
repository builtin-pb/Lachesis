import Proofs.Snapshot.Fp8Gemm.Inputs.Marks

/-! # Queries on consecutive laps of the same physical word -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {x : Actor} {n j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

inductive Asked (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32) :
    Key → Nat → E → Prop
  | full {t : Thread ℓ} {k : Nat} {p : Fin 2} {n : Nat} {s : Fin 8} {q : E} (worker : Mma.Worker v win t) (here : InCluster ℓ u t)
      (src : ℓ.clusters.rank t.1 = lead p)
      (visit : worker.At 900 (turn s n) k) (pos : v.name q = .own t k 1 0) :
      Asked v u win (.full p,s) (n+1) q
  | empty {t : Thread ℓ} {k : Nat} {r : Fin 4} {n : Nat} {s : Fin 8} {q : E} (worker : Load.Worker v win t) (here : InCluster ℓ u t)
      (src : ℓ.clusters.rank t.1 = r.val)
      (visit : worker.At Load.Part.waitAt (turn s n) k) (pos : v.name q = .own t k 1 0) :
      Asked v u win (.empty r,s) n q

def ledger (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32) :
    Protocol.Trace Key Seat E where
  kind w := .mbar (size w.1)
  batch w _ := dues w.1
  mark w n := Paid v u win (turn w.2 n) w.1
  Ask := Asked v u win
  unique := Paid.unique

local notation "B" => ledger v u win

theorem label (a : (B).Post w n z e) {z' : Seat} (b : (B).Post w m z' e) :
    n = m ∧ z = z' := by
  obtain ⟨eq,rfl⟩ := Paid.label a.2 b.2
  exact ⟨(lap w.2 n).symm.trans ((congrArg (fun x => x/8) eq).trans (lap w.2 m)),rfl⟩

theorem Paid.armAt {w : Load.Worker v win t} (src : Sender u win (lead p) t)
    (hit : w.At Load.Part.armAt (turn s n) k) (pos : v.name e = .own t k 0 0) :
    (B).Post (.full p,s) n .arm e :=
  ⟨Finset.mem_insert_self ..,Paid.arm w src hit pos⟩

theorem Paid.sent {w : Load.Worker v win t} {side : Fin 2} (src : Sender u win (source p d side) t)
    (hit : w.At (fun a => a.copy R d) (turn s n) k) (pos : v.name e = .unit t k (which p d side) 2) :
    (B).Post (.full p,s) n (.copy d side) e :=
  ⟨due p d side,Paid.copy w src hit pos⟩

theorem Paid.done {w : Mma.Worker v win t} (src : Sender u win (lead p) t)
    (hit : w.At 997 (turn s n) k) (aim : (Iterations.returned (lead p))[m]? = some r.val) (pos : v.name e = .unit t k m 0) :
    (B).Post (.empty r,s) n (.release p) e :=
  ⟨(back r p).mpr (List.mem_of_getElem? aim),Paid.release w src hit aim pos⟩

theorem Asked.previous (ask : Asked v u win w (n+2) q) :
    ∃ a, Asked v u win w (n+1) a ∧ G.po a q := by
  cases ask with
  | @full t k p _ s _ w loc rank hit pos =>
    obtain ⟨j,lt,past⟩ := hit.prior (m:=turn s n) (by unfold turn; omega)
    obtain ⟨a,stamp,ord⟩ := v.index.query_order pos hit.wait lt past.wait
    exact ⟨a,.full w loc rank past stamp,ord⟩
  | @empty t k r _ s _ w loc rank hit pos =>
    obtain ⟨j,lt,past⟩ := hit.prior (m:=turn s (n+1)) (by unfold turn; omega)
    obtain ⟨a,stamp,ord⟩ := v.index.query_order pos hit.wait lt past.wait
    exact ⟨a,.empty w loc rank past stamp,ord⟩

theorem home (here : InCluster ℓ u t) (src : ℓ.clusters.rank t.1 = r.val)
    (h : Host ℓ program a b c) : ℓ.clusters.cta u r.val = t.1.val :=
  src ▸ Clusters.cta_rank h.admits.tiles u.isLt t.1.isLt here

theorem Asked.query (ask : Asked v u win w n q) : ∃ t k, v.name q = .own t k 1 0 ∧
    Query (runs t) k (location ℓ u w) (n%2 == 0) ∧ ∀ m, n = m+2 → ∃ p, Asked v u win w (m+1) p ∧ G.po p q := by
  have prev : ∀ m, n = m+2 → ∃ p, Asked v u win w (m+1) p ∧ G.po p q := by
    rintro m rfl
    exact ask.previous
  cases ask with
  | full _ loc rank hit pos =>
    refine ⟨_,_,pos,?_,prev⟩
    simpa only [location,Inputs.rank,offset,home loc rank h,Nat.zero_add,stage,lap] using hit.wait
  | empty _ loc rank hit pos =>
    refine ⟨_,_,pos,?_,prev⟩
    simpa only [location,Inputs.rank,offset,home loc rank h,stage,lap] using hit.wait

end Lachesis.Gemm.Inputs
