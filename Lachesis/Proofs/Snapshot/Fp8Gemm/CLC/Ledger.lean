import Proofs.Snapshot.Fp8Gemm.CLC.Batch
import Proofs.Snapshot.Fp8Gemm.View

/-!
# Index only positions of the actual prefix

The credit query at turn i checks the credit of i−2. The final two
turns have only that query. Slot indices are local to one word. All
other positions use the ordinal in the cluster-wide response stream.
-/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4} {l : Fin 32}
  {x : Actor} {n i k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {s : Fin 2} {w : Key} {z : Member}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

def begin (l : Fin 32) (i : Nat) := Scheduler.pos (v.entry (S l)) l i

def checkAt (l : Fin 32) (i : Nat) :=
  let n := (B (manager l)).last
  if i ≤ n then begin v u l i + 15 else
    begin v u l (n+1) + (if i = n+1 then 5 else 14)

def returnAt (x : Actor) (i : Nat) (e : E) : Prop :=
  x ∈ readers ∧ i ≤ (B x).last ∧ v.name e = .own (T x) ((B x).ack i) 0 0

def consume (x : Actor) (i : Nat) (e : E) : Prop :=
  x ∈ readers ∧ i ≤ (B x).last ∧ v.name e = .own (T x) ((B x).wake i) 1 0

def reclaim (l : Fin 32) (i : Nat) (e : E) : Prop :=
  i ≤ (B (manager l)).last + 2 ∧ v.name e = .own (S l) (checkAt v u l i) 1 0

def prepare (r : Fin 4) (i : Nat) (e : E) : Prop :=
  let l : Fin 32 := ⟨r.val,by omega⟩
  i ≤ (B (manager l)).last ∧ v.name e = .own (S l) (begin v u l i+21) 0 0

def notify (r : Fin 4) (i : Nat) (e : E) : Prop :=
  i ≤ (B (manager 0)).last ∧ v.name e = .unit (S 0) (begin v u 0 i+26) r 1

def payment : Channel → Nat → Member → E → Prop
  | .full r, i, .arm => prepare v u r i
  | .full r, i, .completion => notify v u r i
  | .returns, i, .reader x => returnAt v u x i
  | _, _, _ => fun _ => False

def query (w : Key) (n : Nat) (q : E) : Prop :=
  match w.1 with
  | .full r => ∃ k x, n = k+1 ∧ x.1.1 = r ∧ consume v u x (turn w.2 k) q
  | .returns => ∃ l, reclaim v u l (turn w.2 n) q

def ledger : Protocol.Trace Key Member E where
  kind w := .mbar (size w.1)
  batch w _ := dues w.1
  mark w n := payment v u w.1 (turn w.2 n)
  Ask := query v u
  unique := by
    rintro ⟨c,s⟩ n z e f
    cases c <;> cases z <;> simp only [payment,prepare,notify,returnAt]
    all_goals first | exact False.elim | (intros; apply v.index.inj; grind)

theorem arm (hp : prepare v u r (turn s n) e) :
    (ledger v u).Post (.full r,s) n .arm e :=
  ⟨Finset.mem_insert_self ..,hp⟩

theorem signal (hp : notify v u r (turn s n) e) :
    (ledger v u).Post (.full r,s) n .completion e :=
  ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),hp⟩

theorem paid (hp : returnAt v u x (turn s n) e) :
    (ledger v u).Post (.returns,s) n (.reader x) e :=
  ⟨(recipient x).mpr hp.1,hp⟩

theorem request (hq : consume v u x (turn s n) q) :
    (ledger v u).Ask (.full x.1.1,s) (n+1) q :=
  ⟨n,x,rfl,rfl,hq⟩

theorem reuse (hq : reclaim v u l (turn s n) q) :
    (ledger v u).Ask (.returns,s) n q :=
  ⟨l,hq⟩

end Lachesis.Gemm.CLC
