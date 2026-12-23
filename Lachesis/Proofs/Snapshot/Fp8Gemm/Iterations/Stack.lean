import Proofs.Snapshot.Shared.Project.Number
import Proofs.Snapshot.Fp8Gemm.Iterations.Visits
import Proofs.Snapshot.Fp8Gemm.Iterations.Counter

/-! # Absolute iteration counts across the response loop -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t

def Track (thread : Thread ℓ) (hit : Nat → Prop) (spec : Nat → Segment → Prop)
    (f : Nat → Segment) : Prop :=
  Segments (runs thread).length (v.head thread 0) (v.head thread ((v.book thread).last+1))
    0 (((v.book thread).last+1)*count ℓ) hit spec f

variable {d : Client} {bnd : Nat} {keep : List Nat} {hit : Nat → Prop} {spec : Nat → Segment → Prop}

theorem stack (role : View.assigned t d)
    (tail : intact bnd (Reader.sites d).branch keep program.body)
    (low : ∀ k, hit k → ((X).st k).pc < bnd)
    (body : ∀ m ≤ (v.book t).last, ∃ z f,
      (X).Passage (A m) z (Reader.sites d).header bnd ∧
      Segments L (A m) z (m*count ℓ) (m*count ℓ+count ℓ) hit spec f) :
    ∃ f, Track v t hit spec f := by
  unfold Track
  have times := (v.grows t).monotone
  have ord : Monotone (fun m => m * count ℓ) := fun _ _ g => Nat.mul_le_mul_right _ g
  have all := Segments.concat (len:=L) (hit:=hit) (spec:=spec) times ord ((v.book t).last+1)
  simp only [Nat.zero_mul,Nat.succ_mul] at all
  rw [Nat.succ_mul]
  apply all
  intro m hi
  obtain ⟨z,f,path,s⟩ := body m (by omega)
  refine ⟨f,?_⟩
  by_cases live : v.entry t ≤ L
  · obtain ⟨q,eq,back,le,prior⟩ := v.boundary t role (by omega : m ≤ (v.book t).last) live
    rw [eq]
    exact s.through path le back prior tail low
  have l := v.lower t m
  have u : A m < A (m+1) := v.grows t (Nat.lt_succ_self m)
  refine ⟨?_,s.order,fun _ _ _ _ _ => by omega⟩
  intro r x y
  obtain ⟨a,b,_,valid⟩ := s.row r x y
  exact ⟨a,b,fun _ => by omega,valid⟩

variable {v}
theorem Track.locate {f : Nat → Segment} (s : Track v t hit spec f)
    (role : View.assigned t d) (pos : v.entry t ≤ k) (live : k ≤ L)
    (lo : (Reader.sites d).header ≤ ((X).st k).pc)
    (hi : ((X).st k).pc ≤ (Reader.sites d).branch)
    (mem : hit k) :
    ∃ n < ((v.book t).last+1)*count ℓ, (f n).contains k := by
  obtain ⟨m,g,beg,fin⟩ := v.segment t role pos live lo hi
  have x := (v.grows t).monotone (Nat.zero_le m)
  have y := (v.grows t).monotone (Nat.add_le_add_right g 1)
  obtain ⟨n,_,bound,atK⟩ := Segments.find s k (x.trans beg) (fin.trans_le y) live mem
  exact ⟨n,bound,atK⟩

end Lachesis.Gemm.Iterations
