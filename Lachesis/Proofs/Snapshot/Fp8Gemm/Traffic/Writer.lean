import Proofs.Snapshot.Fp8Gemm.Traffic.Peers
import Proofs.Snapshot.Fp8Gemm.Traffic.Stores
import Proofs.Snapshot.Shared.Project.Writes

/-!
# Sources for one shared byte

The two response barriers start at 208, their two credits at 224,
and the response payloads at 352. Each origin carries the actual
record. The target CTA of a cluster update can differ from the issuer.
-/

namespace Lachesis.Gemm.Traffic

open Front Project Flow

def post (v off tx : Nat) (value : Val) : StepOut Loc :=
  ⟨[[.acc ⟨bytes v off 8,.rmw (.strong (.relaxed,.relaxed) .cluster)
    (.mb 1 tx) (some .ret) value⟩]],[]⟩

def inboundPC (pc : Nat) := pc = 470 ∨ pc = 475 ∨ pc = 483 ∨ pc = 527 ∨ pc = 532 ∨ pc = 538

inductive Writer (ℓ : KLaunch) (u t home j pc : Nat) (out : StepOut Loc) : Prop
  | store {off n : Nat} : StoreAt t pc off n → home = u → off ≤ j → j < off + n*4 →
      Writer ℓ u t home j pc out
  | alloc : pc = 813 → home = u → 384 ≤ j → j < 388 → Writer ℓ u t home j pc out
  | tile {d : Input} {i q : Nat} : inboundPC pc → i < 8 → d.sent (ℓ.clusters.rank u) → q ∈ d.peers (ℓ.clusters.rank u) →
      home = ℓ.clusters.cta u q → d.offset i ≤ j → j < d.offset i + 8192 → Writer ℓ u t home j pc out
  | signal {i : Nat} : inboundPC pc → i < 8 → 8*i ≤ j → j < 8*i+8 → Writer ℓ u t home j pc out
  | commit {q off : Nat} :
      ((pc = 997 ∧ 64 ≤ off ∧ off < 128) ∨ (pc = 1013 ∧ 240 ≤ off ∧ off < 272)) →
      q < 4 → off%8 = 0 → octet home j ∈ bytes (ℓ.clusters.cta u q) off 8 →
      Writer ℓ u t home j pc out
  | arrive {v off : Nat} :
      ((pc = 419 ∧ 304 ≤ off ∧ off < 320) ∨ ((pc = 447 ∨ pc = 503) ∧ off < 64) ∨
       (pc = 736 ∧ 320 ≤ off ∧ off < 336) ∨ ((pc = 1065 ∨ pc = 1078) ∧ off = 336) ∨
       (pc = 1740 ∧ 272 ≤ off ∧ off < 304)) →
      off%8 = 0 → octet home j ∈ bytes v off 8 → Writer ℓ u t home j pc out
  | init {off : Nat} {n : MbCount} :
      off ≤ 336 → off%8 = 0 → pc = startPC off →
      n.val = count (ℓ.clusters.rank u) off →
      octet home j ∈ bytes u off 8 →
      out = ⟨[[.acc ⟨bytes u off 8,.fresh n⟩]],[]⟩ → Writer ℓ u t home j pc out
  | ack {k : Nat} {v : Val} :
      credit pc → k < 2 →
      octet home j ∈ bytes (ℓ.clusters.cta u 0) (224+8*k) 8 →
      out = post (ℓ.clusters.cta u 0) (224+8*k) 0 v → Writer ℓ u t home j pc out
  | arm {k : Nat} {v : Val} :
      pc = 747 → t%32 < 4 → k < 2 →
      octet home j ∈ bytes (ℓ.clusters.cta u (t%32)) (208+8*k) 8 →
      out = post (ℓ.clusters.cta u (t%32)) (208+8*k) 16 v → Writer ℓ u t home j pc out
  | reply {k raw : Nat} {w x y z : Val} :
      pc = 752 → k < 2 →
      out = sent ℓ u (352+16*k) (208+8*k) raw w x y z → Writer ℓ u t home j pc out

variable {L : Type} {e : Env Nat L} {s z : State} {a n tx : Src Nat} {out : StepOut L}

theorem fresh {p v : Nat} {ls : List L}
    (run : Took e s (.mbInit a n) out z) (ha : s.val e a = some p)
    (hn : s.val e n = some v) (gate : e.mbar (.sp .shared) p = some ls) :
    ∃ c : MbCount, c.val = v % 2^32 ∧ out = ⟨[[.acc ⟨ls,.fresh c⟩]],[]⟩ := by
  obtain ⟨⟨⟩,step⟩ := run
  simp only [Instr.step,ha,hn,gate,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨c,hc,rfl,_⟩ := step
  unfold mbCount at hc
  split at hc <;> cases hc
  exact ⟨_,rfl,rfl⟩

theorem receipt {p off v d x : Nat} {e : Env Nat Loc} {out : StepOut Loc}
    (run : Took e s (.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster d a n tx) out z)
    (ha : s.val e a = some p) (hn : s.val e n = some 1) (ht : s.val e tx = some x)
    (gate : e.mbar .cluster p = some (bytes v off 8)) :
    ∃ val, out = post v off (x%2^32) val := by
  obtain ⟨⟨val,_⟩,step⟩ := run
  simp only [Instr.step,ha,hn,ht,gate,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,hc,rfl,_⟩ := step
  have c : mbCount (1%2^32) = some ⟨1,by decide⟩ := rfl
  rw [c] at hc
  cases hc
  exact ⟨val,rfl⟩

theorem asCancel {p q : Nat} {b : Src Nat}
    (run : Took e s (.tryCancel a b true) out z) (ha : s.val e a = some p)
    (hb : s.val e b = some q) :
    (Request.cancel p q true).Record e out z := by
  obtain ⟨⟨raw,ws⟩,step⟩ := run
  refine ⟨(raw,ws),?_⟩
  simp only [Instr.step,ha,hb,show e.start.val e (.imm p) = some p from rfl,
    show e.start.val e (.imm q) = some q from rfl,Option.bind_eq_bind,Option.bind_some,ite_true,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step ⊢
  obtain ⟨k,hk,u,hu,rfl,_⟩ := step
  exact ⟨k,hk,u,hu,rfl,trivial⟩

end Lachesis.Gemm.Traffic
