import Proofs.Snapshot.Fp8Gemm.Traffic.Transport

/-!
# Data and signal destinations for each unit of a paired GEMM load

A slot of the input ring holds three 8 KiB pieces: two halves of the `A` tile and the CTA's own `B` tile. A pair's leader
sends all three to its follower. A follower sends `B` to its leader, and its pair's half of `A` to both leaders. A copy
returns its byte count to the leader of the pair it lands in.
-/
namespace Lachesis.Gemm.Traffic
open Project Front Flow

inductive Input | A (half : Fin 2) | B
  deriving DecidableEq

namespace Input

/-- What a rank sends. -/
def sent (r : Nat) : Input → Prop
  | A i => r%2 = 0 ∨ i.val = r/2
  | B => True

instance (r : Nat) (d : Input) : Decidable (d.sent r) := by unfold sent; split <;> infer_instance

/-- The piece a rank sends at a line. -/
def At (p r : Nat) : Input → Prop
  | A i => leftPC p ∧ i.val = half p r ∧ (second p → r%2 = 0)
  | B => rightPC p

theorem At.sent {p r : Nat} {d : Input} (at_ : d.At p r) : d.sent r := by
  cases d with
  | B => trivial
  | A i =>
    obtain ⟨_,eq,lead⟩ := at_
    by_cases s : second p
    · exact .inl (lead s)
    simp only [half,ite_eq_right s] at eq
    unfold Input.sent
    split at eq <;> omega

def mask (r : Nat) : Input → Option Nat
  | A _ => some (if r%2 = 0 then 2^(r+1) else 5)
  | B => none

def peers (r : Nat) : Input → List Nat
  | A _ => if r%2 = 0 then [r+1] else [0,2]
  | B => [mate r]

def routeTo (e : Env Nat Loc) (q : Nat) : Input → Nat → Option Nat
  | A _ => fun n => do
    guard (e.locate .cluster 1 n).isSome
    e.mapa n q
  | B => some

def offset (i : Nat) : Input → Nat
  | A k => 33792+16384*i+8192*k.val
  | B => 164864+8192*i

theorem low (i : Nat) (d : Input) : 33792 ≤ d.offset i := by cases d <;> simp only [offset] <;> omega

def address : Input → Nat
  | A _ => descriptor 128
  | B => descriptor 384

def tensor (ℓ : KLaunch) (a b : Nat) : Input → Tmap
  | A _ => operand a (M ℓ) (K ℓ) 64
  | B => operand b (N ℓ) (K ℓ) 64

variable {ℓ : KLaunch} {a b c u t r q off i k : Nat} {d : Input}
  (h : Host ℓ program a b c)
local notation "E" => ℓ.env program u t

theorem destinations (e : Env Nat Loc) (d : Input) (hr : r < 4) :
    e.dests .cluster (d.mask r) = (d.peers r).map (fun q => (.cluster,d.routeTo e q)) := by
  cases d <;> interval_cases r <;> rfl

theorem mate_lt (hr : r < 4) : mate r < 4 := by unfold mate; omega

theorem rank (mem : q ∈ d.peers r) (hr : r < 4) : q < 4 ∧ (d = B → q = mate r) := by
  cases d with
  | A =>
    refine ⟨?_,nofun⟩
    change q ∈ (if r%2 = 0 then [r+1] else [0,2]) at mem
    split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;> omega
  | B =>
    have eq : q = mate r := by simpa [peers] using mem
    exact ⟨eq ▸ mate_lt hr,fun _ => eq⟩

include h

theorem rankOf (hr : r < 4) (room : off < 230400) :
    (E).rank (base r off) = some r := by
  unfold Env.rank
  cases eq : (List.range 32).find? (fun q => (E).mapa (base r off) q == some (base r off)) with
  | none =>
    have no := List.find?_eq_none.mp eq r (List.mem_range.mpr (by omega))
    simp [h.mapa hr hr room] at no
  | some n =>
    have yes := List.find?_some eq
    have test := eq_of_beq yes
    have same := (routed h room test).2
    unfold base PTX.ctaSharedWindow at same
    congr 1
    omega

theorem redirected (hr : r < 4) (hq : q < 4) (room : off < 230400) :
    d.routeTo E q (base r off) = some (base (match d with | A _ => q | B => r) off) := by
  cases d with
  | A _ =>
    have found := h.located (k:=1) (u:=u) (t:=t) layout (.there _ hr) room (by decide) (Nat.mod_one _)
    simp [routeTo,found,h.mapa hr hq room]
  | B => rfl

omit h in
private theorem complete {rank : Nat → Option Nat} {mapa : Nat → Nat → Option Nat}
    {post : Option Nat} {src dst p : Nat}
    (send : post = some dst) (go : rank dst = some q) (home : rank src = some r)
    (mapped : mapa dst (route true q r) = some p) :
    (do let b ← post
        mapa b (route true (← rank b) (← rank src))) = some p := by
  simp only [send,Option.bind_eq_bind,Option.bind_some,go,home,mapped]

theorem completionAt (hr : r < 4) (hq : q < 4) (same : d = B → q/2 = r/2)
    (room : off < 230400) :
    (do let b ← d.routeTo E q (base (r/2*2) off)
        (E).mapa b (route true (← (E).rank b) (← (E).rank (base (r/2*2) off)))) =
      some (base (q/2*2) off) := by
  have leader : r/2*2 < 4 := by omega
  let p := match d with | A _ => q | B => r/2*2
  have hp : p < 4 := by unfold p; split <;> omega
  have equal : route true p (r/2*2) = q/2*2 := by
    unfold route p
    cases d
    · simp; omega
    · have := same rfl; simp; omega
  have move : d.routeTo E q (base (r/2*2) off) = some (base p off) :=
    redirected h leader hq room
  have mapped := h.mapa (u:=u) (t:=t) hp (show q/2*2 < 4 by omega) room
  have via : (E).mapa (base p off) (route true p (r/2*2)) = some (base (q/2*2) off) := by
    rw [equal]
    exact mapped
  exact complete (rank:=(E).rank) (mapa:=(E).mapa) (src:=base (r/2*2) off)
    (r:=r/2*2) (q:=p) (dst:=base p off) (p:=base (q/2*2) off)
    move (rankOf (u:=u) (t:=t) h hp room) (rankOf (u:=u) (t:=t) h leader room) via

end Input
end Lachesis.Gemm.Traffic
