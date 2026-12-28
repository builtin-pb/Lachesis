import Kernels.FA4Backward.Main.ForwardWindow

/-! # Selecting the warp whose credit would have let a parity window pass

With a pending test of phase m, if the producer has already filled
phase m then it had to see the corresponding return credit. For
the two dS paths the return is gated by both the credit of the
compute warps and the two relay warps. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Exec Pulse

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {i j k n p q c m : Nat} {a : H.E}

theorem stamp_present {s : Load.Stamp} (here : s.here H a t n) : H.Present t n := by
  obtain ⟨name,_,_,named,_⟩ := H.graph
  have mark := here name named
  have own {e : H.E} {k j : Nat} (eq : name e = .own t n k j) : H.Present t n := by
    have val := named e
    rw [eq] at val
    cases he : H.X.ev e with
    | init | unit => simp [Prog.evAt,he,Event.mapE,Option.map_eq_some_iff] at val
    | own =>
      obtain ⟨_,_,rfl,nm,_⟩ := Prog.own_name named he
      cases eq.symm.trans nm
      exact ⟨_,_,_,he⟩
  cases s with
  | localRmw => exact own mark
  | completion | commit =>
    have val := named a
    rw [mark] at val
    simp only [Load.Stamp.name,Prog.evAt,Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at val
    obtain ⟨_,_,_,_,got⟩ := val
    cases he : H.X.ev a <;> rw [he] at got <;> simp [Event.mapE] at got
    exact own got.1.symm

/-- A pulse tested on this lane and the credit required from its warp
before the next phase can complete. -/
inductive Circuit (t : S.Thread) : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | score (i : Nat) (hw : 4 ≤ warp t ∧ warp t < 12) :
      Circuit t 64 (i+1) 72 (Pulse.base (block t)) i (8*(block t%2)+(warp t-4))
  | grad (i : Nat) (hw : 4 ≤ warp t ∧ warp t < 12) :
      Circuit t 80 (i+1) 88 (Pulse.base (block t)) i (8*(block t%2)+(warp t-4))
  | query (i : Nat) (hw : warp t < 4) :
      Circuit t 144 (i+1) 152 (Pulse.base (block t)) i (4*(block t%2)+warp t)
  | exchange (i : Nat) (hw : 4 ≤ warp t ∧ warp t < 12) :
      Circuit t 104 i 96 (Pulse.base (block t)) i (8*(block t%2)+(warp t-4))
  | relay (i : Nat) (hw : warp t = 14) :
      Circuit t 344 (i+1) 104 (block t) i 0
  | home (i : Nat) (hw : warp t = 14) :
      Circuit t 336 (i+1) 104 (block t) i 0
  | scoreFree (i : Nat) (hw : issuing t) :
      Circuit t 72 i 64 (block t) i 0
  | gradFree (i : Nat) (hw : issuing t) :
      Circuit t 88 i 80 (block t) i 0
  | queryFree (i : Nat) (hw : issuing t) :
      Circuit t 152 i 144 (block t) i 0
  | localDS (i : Nat) (hw : issuing t) :
      Circuit t 96 (i+1) 336 (block t) i 0
  | remoteDS (i : Nat) (hw : issuing t) :
      Circuit t 352 (i+1) 336 (block t) i 0

namespace Circuit

theorem src (path : Circuit t p m q c i k) : p ∈ Init.offsets := by
  cases path <;> decide

theorem dst (path : Circuit t p m q c i k) : q ∈ Pulse.offsets := by
  cases path <;> decide

theorem low (path : Circuit t p m q c i k) :
    k < (Word.mode (.mb c q) i).slots := by
  cases path with
  | score _ hw | grad _ hw | exchange _ hw =>
    change _ < 16
    omega
  | query _ hw =>
    change _ < 8
    omega
  | relay | home => exact Nat.zero_lt_succ _
  | scoreFree | gradFree | queryFree | localDS | remoteDS => exact Nat.zero_lt_one

theorem warp_of {u : S.Thread} (h : Active D t) (path : Circuit t p m q c i k)
    (site : Site D u q c i k) : SameWarp t u := by
  have be := site.blockEq
  have we := site.warpEq
  refine ⟨h.launch.trans site.active.launch.symm,?_⟩
  cases path <;> simp [Pulse.source,Pulse.sender,Pulse.base,issuing] at * <;> constructor <;> omega

end Circuit

variable (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)

private theorem hearing {r l b : Nat}
    (full : (plan D σ.H pos).Full Word.mode (.mb c p) m)
    (port : p ∈ Pulse.offsets)
    (slot : k < (Word.mode (.mb c p) m).slots)
    (route : ∀ a, Pulse.Arr D σ.H pos (.mb c p) m k a → Heard D σ.H pos a b r (l+1))
    (protocol : (plan D σ.H pos).Protocol Word.mode σ.H.X) :
    (plan D σ.H pos).Full Word.mode (.mb b r) l := by
  obtain ⟨a,arr⟩ := full k slot
  obtain ⟨w,test,_⟩ := route a (plan.pulse port arr)
  exact all_before protocol (.inr (.inl test)) (Nat.lt_succ_self _)

include prot in
theorem Circuit.back (path : Circuit t p m q c i k)
    (full : (plan D σ.H pos).Full Word.mode (.mb (block t) p) m) :
    (plan D σ.H pos).Full Word.mode (.mb c q) i := by
  cases path with
  | score | grad | query =>
    exact hearing full (by decide) (k:=0) Nat.zero_lt_one (fun _ a => a.prior) prot
  | exchange i _ =>
    have first : (plan D σ.H pos).Full Word.mode (.mb (block t) 336) i :=
      hearing full (by decide) (k:=0) (show 0 < 2 by decide) (fun _ a => a.prior) prot
    exact hearing first (by decide) (k:=0) Nat.zero_lt_one
      (fun _ a => (show Heard _ _ _ _ _ 96 _ ∧ Heard _ _ _ _ _ 352 _ from a.prior).1) prot
  | scoreFree | gradFree | queryFree =>
    exact hearing full (by decide) (k:=0) (by exact Nat.zero_lt_succ _) (fun _ a => a.prior) prot
  | localDS i _ =>
    have first : (plan D σ.H pos).Full Word.mode (.mb (block t) 104) i :=
      hearing full (by decide) (k:=0) (show 0 < 16 by decide) (fun _ a => a.prior) prot
    exact hearing first (by decide) (k:=0) (show 0 < 2 by decide) (fun _ a => a.prior) prot
  | remoteDS i _ =>
    have first : (plan D σ.H pos).Full Word.mode (.mb (block t) 344) (i+1) :=
      hearing full (by decide) (k:=0) (show 0 < 2 by decide) (fun _ a => a.prior) prot
    have second : (plan D σ.H pos).Full Word.mode (.mb (block t) 104) i :=
      hearing first (by decide) (k:=1) (show 1 < 3 by decide) (fun _ a => a.prior) prot
    exact hearing second (by decide) (k:=0) (show 0 < 2 by decide) (fun _ a => a.prior) prot
  | relay i _ =>
    exact hearing full (by decide) (k:=1) (show 1 < 3 by decide) (fun _ a => a.prior) prot
  | home i _ =>
    have first : (plan D σ.H pos).Full Word.mode (.mb (Pulse.base (block t)) 96) (i+1) :=
      hearing full (by decide) (k:=0) Nat.zero_lt_one
        (fun _ a => (show Heard _ _ _ _ _ 96 _ ∧ Heard _ _ _ _ _ 352 _ from a.prior).1) prot
    have second : (plan D σ.H pos).Full Word.mode
        (.mb (Pulse.base (block t) + 8*(block t%2)/8) 104) i :=
      hearing first (by decide) (k:=8*(block t%2)) (show _ < 16 by omega)
        (fun _ a => a.prior) prot
    rwa [show Pulse.base (block t) + 8*(block t%2)/8 = block t by unfold Pulse.base; omega] at second

include prot in
theorem Circuit.selected (path : Circuit t p m q c i k)
    (h : Active D t)
    (full : (plan D σ.H pos).Full Word.mode (.mb (block t) p) m) :
    ∃ u, SameWarp t u ∧ Site D u q c i k ∧
      σ.H.Present u (pos u (sendAt D u q i k)) := by
  obtain ⟨a,arr⟩ := path.back prot full k path.low
  obtain ⟨u,y,d,site,eq,here,_⟩ := plan.pulse path.dst arr
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  exact ⟨_,path.warp_of h site,site,stamp_present here⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Circuit.selected
