import Proofs.Snapshot.Fp8Gemm.Moves.Inputs
import Proofs.Snapshot.Fp8Gemm.Moves.Fills

/-! # A fill's wait and its work, by the count of warp meetings

In each fill a lane first waits, meeting nobody, then votes, and only the elected lane then pays. So where a warp is
level at the start of a fill, a lane at the fill's wait is behind any lane that has paid for the fill. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Traffic Prologue Iterations Inputs

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {t : Thread ℓ} {n m m' i i' j k : Nat}
local notation "S(" y "," k ")" => Trace.st (View.run v y) k
local notation "L" => List.length (C.runs t)
local notation "K" => Iterations.count ℓ

section
include f

/-- Records that meet nobody leave the count as it is. -/
theorem still (le : j ≤ k) (live : k ≤ L) (clean : ∀ i ≤ k, (S(t,i)).fault = false)
    (quiet : ∀ i, j ≤ i → i < k → Trace.meeting program.body (S(t,i)).pc = false) : C.clock t k = C.clock t j := by
  have score : (v.run t).Score j k [] := Trace.Score.skip le fun i lo hi _ => quiet i lo hi
  have := score.finish live (Stall.regular (f.actual t) straight j live fun i hi => by rw [← f.actual]; exact clean i hi)
  rw [f.actual] at this
  exact this

/-- A lane past a meeting has a larger count. -/
theorem past (lt : j < k) (live : k < L) (hit : Trace.meeting program.body (S(t,j)).pc) : C.clock t j < C.clock t k := by
  have tick := Stall.regular (f.actual t) straight j live.le (fun i hi => (C.tape t).fault_free (by omega)) le_rfl lt
  have one := tick.1
  rw [f.actual] at one hit
  change C.clock t (j+1) = C.clock t j + (Trace.meeting program.body _).toNat at one
  rw [hit] at one
  have := Stall.mono (c := C) (t := t) (show j+1 ≤ k from lt) live.le
  simp at one
  omega
end

namespace Mma
open Iterations.Mma

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem votes (r t n : Nat) (pick : Bool) : Iterations.Mma.body.required program.body (args r t n pick) 916 := by by_reduction

set_option maxRecDepth 64000 in
theorem calm : (List.range' 895 6).all (fun p => !Trace.meeting program.body p) ∧
    Trace.meeting program.body 916 := ⟨by by_reduction,by by_reduction⟩

variable (w : Iterations.Mma.Worker v win t) (le : v.entry t ≤ List.length (C.runs t))

include f le in
/-- At its wait of a fill a lane has met nobody since the fill began. -/
theorem waits (lt : m < K) (atK : w.At 900 (i*K+m) k)
    (clean : ∀ i ≤ k, (S(t,i)).fault = false) : C.clock t k = C.clock t (opens w le i m) := by
  obtain ⟨i',_,m',lt',eq,lo,up,p⟩ := locate w le atK le_rfl (by unfold marked; omega)
  obtain ⟨rfl,rfl⟩ := split (h := h) lt lt' eq
  refine still f lo atK.live clean fun j a b => ?_
  have mono := p.mono a b.le (show k ≤ opens w le i (m+1)-1 by omega) atK.live
  have low := (p.walk.inside a (show j < opens w le i (m+1)-1 by omega) (b.le.trans atK.live)).1
  rw [Iterations.Mma.lo] at low
  rw [atK.pc] at mono
  have pc := atK.pc
  have ne : (S(t,j)).pc ≠ 900 := fun e =>
    b.ne (p.acquisition.unique ⟨a,by dsimp only; omega,b.le.trans atK.live,e⟩ ⟨lo,by dsimp only; omega,atK.live,pc⟩)
  have := List.all_eq_true.mp calm.1 (S(t,j)).pc (List.mem_range'.mpr ⟨(S(t,j)).pc-895,by omega,by omega⟩)
  simpa using this

include f le in
/-- Where a lane commits a fill it has met its warp since the fill began. -/
theorem commits (lt : m < K) (atK : w.At 997 (i*K+m) k) (live : k < L) :
    C.clock t (opens w le i m) < C.clock t k := by
  obtain ⟨i',_,m',lt',eq,lo,up,p⟩ := locate w le atK (by omega) (by unfold marked; omega)
  obtain ⟨rfl,rfl⟩ := split (h := h) lt lt' eq
  obtain ⟨j,a,b,pc⟩ := p.prior (v.start t) (votes _ _ _ _) lo (by dsimp only; omega) live.le (by rw [atK.pc]; decide)
  exact (Stall.mono (c := C) a (b.le.trans live.le)).trans_lt (past f b live (by rw [pc]; exact calm.2))

/-- A lane gone past a fill's end has made its commit. -/
theorem passed {x : Actor} (le : v.entry (place h u x) ≤ (C.runs (place h u x)).length)
    (hi : i ≤ (v.book (place h u x)).last) (lt : m < K)
    (done : ∀ w : Iterations.Mma.Worker v win (place h u x), opens w le i (m+1) ≤ f.stop x) : Passed f win x (i*K+m) := by
  intro w on
  have reach := done w
  obtain ⟨y,glue⟩ := fills w le hi
  obtain ⟨_,ok,small,p,_⟩ := y.row m lt
  have p : pass v win (place h u x) (i*K+m) ⟨opens w le i m,opens w le i (m+1)-1⟩ := p
  have small : opens w le i (m+1)-1 < opens w le i (m+1) := small
  have bound := (f.cursor x).bound
  obtain ⟨k,near,occ⟩ := p.release.complete on (show opens w le i (m+1)-1 ≤ _ by omega)
  have near : k < opens w le i (m+1)-1 := near
  have at_ := glue m lt k occ.lo (by omega) occ.live (by rw [occ.pc]; omega) (by rw [occ.pc]; unfold marked; omega)
  rw [occ.pc] at at_
  exact ⟨k,by omega,at_⟩

end Mma

namespace Load
open Iterations.Load

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem votes (p : Part) (r t n : Nat) (pay pick : Bool) :
    p.slice.required program.body (Part.args r t n pay pick) p.voteAt := by cases p <;> by_reduction

set_option maxRecDepth 64000 in
theorem calm : (List.range' 439 5 ++ List.range' 490 10).all (fun p => !Trace.meeting program.body p) ∧
    ∀ p : Part, Trace.meeting program.body p.voteAt := ⟨by by_reduction,fun p => by cases p <;> by_reduction⟩

variable (w : Iterations.Load.Worker v win t) (le : v.entry t ≤ List.length (C.runs t)) {site : Part → Nat}

theorem at_wait (hi : i ≤ (v.book t).last) (lt : m < K) (lo : opens w le i m ≤ k) (up : k < opens w le i (m+1))
    (live : k ≤ L) (pc : (S(t,k)).pc = 444 ∨ (S(t,k)).pc = 500) : w.At Part.waitAt (i*K+m) k := by
  obtain ⟨S,E,all⟩ := fills w le
  obtain ⟨y,glue,_⟩ := all i hi
  obtain ⟨_,_,_,⟨p,im⟩,_⟩ := y.row m lt
  have in' := (y.within m lt k lo up live).2.2 (by unfold marked; omega)
  have width := im.range (s := ⟨S i m,E i m⟩) in' live
  refine glue m lt k lo up live p im _ ?_ (fun p => by cases p <;> decide)
  cases p <;> simp only [Part.waitAt,Part.openAt,Part.closeAt] at width ⊢ <;> omega

include f le in
/-- At its wait of a fill a lane has met nobody since the fill began. -/
theorem waits (lt : m < K) (atK : w.At Part.waitAt (i*K+m) k) (clean : ∀ i ≤ k, (S(t,i)).fault = false) :
    C.clock t k = C.clock t (opens w le i m) := by
  obtain ⟨i',_,m',lt',eq,lo,up,p,s,im,in',pc,-,-,region⟩ := locate w le atK (fun p => by cases p <;> decide)
  obtain ⟨rfl,rfl⟩ := split (h := h) lt lt' eq
  refine still f lo atK.2.choose_spec.2.live clean fun j a b => ?_
  have quiet : (S(t,j)).pc ∈ List.range' 439 5 ++ List.range' 490 10 := by
    simp only [List.mem_append,List.mem_range']
    have region := region j a b.le
    have live := b.le.trans atK.2.choose_spec.2.live
    by_cases on : marked (S(t,j)).pc
    · have inj := region.2.2 on
      have low := im.range inj live
      have mono := im.mono inj.1 b.le in'.2 atK.2.choose_spec.2.live
      rw [pc] at mono
      have ne : (S(t,j)).pc ≠ p.waitAt := fun e =>
        b.ne (im.acquisition.unique ⟨inj.1,inj.2,live,e⟩ ⟨in'.1,in'.2,atK.2.choose_spec.2.live,pc⟩)
      cases p <;> simp only [Part.waitAt,Part.openAt,Part.closeAt] at low mono ne
      · exact .inl ⟨(S(t,j)).pc-439,by omega,by omega⟩
      exact .inr ⟨(S(t,j)).pc-490,by omega,by omega⟩
    unfold marked at on
    exact .inr ⟨(S(t,j)).pc-490,by omega,by omega⟩
  simpa using List.all_eq_true.mp calm.1 _ quiet

include f le in
/-- Where a lane sends a fill's `B` box it has met its warp since the fill began. -/
theorem sends (lt : m < K) (atK : w.At Part.right (i*K+m) k) (live : k < L) :
    C.clock t (opens w le i m) < C.clock t k := by
  have lines : ∀ p : Part, p.waitAt ≤ p.right ∧ p.right ≤ p.closeAt := fun p => by cases p <;> decide
  obtain ⟨i',_,m',lt',eq,lo,up,p,s,im,in',pc,from',-,-⟩ := locate w le atK lines
  obtain ⟨rfl,rfl⟩ := split (h := h) lt lt' eq
  obtain ⟨j,a,b,vote⟩ := Slice.Fragment.Image.prior im (v.start t) (votes _ _ _ _ _ _) in'.1 in'.2 live.le
    (by rw [pc]; cases p <;> decide)
  exact (Stall.mono (c := C) (from'.trans a) (b.le.trans live.le)).trans_lt (past f b live (by rw [vote]; exact calm.2 p))

/-- A lane gone past a fill's end has made its payments. -/
theorem passed {x : Actor} (le : v.entry (place h u x) ≤ (C.runs (place h u x)).length)
    (hi : i ≤ (v.book (place h u x)).last) (lt : m < K)
    (done : ∀ w : Iterations.Load.Worker v win (place h u x), opens w le i (m+1) ≤ f.stop x) : Passed f win x (i*K+m) := by
  intro w
  have reach := done w
  obtain ⟨S,E,all⟩ := fills w le
  obtain ⟨y,glue,_⟩ := all i hi
  obtain ⟨low,ok,small,⟨p,im⟩,_⟩ := y.row m lt
  have rank : ℓ.clusters.rank (place h u x).1 = x.1.1 := place_rank h u x
  have bound := (f.cursor x).bound
  have at_ {site : Part → Nat} (lines : ∀ p, p.waitAt ≤ site p ∧ site p ≤ p.closeAt) {on : Bool}
      (z : (v.run (place h u x)).Site ⟨S i m,E i m⟩ (site p) on) (yes : on) : ∃ k < f.stop x, w.At site (i*K+m) k := by
    obtain ⟨k,near,occ⟩ := z.complete yes (show E i m ≤ _ by omega)
    have near : k < E i m := near
    have lo : S i m ≤ k := occ.lo
    exact ⟨k,by omega,glue m lt k (by omega) (by omega) occ.live p im site occ.pc lines⟩
  refine ⟨fun on => at_ (site := Part.armAt) (fun p => by cases p <;> decide) im.arm (by rwa [rank]),
    fun on d => at_ (site := fun p => p.copy (ℓ.clusters.rank (place h u x).1) d) (fun p => by
      have := p.copy_within (ℓ.clusters.rank (place h u x).1) d
      unfold Part.armAt Part.waitAt at *; omega) (im.send d) on⟩

end Load
end Lachesis.Gemm.Moves
