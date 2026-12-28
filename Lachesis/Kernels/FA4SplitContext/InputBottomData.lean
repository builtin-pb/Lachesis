import Kernels.FA4SplitContext.InputLow
import Proofs.Kit.ByLocation

/-! # Protection of the handle and unused bytes -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Exec
open Corr.Fix.Output (atByte)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j i k : Nat} {w d : H.E} {t : S.Thread}
  {y : Ev Location} {done : Prop}

theorem initial (hw : H.X.IsInit w) (hit : H.X.In w (atByte x j)) :
    (H.X.wv w).obj = false := by
  obtain ⟨l,v,ev⟩ := hw
  rw [In,fp,ev,List.mem_singleton] at hit
  subst l
  rw [wv,ev,H.graph.initial_value ev]
  simp only [atByte,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem home (H : History c S p f a) (x j : Nat) : H.X.home (atByte x j)=(1,x) := by
  obtain ⟨_,_,_,_,_,_,_,_,locality,_⟩ := H.graph
  rw [locality]
  simp only [atByte,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem origin (ht : t.1.val=1) (hx : t.2.1.val=x)
    (ev : H.X.ev w=.own t (t,i) k y) :
    H.X.originCta w=H.X.home (atByte x j) := by
  rw [home,originCta,ev]
  simp only [ctaOf,thOf,ev,H.cta_location,ht,hx]

theorem Writer.local_data (h : Writer H x w) :
    H.X.Data w ∧ H.X.originCta w=H.X.home (atByte x j) := by
  obtain ⟨_,_,_,_,_,ht,hx,_,st,_⟩ := h
  exact ⟨.write st.event,origin ht hx st.event⟩

theorem Writer.num (h : Writer H x w) : ∃ n, H.X.wv w=.num n := by
  obtain ⟨_,_,_,_,_,_,_,_,st,_⟩ := h
  rw [wv,acc?,st.event]
  exact ⟨_,rfl⟩

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (hi : j<316) (no : keep (1024+j) = false)
include F D G R U hi no

private theorem local_data (ni : ¬H.X.IsInit d)
    (mem : H.X.IsMemOp d) (hit : H.X.In d (atByte x j)) :
    H.X.Data d ∧ H.X.originCta d=H.X.home (atByte x j) := by
  by_cases wr : H.X.Writes d
  · exact (store F D G R U hi no wr ni hit).local_data
  have rd := mem.resolve_right wr
  cases ev : H.X.ev d with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit =>
    have := high F D G R U ev hit wr
    omega
  | own t q k y =>
    have ht := (Option.some.inj (H.owner ev hit)).symm
    obtain ⟨i,m,rfl,raw⟩ := H.own ev
    obtain ⟨r,hr,idx⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.Reads,acc?,ev] at rd ⊢
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
    rw [In,fp_own ev] at hit
    have use : atByte x j ∈ b.fp := lone.mem.mp hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp idx
    have hs' := List.mem_of_getElem? hs
    have hj' := List.mem_of_getElem? hj
    have noisy : ¬Seed.Quiet r := by
      intro quiet
      rcases quiet.2 _ hs' _ hj' _ use with ⟨_,_,h⟩|⟨_,_,_,_,h⟩ <;> cases h
    obtain ⟨s,_,_,pc,kn,run,next⟩ := inspect F ht ev hr noisy
    have start : body s.pc := by rw [pc]; rfl
    have base := fixedAlong ht (fixedSeed pc kn) start run
    rcases ((test H ht).route ht pc kn run next).own with grant|load|apart
    · have asked := announced H ht base (Matrix.WordGuard.widthAlong ht pc run) grant next
      exact (wr (writer F ht ev hr idx use asked).written.1).elim
    · obtain ⟨v,rfl⟩ := handle H ht base load next
      rcases k with _|k <;> cases m <;> cases idx
      obtain ⟨_,_,eq⟩ := W15.shared_byte use
      have hx : x = t.2.1.val := by simp [atByte] at eq; exact eq.1
      exact ⟨.read ev,origin ht hx.symm ev⟩
    exact (apart st hs' b hj' _ use x j no rfl).elim

theorem protect_data (x : Nat) : H.X.Protected (atByte x j) done := by
  let T := fun e => ¬H.X.IsInit e ∧ H.X.IsMemOp e ∧ H.X.Data e ∧
    H.X.originCta e=H.X.home (atByte x j)
  have classify {e} (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e)
      (hl : H.X.In e (atByte x j)) : T e :=
    ⟨ni,mem,local_data F D G R U hi no ni mem hl⟩
  refine Protected.of_data (T:=fun e => T e ∧ H.X.In e (atByte x j)) H.ok
    (fun ni mem hl => ⟨classify ni mem hl,hl⟩)
    (fun _ _ => initial) (fun h => h.1.2.2.1) (fun h _ => h.1.2.2.2)
    (fun h wr => (store F D G R U hi no wr h.1.1 h.2).num) ?_ ?_
  · intro e d he hd hl hk wr ne _
    have a := store F D G R U hi no wr he.1.1 hl
    rcases area F D G R U hi no hd.1.2.1 hd.1.1 hk with b|⟨_,w,writes,ni,here,_,before⟩
    · exact (ne (a.unique b)).elim
    obtain rfl := a.unique (store F D G R U hi no writes ni here)
    exact .inl before
  intro e he hl rd
  obtain ⟨w,wr,ni,hit,ne,before⟩ := low_feed F D G R U hi rd he.1.2.2.1.1 hl
  exact ⟨w,⟨classify ni (.inr wr) hit,hit⟩,wr,hit,ne,before⟩

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.protect_data
