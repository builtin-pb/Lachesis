import Proofs.FA4.Flow.Instance
import Proofs.Kit.Flow.Retire

/-!
# From a checked interval to a segment of a run

An inspection of a path may check any additional properties of the log. Its result and the inductive assertion are checked together so that no path has to be evaluated twice. The state after an interval is required only if it is live.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)

namespace Slice

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {wins : Thread ℓ → Bool} {base c i j : Nat} {s : Slice} {inspect : Inspection}

def Ready (w : Bool) (x : ThreadTape d runs t) (s : Slice) (i : Nat) : Prop :=
  let a := s.frame (passes ℓ t.1) (keys ℓ) t.2 w
  x.Live i → (x.st i).pc = start t.2 a.stage ∧
    Flow.Holds (s.word ℓ (loadedBase x) t.1) (bank (header (setup d.body.toArray t.2) a)) (x.st i)

def Expected (inspect : Inspection) (ℓ : KLaunch) (d : KDecoded) (base : Nat) (t : Thread ℓ)
    (w : Bool) (s : Slice) (l : Log) : Prop :=
  let n := passes ℓ t.1
  let k := keys ℓ
  ∃ u v, s.Legal ℓ base t.1 t.2 u v ∧ inspect d.body.toArray (s.frame n k t.2 w) (s.go n k t.2) u v l

def AtEnd (w : Bool) (x : ThreadTape d runs t) (s : Slice) (j : Nat) : Prop :=
  if s.o ≤ passes ℓ t.1 then Ready w x (s.next (passes ℓ t.1) (keys ℓ) t.2) j
  else x.Live j → Exited ((ℓ.prog d).env t) (x.st j)

theorem choose (x : ThreadTape d runs t) (w : Bool) (s : Slice) (i : Nat) :
    ∃ u v, s.Legal ℓ (loadedBase x) t.1 t.2 u v ∧
      ∀ pc a, (settings (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) (s.go (passes ℓ t.1) (keys ℓ) t.2)
        u v).choose pc = some a → a = x.choice i pc := by
  by_cases ht : 256 ≤ t.2.val ∧ t.2.val < 384
  · cases hs : s.stage (passes ℓ t.1) (keys ℓ) with
    | loop =>
      refine ⟨x.choice i 3567,x.choice i 3792,?_,?_⟩
      · simp [Legal,hs,flags,corrector,ht.1,ht.2]
      · intro pc a h
        simp only [settings,frame,hs,ht, and_self, ↓reduceIte,config] at h
        split at h <;> [skip; split at h]
        all_goals first | contradiction | subst pc; exact (Option.some.inj h).symm
    | tail =>
      exact ⟨s.guardRow ℓ (loadedBase x) t.1 t.2 0,s.guardRow ℓ (loadedBase x) t.1 t.2 1,
        by simp [Legal,hs,flags,corrector,ht.1,ht.2],by simp [settings,frame,hs]⟩
    | _ =>
      all_goals exact ⟨false,false, by simp [Legal,hs], by simp [settings,frame,hs]⟩
  · exact ⟨false,false, by simp [Legal]; grind, by simp [settings,frame,ht]⟩

theorem ready_zero (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (x : ThreadTape d runs t) (w : Bool) : Ready w x first 0 := by
  have hs := reads_sregs
  rw [hd] at hs
  have hs' : d.sregs = [.tid .x,.ctaid .x,.nctaid .x] := Option.some.inj hs
  have ht : t.2.val < ℓ.block.1 := by
    rw [block_of hd hc.admits]
    exact (hc.threads hd) ▸ t.2.isLt
  have hcta : t.1.val < ℓ.grid.1 := by rw [← hc.grid_size]; exact t.1.isLt
  intro _
  refine ⟨by rw [x.start]; rfl,?_⟩
  rw [x.start]
  change Flow.Holds _ (bank (init t.2.val)) _
  apply holds_bank
  intro z hz
  have hreg (r : Nat) : (((ℓ.prog d).env t).start.regs r) =
      d.sregs[r]?.map (Front.sregOf (ℓ.clusters) ℓ.block ℓ.gridid t.1 ((ℓ.prog d).env t)) := by
    rfl
  simp only [init,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · refine ⟨t.2.val,?_,fits_term.mpr rfl⟩
    rw [hreg, hs']
    change some (t.2.val % ℓ.block.1) = _
    rw [Nat.mod_eq_of_lt ht]
  · refine ⟨t.1.val,?_,fits_term.mpr ?_⟩
    · rw [hreg, hs']
      change some (t.1.val % ℓ.grid.1) = _
      rw [Nat.mod_eq_of_lt hcta]
    · change work ℓ t.1 0 = _
      simp [work]
  · exact ⟨ℓ.grid.1,by rw [hreg,hs']; rfl,fits_term.mpr rfl⟩

/-- The allocating warp has only register computations and an exit left
after the deallocation. The fall-through may have any meeting count. -/
def Retires (x : ThreadTape d runs t) (i : Nat) (p : Path) : Prop :=
  ∀ j pc c, p.log[j]? = some (pc,some c) → x.Live (i+j) → c.tag = .dealloc →
    ∀ u : State, u.pc = pc+1 → u.fault = false → u.regs = (x.st (i+j)).regs →
      ∀ tail, Prog.Later ((ℓ.prog d).env t) u tail → ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩

private theorem follow (H : Inputs ℓ d runs wins) (x : ThreadTape d runs t)
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2) (hzero : s.o = 0 → i = 0)
    (hr : Ready (wins t) x s i) {u v : Bool} {p : Path}
    (hl : s.Legal ℓ (loadedBase x) t.1 t.2 u v)
    (hdir : ∀ pc a, (settings (s.frame (passes ℓ t.1) (keys ℓ) t.2 (wins t))
      (s.go (passes ℓ t.1) (keys ℓ) t.2) u v).choose pc = some a → a = x.choice i pc)
    (hp : checkPath d.body.toArray (setup d.body.toArray t.2) (s.frame (passes ℓ t.1) (keys ℓ) t.2 (wins t))
      (s.go (passes ℓ t.1) (keys ℓ) t.2) u v = some p)
    (hend : exitOK d.body.toArray (setup d.body.toArray t.2) (s.frame (passes ℓ t.1) (keys ℓ) t.2 (wins t))
      (s.go (passes ℓ t.1) (keys ℓ) t.2) p) :
    x.Follows i (s.word ℓ (loadedBase x) t.1) p ∧ Retires x i p := by
  let a := s.frame (passes ℓ t.1) (keys ℓ) t.2 (wins t)
  let g := s.go (passes ℓ t.1) (keys ℓ) t.2
  let red := simplify (rules a g u v)
  let entry := a.stage == Stage.entry
  let e := (ℓ.prog d).env t
  have hw : (settings a g u v).window = e.window := by
    have hz : e.window = 0 := by
      change (ℓ.clusters).rank t.1.val * PTX.ctaSharedWindow = 0
      rw [KLaunch.clusters, H.contract.cluster]
      simp [Lachesis.Front.Clusters.rank, Lachesis.Front.Clusters.place, Nat.mod_one]
    rw [hz]
    unfold settings
    split <;> rfl
  have hcta : t.1.val < ℓ.grid.1 := by rw [← H.contract.grid_size]; exact t.1.isLt
  have hsnd : Sound (s.word ℓ (loadedBase x) t.1) red := (hs.rules H.contract hcta hl).sound
  have he : entry → i = 0 ∧ vars ℓ (loadedBase x) t.1 (s.o-1) s.j 0 = loadedBase x := by
    intro hh
    refine ⟨hzero ?_,rfl⟩
    simp only [entry,a,frame,beq_iff_eq,stage] at hh
    split_ifs at hh; assumption
  have replies : x.Replies i (settings a g u v) (s.word ℓ (loadedBase x) t.1) p.log := by
    have hcfg : (settings a g u v).reply = (config entry (wins t) red u v).reply := by
      unfold settings; split <;> rfl
    unfold Tape.Replies
    rw [hcfg]
    exact H.replies x hsnd he u v p.log
  have sound : Sound (s.word ℓ (loadedBase x) t.1) (settings a g u v).reduce := by
    have hcfg : (settings a g u v).reduce = red := by unfold settings; split <;> rfl
    rw [hcfg]
    exact hsnd
  have follows := x.follows hw sound (fun hi => ⟨x.first _,hr hi⟩) hdir hp replies
  refine ⟨follows,?_⟩
  intro j pc c hit live tag z hpc hf hrz tail later
  obtain ⟨endpc,check⟩ := Bool.and_eq_true_iff.mp hend
  have hh := List.all_eq_true.mp check _ (List.mem_of_getElem? hit)
  simp only [Option.all_some,tag,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hh
  have drain : a.stage = .drain := hh.1
  have finish : p.next = e.code.length := by
    rw [ite_eq_left drain] at endpc
    exact beq_iff_eq.mp endpc
  have definite : ∀ k, (settings a g u v).choose k = none := by simp [settings,drain]
  have eq := (follows.atPC hit live).1
  subst pc
  refine x.retire hw sound definite (fun hi => ⟨x.first _,hr hi⟩) hp replies finish hit live ?_
    (by rw [tag]; decide) ?_ hpc hf hrz later
  · rintro z ds _ ⟨args,data,hz,_⟩
    rw [tag] at hz
    exact (dealloc_port hz).1
  · intro q y hy hlt
    have := List.all_eq_true.mp hh.2 _ hy
    simpa [not_le_of_gt hlt] using this

theorem interval (cert : Checked inspect d) (H : Inputs ℓ d runs wins) (x : ThreadTape d runs t)
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2) (hzero : s.o = 0 → i = 0)
    (hr : Ready (wins t) x s i) :
    ∃ p : Path, Expected inspect ℓ d (loadedBase x) t (wins t) s p.log ∧
      p.log.Pairwise (fun x y => x.1 < y.1) ∧ (∀ z ∈ p.log, z.1 < d.body.length) ∧
      x.Follows i (s.word ℓ (loadedBase x) t.1) p ∧ Retires x i p ∧ AtEnd (wins t) x s (i+p.log.length) := by
  have ht : t.2.val < 512 := by rw [← H.contract.threads H.decode]; exact t.2.isLt
  obtain ⟨u,v,hl,hd⟩ := choose x (wins t) s i
  obtain ⟨p,hp,hend,hinspect⟩ := Checked.path cert (hs.sample (w := wins t) ht hl)
  obtain ⟨hx,hret⟩ := follow H x hs hzero hr hl hd hp hend
  replace hend := (Bool.and_eq_true_iff.mp hend).1
  have hy := walk_order hp
  refine ⟨p,⟨u,v,hl,hinspect⟩,hy.1,?_,hx,hret,?_⟩
  · exact fun z hz => by simpa only [List.size_toArray] using (hy.2.1 z hz).2
  unfold AtEnd
  split
  · rename_i ha
    have hh : s.stage (passes ℓ t.1) (keys ℓ) ≠ .drain := by
      unfold stage
      split_ifs <;> first | decide | omega
    have ht' : (s.frame (passes ℓ t.1) (keys ℓ) t.2 (wins t)).stage ≠ .drain := hh
    simp only [ite_eq_right ht',hs.advance (keys_range ℓ).1 ha,
      Bool.and_eq_true,beq_iff_eq] at hend
    intro hi
    obtain ⟨hpc,hb⟩ := hx.finish hi
    exact ⟨hpc.trans hend.1,hs.transport ha hb hend.2⟩
  · rename_i ha
    have hh : (s.frame (passes ℓ t.1) (keys ℓ) t.2 (wins t)).stage = .drain := by
      simp [frame,stage,show s.o ≠ 0 by omega, show passes ℓ t.1 < s.o by omega]
    simp only [ite_eq_left hh,beq_iff_eq,List.size_toArray] at hend
    intro hi
    have hpc := (hx.finish hi).1
    change d.body[_]? = none
    rw [hpc,hend]
    simp

end Slice

end Lachesis.FA4.Cut
