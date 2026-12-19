import Proofs.AdamW.Output.Paths

/-!
# The complete tape consists of entry, loop visits and exit

Every complete thread runs the checked paths. Visit counters advance by 2048 even if a thread has no active index in a tail. The same tape cuts serve to locate every write and to prove that every assigned element is visited.
-/

namespace Lachesis.Adam

open Front Flow

set_option maxRecDepth 4096

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {rs : List (StepOut Loc)}

private theorem fold_set_fault (s : State) (vs : List (Nat × (Val × Nat))) :
    ((vs.foldl (fun z p => z.set p.1 p.2.2) s).adv).fault = s.fault := by
  induction vs generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (s.set p.1 p.2.2)

private theorem calm_fault {e : Env Nat Loc} {s z : State} {r : StepOut Loc}
    (hc : ∀ gi ∈ e.code, gi.2.calm = true) (hv : Valid e s r z) : z.fault = false := by
  have hf := hv.fault
  unfold Valid at hv
  split at hv
  next g op hline =>
    rcases post_of_step hv with ⟨_,ch,ho⟩ | ⟨_,rfl,rfl⟩
    · have hm := hc _ (List.mem_of_getElem? hline)
      cases op <;> simp [Instr.calm] at hm
      all_goals
        simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.some.injEq,Option.pure_def,Prod.mk.injEq] at ho
        casesm* (∃ _, _), (_ ∧ _)
        subst_vars
        first | exact hf | exact (fold_set_fault _ _).trans hf
    · exact hf
  next => contradiction

private theorem tape_final (x : Tape (ℓ.env d t.1 t.2) rs) (hd : Decoded d) : x.Live rs.length := by
  refine ⟨le_rfl,?_⟩
  cases h : rs.length with
  | zero => rw [x.start]; rfl
  | succ n =>
    have hs := x.step (List.getElem?_eq_getElem (show n < rs.length by omega))
    exact calm_fault (by rw [(ℓ.kenv d t.1 t.2).code]; exact hd.2.2.2.2.1) hs

variable (ℓ d t) in
/-- The checked data about one iteration, including the memory calls and the ancestry of each store. -/
structure Visit (x : Tape (ℓ.env d t.1 t.2) rs) (c base : Nat) where
  path : Path
  inRange : c < count ℓ t.1
  aligned : c % 2048 = 0
  nonempty : path.log ≠ []
  header : Holds (values ℓ t c) (bank (live (ℓ.arg 10))) (x.st base)
  follows : x.Follows base (values ℓ t c) path
  segment : Origin.Segment x base (pathCode d.body path)
  transfers : (calls path).map (some ∘ Prod.snd) = (tensors (active (count ℓ t.1) c t.2)).map Transfer.call
  arithmetic : ∀ i < active (count ℓ t.1) c t.2, ∀ j < 3,
    let code := pathCode d.body path
    storeMatches code (Origin.tables (fun _ => false) code)
      (storePos path (active (count ℓ t.1) c t.2) i j) ((outputExpr (ℓ.arg 10) j).origin (leaf (ℓ.arg 10) code path i))

inductive Visits (x : Tape (ℓ.env d t.1 t.2) rs) : Nat → Nat → Prop
  | last {c base : Nat} (v : Visit ℓ d t x c base)
      (h : rs[base+v.path.log.length]? = some ⟨[[.exit]],[]⟩)
      (endAt : rs.length = base+v.path.log.length+1)
      (done : count ℓ t.1 ≤ c+2048) : Visits x c base
  | more {c base : Nat} (v : Visit ℓ d t x c base)
      (rest : Visits x (c+2048) (base+v.path.log.length)) : Visits x c base

variable {x : Tape (ℓ.env d t.1 t.2) rs}

theorem checked_visits (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hp : ∀ r ∈ rs, Inputs ℓ d r) (he : Exited (ℓ.env d t.1 t.2) (x.st rs.length))
    {c base fuel : Nat} (h : c < count ℓ t.1) (ha : c % 2048 = 0) (hsteps : count ℓ t.1 ≤ c+2048*fuel)
    (hl : x.Live base) (hpc : (x.st base).pc = loopPC (ℓ.arg 10))
    (hb : Holds (values ℓ t c) (bank (live (ℓ.arg 10))) (x.st base)) : Visits x c base := by
  have dec := Decoded.of hd
  have hcode := (ℓ.kenv d t.1 t.2).code
  have hfinal := tape_final x dec
  have hw : (ℓ.env d t.1 t.2).window = 0 := window_zero hc.cluster
  induction fuel generalizing c base with
  | zero => omega
  | succ fuel ih =>
    let n := active (count ℓ t.1) c t.2
    let again := decide (c+2048 < count ℓ t.1)
    have hcheck := loopOutputCheck_ok hd hc.mode (n := n)
      (Nat.lt_succ_of_le (min_le_left _ _)) again
    simp only [loopOutputCheck,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    obtain ⟨p,hpath,⟨htransfer,hcut⟩,harith⟩ := hcheck
    have hwalk := hpath
    unfold loopPath at hwalk
    rw [← hcode] at hwalk
    have halign : c % 512 = 0 := by omega
    obtain ⟨hf,hs⟩ := replay hw (tests_ok hc h)
      (tensors_ok hc dec.2.2.2.1 h halign) hp he hfinal hl hpc hb hwalk
    have hs' : Origin.Segment x base (pathCode d.body p) := by rwa [hcode] at hs
    let v : Visit ℓ d t x c base :=
      ⟨p,h,ha,(walk_order hwalk).2.2,hb,hf,hs',htransfer,
        fun i hi j hj => List.all_eq_true.mp (List.all_eq_true.mp harith _ (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)⟩
    have hlive : x.Live (base+p.log.length) := by simpa [pathCode] using hs.live
    have hpost := hf.finish hlive
    change (x.st (base+p.log.length)).pc = p.next ∧ Holds _ p.bank _ at hpost
    by_cases hn : c+2048 < count ℓ t.1
    · simp only [again,decide_eq_true hn,finish,↓reduceIte] at hcut
      obtain ⟨hpc',hb'⟩ := header_ok (by simpa only [hpost.1] using hcut) hpost.2 (next_eval hc h)
      exact .more v (ih hn (by omega) (by omega) hlive hpc' hb')
    · simp only [again,decide_eq_false hn,finish,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at hcut
      have hx : (ℓ.env d t.1 t.2).code[(x.st (base+p.log.length)).pc]? = some (none,.exit) := by
        rw [hpost.1,hcut,hcode]
        exact dec.2.2.2.2.2.2.1
      have hlt : base+p.log.length < rs.length := by
        have hu := hlive.1
        by_contra! hh
        have eq : base+p.log.length = rs.length := by omega
        rw [eq] at hx
        simp only [Exited] at he
        rw [he] at hx
        cases hx
      obtain ⟨hr,hs⟩ := valid_exit hx (x.step (List.getElem?_eq_getElem hlt))
      have hrec := (List.getElem?_eq_getElem hlt).trans (congrArg some hr)
      have he' : Exited (ℓ.env d t.1 t.2) (x.st (base+p.log.length+1)) := by
        rw [hs,Exited]
        exact List.getElem?_eq_none le_rfl
      have hend : rs.length = base+p.log.length+1 := by
        by_contra! hh
        have hv := x.step (List.getElem?_eq_getElem (show base+p.log.length+1 < rs.length by omega))
        unfold Valid at hv
        rw [he'] at hv
        exact hv
      exact Visits.last v hrec hend (le_of_not_gt hn)

theorem checked_entry (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hp : ∀ r ∈ rs, Inputs ℓ d r) (he : Exited (ℓ.env d t.1 t.2) (x.st rs.length)) :
    ∃ p : Path, x.Follows 0 (values ℓ t 0) p ∧
      p.log.length ≤ rs.length ∧ (calls p).map (some ∘ Prod.snd) = (params (ℓ.arg 10)).map Transfer.call ∧
      Visits x 0 p.log.length := by
  have dec := Decoded.of hd
  have hcheck := entryOutputCheck_ok hd hc.mode
  simp only [entryOutputCheck,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨p,hpath,hcall,hh⟩ := hcheck
  unfold entryPath at hpath
  rw [← (ℓ.kenv d t.1 t.2).code] at hpath
  have hf := tape_final x dec
  have hstart : x.Live 0 := by rw [Tape.Live,x.start]; exact ⟨Nat.zero_le _,rfl⟩
  obtain ⟨hfollow,hseg⟩ := replay (window_zero hc.cluster) (enter_ok hc)
    (params_ok hc dec.2.2.2.1) hp he hf hstart (by rw [x.start]; rfl)
    (by rw [x.start]; exact initial_ok hc dec) hpath
  have hl : x.Live p.log.length := by simpa [pathCode] using hseg.live
  obtain ⟨hpc,hb⟩ := hfollow.finish (by simpa using hl)
  obtain ⟨hpc',hb'⟩ := header_ok (u := 0) (by simpa only [hpc] using hh) hb rfl
  simp only [Nat.zero_add] at hpc' hb'
  have hh := hc.bounds t.1
  exact ⟨p,hfollow,hl.1,hcall,checked_visits hd hc hp he hh.2.2.1 rfl
    (by omega : count ℓ t.1 ≤ 0+2048*count ℓ t.1) hl hpc' hb'⟩

#print axioms checked_visits
#print axioms checked_entry

end Lachesis.Adam
