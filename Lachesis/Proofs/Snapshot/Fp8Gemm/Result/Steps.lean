import Proofs.Snapshot.Fp8Gemm.Cells.Fill
import Proofs.Snapshot.Fp8Gemm.Moves.Fills
import Proofs.Snapshot.Fp8Gemm.Iterations.Product
import Proofs.Snapshot.Fp8Gemm.Iterations.Earlier

/-! # The multiplies of a visit, one after another

Iteration `κ` of a visit multiplies four times, slice `j` at line `(product j).pc`, so the `q`-th multiply of the visit is
slice `q % 4` of iteration `q / 4`. Each has the one before it earlier in the visit, and all but the first add to what is
in the accumulator. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Relay Prologue

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {win : Nat → Nat → Fin 32} {i k n κ q p : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem opening_doors : doors program.body 895 894 1002 := by by_reduction
theorem adding : program.body[1000]? = some (none,.alu .mov 750 [.imm 1]) ∧ Interval.check ⟨1001,1002,[750]⟩ program.body ∧
    intact 895 1000 [750] program.body := ⟨by by_reduction,by by_reduction,by by_reduction⟩
/-- The three later slices add: the flag's test, the constant it tests, and that both are kept. -/
theorem later : ∀ x ∈ [(946,798,796,944),(965,816,814,963),(984,834,832,982)],
    program.body[x.1]? = some (none,.alu (.setp .ne 32 false) x.2.1 [.reg x.2.2.1,.imm 0]) ∧
    Interval.check ⟨x.1+1,x.1+1,[x.2.1]⟩ program.body ∧
    program.body[x.2.2.2]? = some (none,.alu .mov x.2.2.1 [.imm 1]) ∧ Interval.check ⟨x.2.2.2+1,x.1,[x.2.2.1]⟩ program.body := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
end

/-- Line `j` of the four multiplies. -/
def line (j : Fin 4) : Nat := (Mma.product j).pc

theorem line_mono {j j' : Fin 4} : line j < line j' ↔ j < j' := by revert j j'; decide

/-- An iteration's first record follows the line before the loop or the loop's last. -/
theorem follows (w : Mma.Worker v win t) (le : v.entry t ≤ L) (hi : i ≤ (v.book t).last) (small : κ < Iterations.count ℓ)
    (live : Mma.opens w le i κ ≤ L) : ∃ m, Mma.opens w le i κ = m+1 ∧ ((X).st m).pc = if κ = 0 then 894 else 1002 := by
  obtain ⟨y,-⟩ := Mma.fills w le hi
  have pc := (y.row κ small).2.2.2.1.start live
  rw [Mma.lo] at pc
  have first := (v.header t w.role hi ((y.enter.le.trans (y.mono (Nat.zero_le _) small.le)).trans live)).1
  have ahead : v.head t i < Mma.opens w le i κ := by
    refine lt_of_le_of_ne (y.enter.le.trans (y.mono (Nat.zero_le _) small.le)) fun e => ?_
    rw [← e,first] at pc; exact absurd pc (by decide)
  obtain ⟨m,eq⟩ : ∃ m, Mma.opens w le i κ = m+1 := ⟨_,(Nat.sub_add_cancel (Nat.zero_lt_of_lt ahead)).symm⟩
  rw [eq] at pc live ahead
  refine ⟨m,eq,?_⟩
  have at_ := (X).door opening_doors live pc
  cases κ with
  | zero =>
    have := (y.enter.inside (k := m) (by omega) (by omega) (by omega)).2
    exact at_.resolve_right (by omega)
  | succ κ =>
    have := y.grows (show κ < Iterations.count ℓ by omega)
    have := (y.within κ (by omega) m (by omega) (by omega) (by omega)).1
    exact at_.resolve_left (by omega)

/-- Record `k` is the `q`-th multiply of visit `i`. -/
structure Step (w : Mma.Worker v win t) (i q k : Nat) : Prop where
  live : k < L
  at_ : w.At (line ⟨q%4,Nat.mod_lt _ (by decide)⟩) (i*Iterations.count ℓ+q/4) k
  small : q/4 < Iterations.count ℓ

theorem line_marked (j : Fin 4) : Mma.marked (line j) ∧ 916 < line j ∧ line j < 997 := by
  revert j; unfold Mma.marked; decide

namespace Step
variable {w : Mma.Worker v win t} {q' k' : Nat}

theorem begun (s : Step w i q k) : v.entry t ≤ L :=
  (v.lower t 0).trans ((w.track.row _ (Nat.zero_le _) s.at_.bound).1.trans (s.at_.lo.trans s.live.le))

/-- The visit of a step, and its iteration's stretch. -/
theorem located (s : Step w i q k) : v.Within t i k ∧ Mma.opens w s.begun i (q/4) ≤ k ∧
    Mma.pass v win t (i*Iterations.count ℓ+q/4) ⟨Mma.opens w s.begun i (q/4),Mma.opens w s.begun i (q/4+1)-1⟩ ∧
      k ≤ Mma.opens w s.begun i (q/4+1)-1 := by
  obtain ⟨i',at_,κ,small,eq,lo,hi,p⟩ := Mma.locate w s.begun s.at_ (by have := (line_marked ⟨q%4,Nat.mod_lt _ (by decide)⟩).2.1; omega) (line_marked _).1
  obtain ⟨rfl,rfl⟩ := split (h := h) s.small small eq
  exact ⟨at_,lo,p,by omega⟩

theorem within (s : Step w i q k) : v.Within t i k := s.located.1

/-- The elected lane's multiplies come in order. -/
theorem order (s : Step w i q k) (s' : Step w i q' k') (lt : q < q') : k < k' := by
  rcases Nat.lt_or_ge (q/4) (q'/4) with a|a
  · have before := w.track.order _ _ (Nat.zero_le _) (show i*Iterations.count ℓ+q/4 < i*Iterations.count ℓ+q'/4 by omega) s'.at_.bound
      (s'.at_.lo.trans s'.at_.live)
    exact s.at_.hi.trans_lt (before.trans_le s'.at_.lo)
  obtain eq : q/4 = q'/4 := by omega
  by_contra! le
  have at' := s'.at_
  rw [← eq] at at'
  have := at'.image.mono at'.lo le s.at_.hi s.at_.live
  rw [at'.pc,s.at_.pc] at this
  have := line_mono.mpr (show (⟨q%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) < ⟨q'%4,Nat.mod_lt _ (by decide)⟩ from
    Fin.lt_def.mpr (by simp only; omega))
  omega

theorem unique (s : Step w i q k) (s' : Step w i q k') : k = k' :=
  (s.at_.image.issued _).unique s.at_.toOccurs s'.at_.toOccurs

/-- Every multiply but the first has one before it. -/
theorem before (yes : won win t = true) (s : Step w i (q+1) k) : ∃ j, Step w i q j := by
  rcases Nat.eq_zero_or_pos ((q+1)%4) with z|z
  · have eq : i*Iterations.count ℓ+(q+1)/4 = i*Iterations.count ℓ+q/4+1 := by omega
    obtain ⟨im,live,lt⟩ := finished w.track s.at_.toOccurs s.at_.bound (show i*Iterations.count ℓ+q/4 < _ by omega)
    obtain ⟨j,jl,occ⟩ := (im.issued ⟨q%4,Nat.mod_lt _ (by decide)⟩).complete yes live
    exact ⟨j,by have := s.live; omega,⟨occ,by have := s.at_.bound; omega⟩,by have := s.small; omega⟩
  have eq : (q+1)/4 = q/4 := by omega
  have at_ := s.at_
  rw [eq] at at_
  obtain ⟨j,jl,occ⟩ := (at_.image.issued ⟨q%4,Nat.mod_lt _ (by decide)⟩).earlier yes ⟨at_.lo,at_.hi⟩ at_.live
    (by rw [at_.pc]; exact line_mono.mpr (Fin.lt_def.mpr (by simp only; omega)))
  exact ⟨j,jl.trans s.live,⟨occ,at_.bound⟩,by have := s.small; omega⟩

/-- **The first multiply of a visit starts the accumulator, and every other adds to it.** -/
theorem flag (s : Step w i q k) (real : ∀ t, (v.run t).Sound) :
    ((X).st k).regs (Mma.product ⟨q%4,Nat.mod_lt _ (by decide)⟩).cond = some (if q = 0 then 0 else 1) := by
  have live := s.live
  have pc := s.at_.pc
  have steady {p x y z : Nat} (mem : (p,x,y,z) ∈ [(946,798,796,944),(965,816,814,963),(984,834,832,982)]) (low : z < p) (here : ((X).st k).pc = p+1) :
      ((X).st k).regs x = some 1 := by
    obtain ⟨one,two,three,four⟩ := later _ mem
    rw [show (1 : Nat) = AluOp.apply (.setp .ne 32 false) [1,0] by decide]
    refine (X).calculate (xs := [1,0]) (v.start t) rfl live.le two one (by omega) here.le fun m lt at_ => ?_
    have := (X).calculate (xs := [1]) (v.start t) rfl (lt.le.trans live.le) four three (by rw [at_]; exact low) at_.le
      (fun _ _ _ => rfl)
    simp [TState.val,this,AluOp.apply]
  by_cases first : q%4 = 0
  swap
  · have : q%4 = 1 ∨ q%4 = 2 ∨ q%4 = 3 := by omega
    rw [ite_eq_right (by omega)]
    rcases this with e|e|e <;> simp only [e] at pc ⊢
    · exact steady (p := 946) (x := 798) (y := 796) (z := 944) (by decide) (by decide) pc
    · exact steady (p := 965) (x := 816) (y := 814) (z := 963) (by decide) (by decide) pc
    exact steady (p := 984) (x := 834) (y := 832) (z := 982) (by decide) (by decide) pc
  simp only [first] at pc ⊢
  replace pc : ((X).st k).pc = 928 := pc
  change ((X).st k).regs 780 = _
  obtain ⟨inside,lo,im,hi⟩ := s.located
  obtain ⟨m,eq,before⟩ := follows w s.begun inside.bound s.small (lo.trans live.le)
  have start := im.start (lo.trans live.le)
  rw [Mma.lo] at start
  have pcs := im.mono
  dsimp only at start pcs
  generalize Mma.opens w s.begun i (q/4) = first at eq start pcs lo
  generalize Mma.opens w s.begun i (q/4+1)-1 = last at pcs hi
  obtain ⟨z,lz,ez,_,all,same⟩ := (Cells.follows (v := v) t).entered (by rw [v.start]; rfl) (real t) Cells.adds_kept live
    (by simp only [Region.span,pc]; decide)
  have pz : ((X).st z).pc = 927 := by simpa [Region.span] using ez
  have from_ : first ≤ z := by
    by_contra! early
    have := all _ early lo
    rw [start] at this; revert this; decide
  have at715 : ((X).st first).regs 750 = some (if q = 0 then 0 else 1) := by
    have lm : m < L := by omega
    obtain ⟨g,o,site,_,frame⟩ := ((X).step (List.getElem?_eq_getElem lm)).frame
    change program.body[_]? = _ at site
    by_cases zero : q = 0
    · rw [ite_eq_left (by omega)] at before
      rw [ite_eq_left zero]
      rw [before] at site
      cases site.symm.trans Cells.still
      rw [eq,frame 750 (by simp [Instr.dsts])]
      exact (X).calculate (xs := [0]) (v.start t) rfl lm.le Cells.zeroed_kept Cells.zeroed (by omega) before.le (fun _ _ _ => rfl)
    rw [ite_eq_right (by omega)] at before
    rw [ite_eq_right zero]
    rw [before] at site
    cases site.symm.trans Mma.back
    rw [eq,frame 750 (by simp [Instr.dsts])]
    exact (X).calculate (xs := [1]) (v.start t) rfl lm.le adding.2.1 adding.1 (by omega) before.le (fun _ _ _ => rfl)
  have here := ((intact.carry (x := X) adding.2.2 (fun _ => start.ge) (fun m' a b _ => by
    have := pcs a b.le (by omega) (lz.trans live).le
    omega) from_ (lz.trans live).le).2 750 (by decide)).trans at715
  have post := ((X).step (List.getElem?_eq_getElem (lz.trans live))).alu (on := true) (vs := [if q = 0 then 0 else 1,0])
    (by rw [pz]; exact Cells.adds) ((real t).clean _ (lz.trans live)) rfl (by simp [TState.val,here])
  simp only [ite_true] at post
  rw [same 780 (by simp [Region.span]),post]
  split <;> rfl

end Step

/-- Each multiply's record is a step of its visit. -/
theorem stepped (w : Mma.Worker v win t) (at_ : v.Within t i k) (lt : k < L) {j : Fin 4} (pc : ((X).st k).pc = line j) :
    ∃ q, q%4 = j.val ∧ Step w i q k := by
  obtain ⟨on,low,-⟩ := line_marked j
  obtain ⟨y,glue⟩ := Mma.fills w ((v.lower t i).trans (at_.lo.trans lt.le)) at_.bound
  obtain ⟨κ,small,lo,hi⟩ := y.find Mma.range at_.lo at_.hi lt.le (by rw [pc]; exact on)
  have hit := glue κ small k lo hi lt.le (by omega) (by rw [pc]; exact on)
  rw [pc] at hit
  refine ⟨4*κ+j,by omega,lt,?_,by omega⟩
  rw [show (4*κ+j.val)/4 = κ by omega]
  have : (⟨(4*κ+j.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = j := Fin.ext (by simp only; omega)
  rw [this]; exact hit

/-- **A visit past its loop has made its last multiply.** -/
theorem last_step (w : Mma.Worker v win t) (won_ : won win t = true) (at_ : v.Within t i k) (yes : Mma.marked ((X).st k).pc) (lt : k < n) (live : n ≤ L) (past : 1002 < ((X).st n).pc) : ∃ j, Step w i (4*Iterations.count ℓ-1) j := by
  have c := positive h
  obtain ⟨y,glue⟩ := Mma.fills w ((v.lower t i).trans (at_.lo.trans (lt.le.trans live))) at_.bound
  obtain ⟨m,small,lo,-⟩ := y.find Mma.range at_.lo at_.hi (lt.le.trans live) yes
  -- the loop is over, so its last iteration is complete
  have all := not_lt.mp fun early => by
    obtain ⟨m',small',lo',hi'⟩ := y.locate ((y.mono (Nat.zero_le m) small.le).trans (lo.trans lt.le)) early
    have := (y.within m' small' n lo' hi' live).2.1
    omega
  obtain ⟨-,-,ends,p,-⟩ := y.row (Iterations.count ℓ-1) (by omega)
  rw [show Iterations.count ℓ-1+1 = Iterations.count ℓ by omega] at ends p
  have p : Mma.pass v win t _ ⟨_,_⟩ := p
  obtain ⟨j,-,occ⟩ := (p.issued ⟨(4*Iterations.count ℓ-1)%4,Nat.mod_lt _ (by decide)⟩).complete won_ (by dsimp only; omega)
  obtain ⟨on,low,-⟩ := line_marked ⟨(4*Iterations.count ℓ-1)%4,Nat.mod_lt _ (by decide)⟩
  have pc : ((X).st j).pc = line _ := occ.pc
  have hit := glue _ (by omega) j occ.lo (by rw [show Iterations.count ℓ-1+1 = Iterations.count ℓ by omega]; have := occ.hi; dsimp only at this ends; omega)
    occ.live (by omega) (by rw [pc]; exact on)
  rw [pc] at hit
  exact ⟨j,by have := occ.hi; dsimp only at this ends; omega,by rwa [show (4*Iterations.count ℓ-1)/4 = Iterations.count ℓ-1 by omega],by omega⟩

end Lachesis.Gemm.Result
