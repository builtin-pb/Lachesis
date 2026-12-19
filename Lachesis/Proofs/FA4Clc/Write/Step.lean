import Proofs.FA4Clc.Write.Ports
import Proofs.FA4Clc.Steer.Local

/-!
# One classification for the executed and pending outputs

The continuation theorem must also cover final states which were not
chosen by the preferred tapes in the safety argument. Rebuild the
account on a tape ending in the particular requested state.
-/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front Exec.Protocol
variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat} {p : Program}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Stream}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}

variable {i : Instr Nat} {guard : Guard Nat} {n : Nat}
  (hd : decodeKernelText text = .ok d) (H : Contract ℓ d) (ha : ℓ.Admits d)
  (smem : 232448 ≤ ℓ.dyn) (maps : ∃ m ∈ FA4.mapAt ℓ d 8, FA4.Tile m)
  (checked : Checked d g) (tr : Trace G tape win v)

include hd H ha smem maps checked tr

omit tr in
private theorem classify {inputs : List (Src Nat)} {z : Point} {x : Nat}
    {zs ts : List Term} {yes : Bool} {label : Option Bool}
    (le : n ≤ (runs t).length) (live : ((tape t).st n).fault = false)
    (site : d.body[((tape t).st n).pc]? = some (guard,i))
    (q : sources i = some inputs) (hp : Inside ℓ.grid z)
    (zero : ∀ u ∈ zs, Term.eval (env ℓ z x) u = 0)
    (get : inputs.mapM (((tape t).st n).val ((ℓ.prog d).env t)) = some (ts.map (Term.eval (env ℓ z x))))
    (ok : assertion t.2.val yes label ((tape t).st n).pc i zs ts) :
    let s := (tape t).st n
    let e := (ℓ.prog d).env t
    Can e s i ∧ ∀ r u, Took e s i r u → Sent ℓ d t yes z s.pc r := by
  obtain ⟨certP,cert⟩ := certificate hd
  obtain ⟨mem,heap⟩ := storage_eq hd H.cluster smem
  unfold sources at q
  split at q
  · rename_i a src
    cases q
    refine scalar H heap hp zero get ok ?_
    have pass := FA4.of_decode defined hd
    simp only [Operands.allowed,Operands.tested,Bool.and_eq_true,Option.any_eq_true] at pass
    obtain ⟨⟨sites,_,test⟩,_⟩ := pass
    have actual := (Operands.atEnd checked.ready test ((tape t).prior le) live site).2
    obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp actual
    obtain ⟨_,_,_,hsrc,_⟩ := Warp.mapM_two (a := a) (b := src) eq
    exact Option.isSome_iff_exists.mpr ⟨_,hsrc⟩
  · cases q
    exact tensor ha H heap hp mem cert maps get ok
  cases q

theorem port (le : n ≤ (runs t).length) (live : ((tape t).st n).fault = false)
    (site : d.body[((tape t).st n).pc]? = some (guard,i))
    (on : guard.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (look : (sources i).isSome) :
    let m := stepAt tape win t n
    let s := (tape t).st n
    let e := (ℓ.prog d).env t
    m ≤ (v t.1).extra ∧ Can e s i ∧ ∀ r u, Took e s i r u →
      Sent ℓ d t (choice (ℓ := ℓ) win t) (point (ℓ := ℓ) v t m) s.pc r := by
  obtain ⟨inputs,q⟩ := Option.isSome_iff_exists.mp look
  obtain ⟨zs,ts,zero,get,ok,_⟩ := tr.atStep t n le live site on q
  have yes := eligible (Bool.and_eq_true_iff.mp ok).1
  have hp := tr.inside _ _ yes
  exact ⟨yes,classify (tape := tape) (t := t) hd H ha smem maps checked le live site q hp zero get ok⟩

variable {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}

omit tr maps in
set_option maxHeartbeats 800000 in
/-- To continue at an output, only responses already loaded by this lane
matter. In particular no stream length or grid-wide ownership is needed. -/
theorem progress_prefix (one : ℓ.block = (512,1,1)) (walk : steering d g)
    (boxes : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (hr : (ℓ.prog d).Runs runs) (sub : ∀ u, runs u <+: issued u)
    (he : (ℓ.prog d).Executes issued G)
    (hl : ∀ u, Prog.Later ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (issued u)) (adm : G.Admitted)
    (clean : ((tape t).st (runs t).length).fault = false)
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (pay : Nat → Nat)
    (vector : ∀ {n}, n < (runs t).length →
      ReplyAt (tape t) (description.crew.memberAt (ℓ := ℓ) win t).inp (.mb response.full) pay n)
    (inside : ∀ m, (pay m).testBit clcSuccess → Inside ℓ.grid (position (pay m))) :
    Operands.Needed remaining d ℓ t ((tape t).st (runs t).length) := by
  obtain ⟨_,_,_,_,free,_,_,box,_⟩ := identified hd
  obtain ⟨_,cert⟩ := certificate hd
  have h := checked.blocks ℓ one H.cluster
  have live : (tape t).Live (runs t).length := ⟨le_rfl,clean⟩
  obtain ⟨ha',hi⟩ := h.bounds t
  obtain ⟨elected,_,window,_,start,_⟩ := h.entry win t
  obtain ⟨_,_,_,⟨_,seg,_⟩,_⟩ := free.stream (l := description.crew.memberAt (ℓ := ℓ) win t)
    (description.crew.member ha' hi _) rfl live window start (by
      intro p bc k guard i z lt hc hs active
      exact reply bc h.aligned hr.2.1 el elected (h.addressed win t).rank
        lt (live.earlier lt).2 hc hs active)
  let pts (m : Nat) : Point := match m with
    | 0 => pos ℓ.grid t.1.val
    | m+1 => position (pay m)
  have inGrid : ∀ m, (tagAt pay m != some false) = true → Inside ℓ.grid (pts m) := by
    intro m ok
    cases m with
    | zero => exact (inside_pos (g := ℓ.grid) t.1.isLt).1
    | succ m => exact inside m (by simpa [tagAt] using ok)
  intro guard i site on left _ _
  obtain ⟨inputs,q⟩ := Option.isSome_iff_exists.mp (cert.left site left)
  obtain ⟨zs,ts,zero,get,ok,_⟩ := observe (tape := tape) (t := t) (win := win)
    ha one H cert checked walk box hr (sub t) he hl adm el ⟨_,seg⟩ pay vector inside
    pts rfl (fun _ => rfl) le_rfl clean site on q
  have hp := inGrid _ (Bool.and_eq_true_iff.mp ok).1
  exact (classify (tape := tape) (t := t) hd H ha smem (boxes 8 (by simp)) checked
    le_rfl clean site q hp zero get ok).1

omit tr maps in
theorem progress (one : ℓ.block = (512,1,1)) (walk : steering d g)
    (boxes : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (clean : ∀ {t s}, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s → s.fault = false)
    {s : State} (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) :
    Operands.Needed remaining d ℓ t s := by
  classical
  choose traces _ using fun u => of_run (hr.1 u).choose_spec
  obtain ⟨x,rfl⟩ := of_run run
  let T := Function.update traces t x
  have eq : T t = x := Function.update_self ..
  obtain ⟨name,inj,_,hn,_⟩ := he.upTo
  have A := admitted hd one H.cluster boxes ha hr T he checked walk adm inj hn
  obtain ⟨_,cert⟩ := certificate hd
  obtain ⟨_,win,v,path⟩ := A.plan
  have tr := trace hd ha one H cert checked hr he adm (fun u => clean (T u).last_run) path
  rw [←eq]
  intro guard i site on left _ _
  exact (port hd H ha smem (boxes 8 (by simp)) checked tr
    le_rfl (clean (T t).last_run) site on (cert.left site left)).2.1

#print axioms port
#print axioms progress_prefix
#print axioms progress
end Lachesis.FA4Clc.Proof.Out
