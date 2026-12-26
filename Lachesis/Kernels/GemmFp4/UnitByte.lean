import Kernels.GemmFp4.InputData
/-! # Shared and global byte ranges of unit accesses -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {l : Loc} {z : Access Loc Nat .unit} {b : Access Loc E .unit}

/-- A byte observed in a data-moving unit. -/
inductive RangeAt (ℓ : KLaunch) (t : Thread ℓ) (p : Spot) (wr : Bool) : Loc → Prop where
  | input {l : Loc} {n : Nat} (ship : p.pc ∈ ships) (read : wr = false)
      (src : Stage.Input ℓ n) (loc : ℓ.allocLoc 1 n = some l) : RangeAt ℓ t p wr l
  | fill {o : Nat} (ship : p.pc ∈ ships) (write : wr) (low : 33792 ≤ o) :
      RangeAt ℓ t p wr (octet (other t) o)
  | matrix {o u : Nat} (work : p.pc ∈ feeds) (read : wr = false) (low : 33792 ≤ o) :
      RangeAt ℓ t p wr (octet u o)
  | stage {o : Nat} (keep : p.pc = 830) (read : wr = false) (low : 1024 ≤ o) (hi : o < 33792) :
      RangeAt ℓ t p wr (octet t.1 o)
  | output {k o : Nat} (keep : p.pc = 830) (write : wr) : RangeAt ℓ t p wr (.heap k o)

include h in
theorem Did.inbound (d : Did runs t (inStep ℓ N q) m r) (ship : q ∈ ships)
    (hit : (r.unit[i]?).bind (·[j]?) = some z) (mv : moves z.op) (mem : l ∈ z.fp) :
    RangeAt ℓ t (inStep ℓ N q) z.op.writes l := by
  obtain ⟨ls,ld,lf,x,y,rfl,source,dest,_,_⟩ := d.loads h ship
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hit
  have list := List.mem_of_getElem? hu
  have visit := List.mem_of_getElem? hb
  cases List.mem_singleton.mp list
  have put (loc : l ∈ ld ++ lf) : RangeAt ℓ t (inStep ℓ N q) true l := by
    obtain ⟨n,lt,rfl⟩ := (dest _).mp loc
    exact .fill ship rfl ((slab_spans lt).inside (by omega)).1
  rcases List.mem_append.mp visit with rest|fill
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with rfl|rfl|rfl
    · obtain ⟨_,src,loc⟩ := source _ mem
      exact .input ship rfl src loc
    · exact put (List.mem_append_left _ mem)
    contradiction
  split at fill
  · contradiction
  cases List.mem_singleton.mp fill
  exact put (List.mem_append_right _ mem)

include h in
theorem Did.range (d : Did runs t p m r) (hit : (r.unit[i]?).bind (·[j]?) = some z)
    (mv : moves z.op) (soft : Soft l) (loc : l ∈ z.fp) :
    RangeAt ℓ t p z.op.writes l := by
  obtain ⟨s,v,run⟩ := d.took
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp (id hit)
  have visit := List.mem_of_getElem? hb
  have list := List.mem_of_getElem? hu
  rcases d.unit_line h list with pay|work|out|read
  · have ship := d.ship h pay hit mv
    obtain ⟨_,_,N,_,dp⟩ := ship_step d.made ship
    rw [dp] at d ⊢
    exact d.inbound h ship hit mv loc
  · obtain ⟨⟨_,at_⟩,_⟩ := d.feed h work hit loc
    obtain ⟨⟨v,rd⟩,_,_,src⟩ := at_ soft
    obtain ⟨_,span,rfl⟩ := src l loc
    exact .matrix work (by rw [rd];rfl) (span.inside (by omega)).1
  · unfold callAt call at run
    simp only [out,show ¬830 < 189 by decide,show ¬830 < 378 by decide,show ¬830 < 643 by decide,ite_false] at run
    rcases store_local h (Nat.mod_lt _ (by decide)) run us list z visit loc with ⟨_,_,rfl,wr⟩|⟨_,rfl,lo,hi,rd⟩
    · exact .output out wr
    exact .stage out rd lo hi
  unfold callAt call at run
  simp only [read,show ¬734 < 189 by decide,show ¬734 < 378 by decide,show ¬734 < 643 by decide,ite_false] at run
  obtain ⟨_,_,_,rfl⟩ := (lane_local run us list z visit loc).2
  exact soft.elim

include a h hr hx ad named in
theorem unit_byte (ev : X.ev e = .unit g b) (mem : X.In e l) (soft : Soft l) :
    ∃ t p m r i j z, Did runs t p m r ∧ name e = .unit t m i j ∧ (r.unit[i]?).bind (·[j]?) = some z ∧
      name g = .own t m 0 i ∧ (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨z.fp,z.op.mapR (.unit t m i)⟩ ∧
      RangeAt ℓ t p b.op.writes l := by
  obtain ⟨t,p,m,r,i,j,z,d,ne,hit,ng,eq⟩ := unit_call a h hr hx ad named ev mem
  refine ⟨_,_,_,_,_,_,_,d,ne,hit,ng,eq,?_⟩
  obtain ⟨where_,ops⟩ := Access.mk.inj eq
  have here : l ∈ b.fp := by simpa [Exec.In,fp,ev] using mem
  have mv := unit_soft a h hr hx ad ev soft here
  have move : moves z.op := by rw [← moves_mapR (Name.unit t m i : Nat → Name (Thread ℓ) Loc),← ops,moves_mapR]; exact mv
  rw [← writes_mapR name,ops,writes_mapR]
  exact d.range h hit move soft (where_ ▸ here)

end Lachesis.GemmFp4
