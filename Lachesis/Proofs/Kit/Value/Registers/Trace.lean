import Proofs.Kit.Value.Registers.Origin
import Proofs.Kit.Kit

/-!
# Reading the data dependencies of a run

Given the decoded lines encountered in a segment, thread one map of origins
through them. A cut at a shared subexpression starts its next uses from that
very snapshot. Any unsupported or guarded write also starts there. No claim
is made about unexecuted lines.
-/

namespace Lachesis.Flow.Origin

open Lachesis.Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base i n w : Nat} {b : Table} {line : Line} {r : StepOut L} {s : State}

def snapshots (i : Nat) (b : Table) (ds : List Nat) : Table :=
  ds.foldl (fun t d => t.insert d (.source i (.reg d))) b

def advance (cut : Nat → Bool) (b : Table) (p : Line × Nat) : Table :=
  let i := p.2
  let z := p.1.2
  if p.1.1.isSome || cut i then snapshots (i+1) b (Instr.dsts z)
  else
    match z with
    | .alu o d as => b.insert d (.alu o (as.map (read b i)))
    | .approx g ftz d as => b.insert d (.approx g ftz (as.map (read b i)))
    | .unpack w ds a => ds.zipIdx.foldl (fun t (d,j) => t.insert d (.part (read b i a) (j*w) w)) b
    | .tcLd _ false ds .. => ds.zipIdx.foldl (fun t (d,j) => t.insert d (.tensor i j)) b
    | _ => snapshots (i+1) b (Instr.dsts z)

def scan (cut : Nat → Bool) (code : List Line) : Table :=
  code.zipIdx.foldl (advance cut) ∅

private theorem snapshot_ok {ds : List Nat}
    (h : ∀ ⦃d n⦄, d ∉ ds → (x.st (base+i)).regs d = some n → Gives x base (read b 0 (.reg d)) n) :
    Tracked x base (snapshots i b ds) (x.st (base+i)) := by
  induction ds generalizing b with
  | nil => exact fun _ _ he => h (by simp) he
  | cons d ds ih =>
    apply ih (b := b.insert d (.source i (.reg d)))
    intro u m hu he
    by_cases hd : d = u
    · subst u; simpa [read,TState.val] using he
    simp only [read,Std.HashMap.getElem?_insert,beq_iff_eq,ite_eq_right hd]
    exact h (by simp [hu,Ne.symm hd]) he

private theorem Tracked.unpack {a : Origin} (h : Tracked x base b s) (hn : Gives x base a n)
    (ds : List Nat) (w : Nat) :
    Tracked x base (ds.zipIdx.foldl (fun t (d,j) => t.insert d (.part a (j*w) w)) b)
      (ds.zipIdx.foldl (fun t (d,j) => t.set d (bits n (j*w) w)) s) := by
  induction ds.zipIdx generalizing b s with
  | nil => exact h
  | cons p ps ih => exact ih (h.set p.1 (.part (p.2*w) w hn))

private theorem Tracked.vector {ds : List Nat} {f : Nat → Nat} (h : Tracked x base b s) (k : Nat)
    (hv : ∀ j, j < k + ds.length → Gives x base (.tensor i j) (f j)) :
    Tracked x base ((ds.zipIdx k).foldl (fun t (d,j) => t.insert d (.tensor i j)) b)
      ((ds.zipIdx k).foldl (fun t (d,j) => t.set d (f j)) s) := by
  induction ds generalizing b s k with
  | nil => exact h
  | cons d ds ih =>
    simp only [List.length_cons] at hv
    exact ih (h.set d (hv k (by omega))) (k+1) fun j hj => hv j (by omega)

private theorem Tracked.tensor {sh : TcShape} {ds : List Nat} {a : Src Nat} {o y : Nat}
    {told : Told} {pick : Pick} {s' : State} (h : Tracked x base b s) (hr : rs[base+i]? = some r)
    (hv : Instr.step e s told pick (.tcLd sh false ds a o y) = some (r,s')) (hf : r.fails = false) :
    Tracked x base (ds.zipIdx.foldl (fun t (d,j) => t.insert d (.tensor i j)) b) s' := by
  obtain ⟨_,_,ls,hs,hi⟩ := tcLdStep_cases hv
  have hl : ls.length = ds.length := by simpa using Front.tcCells_length hs
  rcases tcIssue_cases hi with ⟨_,rfl,rfl⟩ | ⟨_,rfl,_⟩
  · rw [show ds.zip (tcPack false _) = ds.zipIdx.map fun (d,j) => (d,(told.unit 0 j).loaded 4 (pick.num j)) from
      List.ext_getElem (by simp [tcPack,hl]) fun i h1 h2 => by simp [tcPack], List.foldl_map]
    refine h.vector (f := fun j => (told.unit 0 j).loaded 4 (pick.num j)) 0 fun j hj => ?_
    have hj : j < ls.length := by omega
    exact .tensor (ls := [ls[j]]) (v := told.unit 0 j) hr (by simp [hj]) (Val.loads ..)
  · contradiction

private theorem Tracked.advance (h : Tracked x base b (x.st (base+i)))
    (hr : rs[base+i]? = some r) (hl : e.code[(x.st (base+i)).pc]? = some line)
    (hf : r.fails = false) (cut : Nat → Bool) :
    Tracked x base (advance cut b (line,i)) (x.st (base+i+1)) := by
  classical
  obtain ⟨g,z⟩ := line
  have hstep := x.step hr
  obtain ⟨_,_,hc,hfacts⟩ := stepFacts hstep
  cases hc.symm.trans hl
  have fallback : Tracked x base (snapshots (i+1) b (Instr.dsts z)) (x.st (base+i+1)) := by
    apply snapshot_ok
    intro d n hd hh
    exact h (d := d) ((hfacts.regs d hd).symm.trans hh)
  simp only [Origin.advance]
  split
  · exact fallback
  rename_i hskip
  have hg : g = none := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hskip)).1
  subst g
  obtain ⟨told,pick,hv⟩ := took hl rfl hstep
  cases z <;> try exact fallback
  case alu o d as =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨ns,hn,⟨⟩,hg,_,hs⟩ := hv
    rw [← hs]
    exact h.set d (.alu (h.reads hn) ((Option.guard_eq_some' _).mp hg).2)
  case approx g ftz d as =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨_,_,ns,hn,n,hg,_,hs⟩ := hv
    rw [← hs]
    exact h.set d (.approx (h.reads hn) n.2)
  case unpack w ds a =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨n,hn,_,hs⟩ := hv
    rw [← hs]
    have hm := h.reads (as := [a]) (ns := [n]) (by simp [hn])
    exact h.unpack (List.forall₂_cons.mp hm).1 ds w
  case tcLd _ pk _ _ _ _ =>
    cases pk
    · exact h.tensor hr hv hf
    · exact fallback

/-- `code` lists the decoded lines of the tape segment. It can contain
branches and guarded writes. Flow already supplies the path. -/
structure Segment (x : Tape e rs) (base : Nat) (code : List Line) : Prop where
  live : x.Live (base+code.length)
  line : ∀ ⦃i z⦄, code[i]? = some z → e.code[(x.st (base+i)).pc]? = some z

variable {code : List Line}

theorem Segment.take (h : Segment x base code) (n : Nat) : Segment x base (code.take n) := by
  constructor
  · exact h.live.earlier (by simp)
  · intro i z hz
    have hi := (List.getElem?_eq_some_iff.mp hz).1
    simp only [List.length_take] at hi
    exact h.line (by rwa [List.getElem?_take_of_lt (by omega : i < n)] at hz)

theorem Segment.sound (h : Segment x base code) (cut : Nat → Bool) :
    Tracked x base (scan cut code) (x.st (base+code.length)) := by
  induction code using List.reverseRecOn with
  | nil =>
    intro d n he
    simpa [scan,read,TState.val] using he
  | append_singleton code z ih =>
    have hi := h.take code.length
    rw [List.take_left] at hi
    rw [scan,List.zipIdx_append,List.foldl_append]
    have hl := h.live
    rw [List.length_append,List.length_singleton] at hl ⊢
    have hr := List.getElem?_eq_getElem (show base+code.length < rs.length from hl.1)
    simpa only [scan,Nat.add_assoc,Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil]
      using (ih hi).advance hr (h.line (i := code.length) (z := z) (by simp))
        (hl.2 _ (List.mem_of_getElem? (i := base+code.length) (by rw [List.getElem?_take_of_lt (by omega),hr]))) cut

end Lachesis.Flow.Origin
