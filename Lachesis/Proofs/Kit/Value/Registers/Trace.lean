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

private theorem Tracked.vector {cs : List (Val × Nat)} {ds : List Nat} {k : Nat}
    (h : Tracked x base b s) (hl : cs.length = ds.length)
    (hv : ∀ j v, cs[j]? = some v → Gives x base (.tensor i (k+j)) v.2) :
    Tracked x base ((ds.zipIdx k).foldl (fun t (d,j) => t.insert d (.tensor i j)) b)
      ((ds.zip cs).foldl (fun t (d,_,n) => t.set d n) s) := by
  induction ds generalizing b s cs k with
  | nil => exact h
  | cons d ds ih =>
    rcases cs with _ | ⟨v,cs⟩
    · simp at hl
    simp only [List.zipIdx_cons,List.zip_cons_cons,List.foldl_cons]
    exact ih (h.set d (hv 0 v rfl)) (Nat.succ.inj hl)
      (fun j u hu => by simpa [Nat.add_comm 1,Nat.add_assoc] using hv (j+1) u hu)

private theorem Tracked.tensor {sh : TcShape} {ds : List Nat} {a : Src Nat} {o y : Nat}
    {mt : Meet} {cs : List (Val × Nat)} {s' : State}
    (h : Tracked x base b s) (hr : rs[base+i]? = some r)
    (hv : Instr.step e s (.tcLd sh false ds a o y) (mt,cs) = some (r,s')) (hf : s'.fault = false) :
    Tracked x base (ds.zipIdx.foldl (fun t (d,j) => t.insert d (.tensor i j)) b) s' := by
  obtain ⟨_,_,ls,hs,hlen,hv',hi⟩ := tcLdStep_cases hv
  have hl : cs.length = ds.length := by simpa using hlen.trans (Front.tcCells_length hs)
  replace hlen := hlen.symm
  rcases tcIssue_cases hi with ⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩
  · simp only [tcPack, List.zip_map_right, List.foldl_map]
    apply h.vector hl
    intro j v hj
    have hcs := (List.getElem?_eq_some_iff.mp hj).1
    have hls : j < ls.length := by rwa [hlen]
    rw [Nat.zero_add]
    refine .tensor (ls := [ls[j]]) (v := v.1) hr ?_ (hv' v (List.mem_of_getElem? hj))
    simp [hcs,hls,(List.getElem?_eq_some_iff.mp hj).2]
  · contradiction

private theorem Tracked.advance (h : Tracked x base b (x.st (base+i)))
    (hr : rs[base+i]? = some r) (hl : e.code[(x.st (base+i)).pc]? = some line)
    (hf : (x.st (base+i+1)).fault = false) (cut : Nat → Bool) :
    Tracked x base (advance cut b (line,i)) (x.st (base+i+1)) := by
  classical
  obtain ⟨g,z⟩ := line
  have hstep := x.step hr
  obtain ⟨_,_,_,hc,hfacts⟩ := stepFacts hstep
  cases hc.symm.trans hl
  have fallback : Tracked x base (snapshots (i+1) b (Instr.dsts z)) (x.st (base+i+1)) := by
    apply snapshot_ok
    intro d n hd hh
    exact h (d := d) ((hfacts.regs hf d hd).symm.trans hh)
  simp only [Origin.advance]
  split
  · exact fallback
  rename_i hskip
  have hg : g = none := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hskip)).1
  subst g
  obtain ⟨ch,hv⟩ := took hl rfl (x.fault_free (List.getElem?_eq_some_iff.mp hr).1) hstep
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
    obtain ⟨ns,hn,_,_,n,hg,_,hs⟩ := hv
    rw [← hs]
    unfold Float.stepApprox at hg
    split at hg
    · cases hg; subst ns
      exact h.set d (.approx (h.reads hn) ch.2)
    · contradiction
  case unpack w ds a =>
    cases ch
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨n,hn,_,hs⟩ := hv
    rw [← hs]
    have hm := h.reads (as := [a]) (ns := [n]) (by simp [hn])
    exact h.unpack (List.forall₂_cons.mp hm).1 ds w
  case tcLd _ pk _ _ _ _ =>
    obtain ⟨mt,cs⟩ := ch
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
    simpa only [scan,Nat.add_assoc,Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil]
      using (ih hi).advance (List.getElem?_eq_getElem hl.1)
        (h.line (i := code.length) (z := z) (by simp)) hl.2 cut

end Lachesis.Flow.Origin
