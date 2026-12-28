import Kernels.FA4SplitContext.InputLowGrant
import Kernels.FA4SplitContext.MatrixPublication
import Kernels.FA4SplitContext.SoftOrdinal
import Kernels.FA4SplitContext.CorrLowRoute

/-! # A unique handle store, and the gate before its load

The earlier request in the same record rules out a second store by
the leader. The handle load must take its ordinary step because its
only operand is fixed and its address valid. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Exec Combine.Control
open Corr.Fix.Output (atByte)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {i n x k j o : Nat} {b : Access Location Empty .thread}
  {H : History c S p f a} {w d : H.E}

def Writer (H : History c S p f a) (x : Nat) (w : H.E) :=
  ∃ t : S.Thread, ∃ i v q r, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val=384 ∧
    Soft.Link.Stage H t i 4 (shared x 312 4) (.write .weak (32*q)) w ∧
    (H.runs t)[i]?=some r ∧ (r.own[2]?).bind (·[0]?) = some (Matrix.Room.ask x q v)

theorem Writer.unique (a : Writer H x w) (b : Writer H x d) : w=d := by
  obtain ⟨t,i,_,_,_,ht,hx,hw,g,hr,q⟩ := a
  obtain ⟨u,j,_,_,_,hu,ux,uw,g',hr',q'⟩ := b
  obtain rfl := Combine.same_thread (ht.trans hu.symm) (hx.trans ux.symm) (hw.trans uw.symm)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (Matrix.Room.first H ht hr' q' hr q (.head _) lt).elim
  · exact g.same g'
  exact (Matrix.Room.first H ht hr q hr' q' (.head _) gt).elim

theorem Writer.written (h : Writer H x w) : H.X.Writes w ∧ ¬H.X.Reads w := by
  obtain ⟨_,_,_,_,_,_,_,_,g,_⟩ := h
  rw [Writes,Exec.Reads,acc?,g.event]
  exact ⟨rfl,by intro e; cases e⟩

theorem writer (F : Frame H) (ht : t.1.val=1)
    (ev : H.X.ev w=.own t (t,i) k (.acc b)) (hr : (H.runs t)[i]?=some r)
    (raw : (r.own[k]?).bind (·[j]?)=some (.acc b)) (hit : atByte x o ∈ b.fp)
    (grant : Announced t r) : Writer H x w := by
  obtain ⟨rfl,one,q,v,rfl,req⟩ := grant raw hit
  have own := (Matrix.Room.owner F ht ev hr req (.head _)).2
  obtain ⟨_,_,eq⟩ := W15.shared_byte hit
  have hx : x = t.2.1.val := by simp [atByte] at eq; exact eq.1
  subst x
  exact ⟨t,i,v,q,r,ht,rfl,own,⟨ev,by rw [hr]; exact one⟩,hr,req⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem handle (H : History c S p f a) (ht : t.1.val=1)
    (base : Live.Known fixed 0 s) (site : s.pc=1364)
    (next : Next (S.prog.env t) s r z) :
    ∃ v, r = ⟨[[.acc ⟨shared t.2.1.val 312 4,.read .weak .ret v⟩]],[]⟩ := by
  have dest : s.val (S.prog.env t) (.disp 37 32 312) = some 1336 :=
    base.knows.opd (Tile.text H ht) (by rw [site]; rfl)
  have mem := array H ht (off:=312) (k:=4) (n:=4) rfl rfl (by decide) (by decide)
  obtain ⟨_,line,_⟩ := decoded_step H ht next
  rw [site] at line
  obtain ⟨d,code⟩ : ∃ d, (S.prog.env t).code[s.pc]? =
      some (none,.ld .weak (.sp .shared) 4 [d] (.disp 37 32 312)) := by
    rw [site,line]
    exact ⟨_,rfl⟩
  let op : Instr Reg := .ld .weak (.sp .shared) 4 [d] (.disp 37 32 312)
  have action (u : Told) (q : Pick) :
      Instr.step (S.prog.env t) s u q op = some
        (⟨[[.acc ⟨shared t.2.1.val 312 4,.read .weak .ret (u.own 0)⟩]],[]⟩,
         (s.set d ((u.own 0).loaded 4 (q.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,dest,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  have can : Can (S.prog.env t) s op := ⟨.all,.all,_,_,action .all .all⟩
  obtain ⟨u,q,h⟩ := took code rfl (real next (can.valid code rfl))
  rw [action] at h
  exact ⟨_,(Prod.mk.inj (Option.some.inj h)).1.symm⟩

theorem followed (F : Frame H) (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    (ev : H.X.ev d=.own t (t,i) k (.acc b))
    (hr : (H.runs t)[i]?=some r) (raw : (r.own[k]?).bind (·[j]?)=some (.acc b))
    (hit : atByte x o ∈ b.fp)
    (loaded : ∃ v, r = ⟨[[.acc ⟨shared t.2.1.val 312 4,.read .weak .ret v⟩]],[]⟩) :
    ¬H.X.Writes d ∧ ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w (atByte x o) ∧
      w≠d ∧ H.X.Cause w d := by
  obtain ⟨v,rfl⟩ := loaded
  rcases k with _|k <;> cases j <;> cases raw
  obtain ⟨u,j,g,w,v',pub,order⟩ := Matrix.handle_preceded F ht warp ev hr
  have nw : ¬H.X.Writes d := by rw [Writes,acc?,ev]; intro h; cases h
  have wr : H.X.Writes w := by rw [Writes,acc?,pub.written]; rfl
  have ni : ¬H.X.IsInit w := by
    rintro ⟨_,_,init⟩
    cases init.symm.trans pub.written
  refine ⟨nw,w,wr,ni,?_,fun eq => nw (eq ▸ wr),order⟩
  rw [In,W15.shared_fp pub.written]
  exact hit

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.Writer.unique
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.followed
