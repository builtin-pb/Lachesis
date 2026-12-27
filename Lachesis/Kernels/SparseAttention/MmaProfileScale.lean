import Kernels.SparseAttention.MmaProfilePublish

/-! # Accumulator causality across tiles

Each rescaling store completes at the lane's transfer wait. The
before-fence carries it out to the P arrival. When rescaling is absent
the products themselves have pipeline order on every destination cell. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I j u i h l e b : Nat} {w : Profile t (H.runs t) r p I}
    {F : Soft.Family k H.runs t.1 r I}

theorem completion {m off pc : Nat} {flag : Bool} {xs : List Tree.Item} {pos : Nat → Nat}
    (exe : (k.prog d).Executes H.runs H.X) (placed : Tree.Positions (H.runs t) xs pos)
    (site : Soft.Site xs off m (Tree.tcWait t pc flag .done)) :
    ∃ z, H.X.ev z = .own t (t,pos off) 2 (.asyncWait (.tc flag)) := by
  obtain ⟨x,_,hr,obs,_⟩ := site.record placed
  have good := obs.good.1
  rw [obs.effect] at good
  exact exe.own_event (j := 0) (by rw [own_at hr,obs.effect,(Tree.meetRecord_ok good).2.2.2]; rfl)

theorem acc_cell {c : Nat} (hh : h < 64) (_he : e < 512) :
    Loc.cell c (h+64*(e/128%2)) (cellCol e) ∈ dst c (128*(e/256)) 256 := by
  have hpos := dst_at (c := c) (a := 128*(e/256)) hh (by omega : e%256 < 256)
  rw [show (e%256)/(256/2) = e/128%2 by omega,
      show (e%256)%(256/2) = e%128 by omega] at hpos
  exact List.mem_of_getElem? hpos

namespace Events
variable (M : Events H.X w)

theorem kept (exe : (k.prog d).Executes H.runs H.X)
    (hj : j < tiles k r) (nz : 0 < j) (he : e < 512) :
    H.X.Cause (M.result (j-1) e) (M.start j e) := by
  have hu : e/256 < 2 := by omega
  have first := M.pv (j-1) (by omega) _ hu 3 (by decide)
  have last := M.pv j hj _ hu 0 (by decide)
  have lt : (M.values (j-1) (e/256) 3).n < (M.values j (e/256) 0).n := by
    rw [M.pvIndex _ (by omega) _ hu _ (by decide),M.pvIndex _ hj _ hu _ (by decide)]
    apply w.placed.mono
    unfold pvAt valueAt scoreAt
    rw [Nat.sub_add_cancel nz,ite_eq_right (Nat.ne_of_gt nz),ite_eq_right (Nat.succ_ne_zero j),
      ite_eq_left hj]
    split <;> omega
  have read := last.c (by simp [Layout.pv,Nat.ne_of_gt nz])
  have hit := acc_cell (c := t.1) (h := 0) (by decide) he
  have wr := first.result
  change H.X.ev ((M.values (j-1) (e/256) 3).write ((j-1 != 0) || ((3:Nat) != 0))) = _ at wr
  rw [show ((j-1 != 0) || ((3:Nat) != 0)) = true by simp] at wr
  exact pipeline exe lt first.head last.head wr read hit hit
    (by simp [Exec.pipes,Op.operand?,Lachesis.Mma.issue,Layout.pv]) (by intro; nofun) (by intro; nofun)

theorem rescaled (exe : (k.prog d).Executes H.runs H.X)
    (ord : ReadyP H w F) (hj : j < tiles k r) (nz : 0 < j) (hb : b < 2) (hh : h < 64)
    (yes : ((F.lane b h).stage j).tile.moves = true) (he : e < 512) (side : e/128%2 = b)
    {wr issue : H.E} {N : Nat}
    (head : H.X.ev issue = .own (F.thread b h) (F.thread b h,((F.lane b h).stage j).send.pos
      (Soft.oldPV j+6+5*(cellCol e/32)+3)) 0 (.issue .tcSt))
    (write : H.X.ev wr = .unit issue
      ⟨[.cell (F.thread b h).1 (F.thread b h).2 (cellCol e)],.write .weak N⟩) :
    H.X.Cause wr (M.start j e) := by
  have step := (F.valid _ hb _ hh).steps _ hj
  have active : j ≠ 0 ∧ ((F.lane b h).stage j).tile.moves = true := ⟨Nat.ne_of_gt nz,yes⟩
  have length : Soft.scaleLength j ((F.lane b h).stage j).tile.moves = 42 :=
    ite_eq_left active
  have small : cellCol e/32 < 8 := by unfold cellCol; omega
  obtain ⟨x,y,strip⟩ := step.handoff.scale active _ small
  obtain ⟨wait,ew⟩ := completion exe step.send strip.finish
  obtain ⟨fence,ef⟩ := getFence exe step.send (step.handoff.leave active)
  have hu : e/256 < 2 := by omega
  have prod := M.pv j hj _ hu 0 (by decide)
  have reach := (ord j hj _ hb _ hh).cross exe step.send w.placed ef (.inl rfl) (by omega)
    step.handoff.arrive (w.valueWait hj) (w.valueAfter hj) prod.head rfl
    (M.valueLater hj hu (by decide))
  have read := prod.c (by simp [Layout.pv,Nat.ne_of_gt nz])
  have store : H.X.Issued wr issue .tcSt :=
    ⟨by rw [issueOf,write],by rw [asyncOp,head]⟩
  have sent := Exec.Issued.wait_before (w := true) store (by rw [obj,acc?,write]; rfl) ew ef
    (H.po head ew (.inl (step.send.mono (by omega))))
    (H.po ew ef (.inl (step.send.mono (by omega))))
  have here : H.X.issueOf (M.start j e) = some (M.values j (e/256) 0).issuer := by
    rw [start,issueOf,read]
  have order := (sent.trans reach).base (by rw [start,obj,acc?,read]; rfl) here
  have cell := acc_cell (c := t.1) hh he
  rw [side] at cell
  refine order.on_cell (l := .cell t.1 (h+64*b) (cellCol e)) ?_ ?_ (by rw [exe.space]; rfl)
    ?_ ?_ ?_ (unit_ne_texture store.1) (unit_ne_texture here)
  · rw [In,Exec.fp,write,List.mem_singleton,F.block _ hb _ hh,F.index _ hb _ hh,Nat.add_comm h]
  · rw [start,In,Exec.fp,read]
    exact cell
  · intro eq
    have diff := congrArg H.X.Writes eq
    have ww : H.X.Writes wr := by rw [Exec.Writes,acc?,write]; rfl
    rw [diff,start,Exec.Writes,acc?,read] at ww
    contradiction
  · rw [operand?,acc?,write]; intro; nofun
  · rw [start,operand?,acc?,read]; intro; nofun

end Events
end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Events.rescaled
