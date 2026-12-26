import Kernels.GemmFp4.OwnCall

/-! # The unique store of the allocation address in each block -/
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

  {o : Nat} (lo : 104 ≤ o) (hi : o < 108)

include a h hr hx ad named lo hi
theorem base_store (wr : X.Writes w) (real : ¬X.IsInit w) (mem : X.In w (octet u o)) :
    ∃ t m r v, Did runs t grantAt m r ∧ t.1.val = u ∧ t.2.val = 0 ∧
      name w = .own t m (if rank t = 1 then 3 else 6) 0 ∧
      X.ev w = .own t (t,m) (if rank t = 1 then 3 else 6)
        (.acc ⟨bytes t.1 hand 4,.write .weak v⟩) := by
  have writer := writers h a hr.issued (Window.full hx) ad
  have here : octet u o ∈ bytes u hand 4 := octet_mem.mpr ⟨rfl,lo,hi⟩
  obtain ⟨t,m,r,x,row,grant,stage,ev⟩ := writer.store w u _ here wr real mem
  obtain ⟨b,_,put,_⟩ := grant.stages h
  have eq := (List.cons.inj (Option.some.inj (stage.symm.trans put))).1
  subst x
  have addr : u = t.1.val := (octet_mem.mp (by simpa [Exec.In,fp,ev,Ev.fp] using mem :
    octet u o ∈ bytes t.1 hand 4)).1
  have soft : Soft (octet u o) := buffer_soft lo
  obtain ⟨m',j,p,r',pairEq,nw,d,hit,site⟩ := direct_call a h hr hx ad named ev soft mem
  have line : p.pc = 643 := by
    rcases site with ⟨outer,_⟩|⟨q,loc,low|high⟩
    · exact outer.elim
    · exact low.2.2
    have diff : o = q := (Loc.byte.inj loc).2.2
    omega
  have made := d.made
  locate made line with past
  have lead := grant.lead
  rw [h.leads _ past.2,decide_eq_true_eq] at lead
  cases pairEq
  have re := Option.some.inj (d.row.symm.trans row)
  subst r'
  rw [put] at hit
  obtain rfl : j = 0 := by cases j with
    | zero => rfl
    | succ => simp at hit
  rw [past.1] at d
  exact ⟨t,m,r,_,d,addr.symm,lead,nw,ev⟩

include inj in
theorem base_unique (wr : X.Writes w) (real : ¬X.IsInit w) (mem : X.In w (octet u o))
    (wr' : X.Writes f) (real' : ¬X.IsInit f) (mem' : X.In f (octet u o)) : w = f := by
  obtain ⟨t,m,r,_,d,home,zero,nw,_⟩ := base_store a h hr hx ad named lo hi wr real mem
  obtain ⟨s,j,r',_,d',home',zero',nf,_⟩ := base_store a h hr hx ad named lo hi wr' real' mem'
  obtain rfl : t = s := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (zero.trans zero'.symm))
  obtain ⟨rfl,_⟩ := d.same d'
  exact inj (nw.trans nf.symm)

end Lachesis.GemmFp4
