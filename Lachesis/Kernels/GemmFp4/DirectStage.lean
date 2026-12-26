import Kernels.GemmFp4.Row

/-! # No ordinary store reaches into an input tile -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c V o : Nat} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

open Stage

include a h hr hx ad named in
theorem direct_stage {b : Access Loc Empty .thread} {row} (ev : X.ev e = .own t row k (.acc b))
    (lo : 1024 ≤ o) (here : X.In e (octet u o)) :
    ∃ V c i q m r v, Did runs t (strips V q) m r ∧ V < 8 * turns ℓ (pair t) ∧
      kind t < 4 ∧ rows[c]? = some q ∧ i < 4 ∧ name e = .own t m 0 i ∧
      X.ev e = .own t (t,m) 0 (.acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak v⟩) ∧
      u = t.1.val ∧ o < 33792 := by
  obtain ⟨m,i,p,r,rfl,nm,d,hit,site⟩ := direct_call a h hr hx ad named ev (buffer_soft (by omega)) here
  have line : p.pc ∈ rows := by
    rcases site with ⟨out,_⟩|⟨o',loc,small|high⟩
    · exact out.elim
    · have := (Loc.byte.inj loc).2.2
      omega
    exact high.2.2
  obtain ⟨V,lt,eq,low,_⟩ := (made_out (List.mem_append_left _ line)).mp d.made
  rw [eq] at d
  obtain ⟨c,hc⟩ := List.mem_iff_getElem?.mp line
  obtain ⟨f,rfl⟩ := d.stored h hc
  cases k with
  | succ => simp at hit
  | zero =>
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,Option.map_eq_some_iff] at hit
    obtain ⟨i',hi,eq⟩ := hit
    have ⟨lt',e⟩ := List.getElem?_eq_some_iff.mp hi
    rw [List.length_range] at lt'
    rw [List.getElem_range] at e
    subst i'
    cases eq
    have mem := octet_mem.mp (by simpa [Exec.In,fp,ev,Ev.fp] using here :
      octet u o ∈ bytes t.1 (rowAt V t.2.val c + 4*i) 4)
    have range := rowAt_in (V := V) (show c < 4 from (List.getElem?_eq_some_iff.mp hc).1) (low_warp h low)
    unfold stagedAt at range
    exact ⟨_,_,_,_,_,_,_,d,lt,low,hc,lt',nm,ev,mem.1,by omega⟩

end Lachesis.GemmFp4
