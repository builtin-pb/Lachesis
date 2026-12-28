import Kernels.GemmFp4.PoolFirst

/-! # One grant for the pair and one free per leader -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f q : E} {u : Nat} {t : Thread ℓ} {i : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad


structure Change (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) (w : E) : Prop where
  real : ¬X.IsInit w
  writes : X.Writes w
  mem : X.In w (.alloc u 2)

def Takes (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) (g : E) : Prop :=
  Change X u g ∧ ∃ b, X.upd? g = some (.alloc b 16)

def Frees (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u i : Nat) (f : E) : Prop :=
  Change X u f ∧ X.upd? f = some (.dealloc i 0 16)

private theorem update_position {name : E → Name (Thread ℓ) Loc}
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (ix : Option Nat) (edit : Change X u e)
    (role : match ix with | none => ∃ b, X.upd? e = some (.alloc b 16) | some i => X.upd? e = some (.dealloc i 0 16)) :
    ∃ (t : Thread ℓ) (m : Nat) (c : Slot), t.2.val = 0 ∧ 2 * pair t = u ∧ rank t = ix.getD 0 ∧
      (tape t (wins ℓ t))[m]? = some c ∧
      c.spot = (if ix.isSome then farewell t 888 else grantAt) ∧ name e = .own t m 2 0 := by
  obtain ⟨t,m,c,lane,zero,pair',slot,op,site⟩ := (Window.full hx).pool_writer h a hr ad edit.real edit.writes edit.mem
  refine ⟨t,m,c,lane,pair',?_,slot,?_,?_⟩
  · rcases site with ⟨_,even,_,_,ev,_⟩ | ⟨pc,rfl|rfl,_,_,ev⟩ <;>
      cases ix <;> simp [upd?,acc?,ev,leaveOp] at role ⊢ <;> assumption
  · rcases site with ⟨at_,_,_,_,ev,_⟩ | ⟨pc,rfl|rfl,at_,_,ev⟩ <;>
      cases ix <;> simp [upd?,acc?,ev,leaveOp] at role ⊢ <;> assumption
  rcases site with ⟨s,_,_,_,ev,_⟩|⟨pc,line,s,_,ev⟩
  · obtain ⟨r,x,z,row,ok,took⟩ := (Window.full hx).passed h a hr ad (issued_index hx ev) le_rfl slot op
    rw [s] at took
    obtain ⟨_,j,idx,nm,at_⟩ := Prog.own_name named ev
    cases idx
    rw [ownAt,row,Option.bind_some] at at_
    obtain ⟨_,_,_,_,rfl,_⟩ := granted h zero took at_ (u := u) (by simp)
    exact nm
  obtain ⟨r,x,z,row,ok,took⟩ := (Window.full hx).passed h a hr ad (issued_index hx ev) le_rfl slot op
  rw [s] at took
  obtain ⟨_,j,idx,nm,at_⟩ := Prog.own_name named ev
  cases idx
  rw [ownAt,row,Option.bind_some] at at_
  obtain ⟨_,_,_,rfl,_⟩ := ((leave_stage h zero line took (.inl ok)).2 _ _ _ at_).1 u (by simp) rfl
  exact nm

theorem update_unique (ix : Option Nat)
    (one : match ix with | none => Takes X u e | some i => Frees X u i e)
    (two : match ix with | none => Takes X u f | some i => Frees X u i f) : e = f := by
  obtain ⟨name,inj,_,named,_⟩ := id hx
  have form {w} (hit : match ix with | none => Takes X u w | some i => Frees X u i w) :=
    update_position a h hr hx ad named ix (u := u) (e := w)
      (by cases ix <;> exact hit.1) (by cases ix <;> exact hit.2)
  obtain ⟨t,m,c,lane,group,side,slot,at_,nm⟩ := form one
  obtain ⟨s,n,d,lane',group',side',slot',at',nm'⟩ := form (w := f) (by cases ix <;> exact two)
  obtain rfl := same_leader lane lane' (side.trans side'.symm) (by omega)
  obtain rfl := (sorted_index (tape_sorted _ _) slot slot').2.mp (at_.trans at'.symm)
  exact inj (nm.trans nm'.symm)

theorem grant_minimal (grant : Takes X u e) (chg : Change X u f) : ¬X.co f e := by
  intro co
  rcases pool_prior a h hr hx ad chg.real chg.writes chg.mem with take|⟨g,b,real,wr,mem,up,before⟩
  · have eq := update_unique a h hr hx ad (u := u) (e := e) (f := f) none grant ⟨chg,take⟩
    exact ad.wf.co_irrefl _ (eq ▸ co)
  have eq := update_unique a h hr hx ad (u := u) (e := e) (f := g) none grant ⟨⟨real,wr,mem⟩,b,up⟩
  subst g
  exact ad.co_cycle before co

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.grant_minimal
