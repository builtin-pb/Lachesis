import Kernels.GemmFp4.Joined
/-! # The peer accesses of the allocator -/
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


include a h hr hx ad done

theorem hand_life (remote : X.Remote e (.hand u)) :
    X.InLifetime (X.home (.hand u)) e := by
  have hi := remote_not_init remote
  obtain ⟨hm,mem,_,ne⟩ := remote
  rw [location_home hx] at ne ⊢
  obtain ⟨t,m,k,o,eq,ev,_⟩ := hand_event a h hr hx ad hi hm mem
  obtain ⟨nm,_,_,named,_⟩ := id hx
  obtain ⟨i,j,ti,_,row⟩ := Prog.own_name named ev
  obtain ⟨rfl⟩ := (Prod.mk.inj ti).2
  obtain ⟨r,at_,hit⟩ := Option.bind_eq_some_iff.mp row
  obtain ⟨d,slot,op,x,z,mark,pc,run⟩ := (Window.full hx).touched h a hr ad
    ((List.getElem?_eq_some_iff.mp at_).1.le) at_ (Touch.own hit (l := .hand u) (by simp))
  have line : d.spot.pc = 646 := by
    obtain ⟨g',a',b',site⟩ := mark
    have ok : Static.lines (fun p gi => match gi.2 with | .alloc .. => p == 646 | _ => true) 0 text.program.body := by by_reduction
    rw [← pc]
    simpa using Static.lines.get ok site
  have made : Made t (wins ℓ t) d.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
  locate made line with past
  refine joined a h hr hx ad done past.2 slot past.1 ev ?_ (u := u) (by omega) ne
  cases tc : X.tcgen05 e
  · exact .inl rfl
  exact .inr (by rw [allocator,tc,acc?,ev];rfl)

theorem grant_life (remote : X.Remote e (.cell u i n)) (grant : CellGrant X name u e) :
    X.InLifetime (X.home (.cell u i n)) e := by
  obtain ⟨_,_,_,ne⟩ := remote
  rw [location_home hx] at ne ⊢
  obtain ⟨t,m,c,y,zero,grp,_,slot,site,_,ev⟩ := grant
  have w0 : kind t = 0 := by unfold kind; rw [zero]; rfl
  exact joined a h hr hx ad done w0 slot site ev
    (.inr (by rw [allocator,tcgen05,acc?,ev];rfl)) grp.symm ne

end Lachesis.GemmFp4
