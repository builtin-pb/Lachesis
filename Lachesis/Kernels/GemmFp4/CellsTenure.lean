import Kernels.GemmFp4.CellsWritten
import Kernels.GemmFp4.CellSource

/-! # Allocation and release around each cell access -/
namespace Lachesis.GemmFp4.Cells
open Front Static Warp Exec Stall
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

include adm h hr hx ad key in
theorem used (at_ : G.In e (.cell u a b)) (use : CellUse G e) : ∃ n, Of G runs nm u a b n e := by
  obtain ⟨low,n,acc⟩ := cover adm h hr hx ad key at_ use
  exact ⟨n,at_,low,acc⟩

include adm h hr hx ad key total
/-- The initial CTA barrier conveys the grant to the step or load fence. -/
theorem grant_reaches (sits : kind s ≠ 5) (same : u / 2 = pair s)
    (d : Did runs s p n r') (part : p.part = 1) (hf : G.ev f = .own s (s,n) 0 (.fence .tcAfter)) :
    ∃ g, CellGrant G nm u g ∧ G.BaseCause g f := by
  have once : 0 < uses false s := Nat.one_pos
  have ahead : visit false s 0 < p := by
    rw [Spot.lt_def]; exact .inl (by rw [part]; simp [visit])
  obtain ⟨n',r₁,less,b⟩ := d.prior adm h hr hx ad ((visit_iff (visit_line false s 0)).mpr ⟨false,sits,0,once,rfl⟩) ahead
  let z : Thread ℓ := (s.1,⟨0,by rw [h.threads]; decide⟩)
  have kz : kind z = 0 := lane_zero rfl
  obtain ⟨m',r₂,a,w,_,_,d',ha,hw,_,tw,path⟩ := b.passed adm h hr hx ad sits once (t := z) rfl (show kind z ≠ 5 by omega)
  obtain ⟨c,slot,_,site⟩ := d'.slot
  have late : grantAt < c.spot := by
    rw [site,show visit false z 0 = ⟨0,0,0,0,644⟩ by simp [visit,kz]]
    unfold grantAt
    earlier
  obtain ⟨t,j,d₀,lead,near,even,hit,op,spot,lt,carry⟩ :=
    leader_before adm h hr hx ad rfl kz slot late ha
  obtain ⟨v,atGrant⟩ := cell_record adm h hr hx ad lead even hit op spot lt
  obtain ⟨g,ng⟩ := total (.own t j 3 0) (by rw [Prog.evAt,atGrant]; rfl)
  have eg := Prog.ev_own key ng atGrant
  refine ⟨g,⟨t,j,d₀,v,lead,near.trans same.symm,even,hit,spot,ng,eg⟩,?_⟩
  exact (carry eg (by decide)).reach.path (path.trans
    (Exec.CausalPo.base (.of (hx.upTo.order hw hf (.inl less)) (.inr (.inr (.inl (by rw [Exec.tcAfterFence,hf])))) (Exec.not_allocator tw))))

theorem before (ax : Of G runs nm u a b n x) :
    ∃ g, CellGrant G nm u g ∧ G.In g (.cell u a b) ∧ G.Cause g x := by
  obtain ⟨few,sp⟩ := ax.use.split
  have finish {g} (ag : CellGrant G nm u g) (path : G.BaseCause g x) :
      G.In g (.cell u a b) ∧ G.Cause g x := by
    refine ⟨ag.facts.2.2.2.2.2.mpr ⟨rfl,ax.low,few⟩,path.cause (ax.moves_data.not_grant ag).symm ?_ (ax.generic hx)⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ := ag
    simp [proxy,ev]
  rcases sp with ⟨_,_,_,_,_,_,_,low,home,did,issue,ev,data,_⟩ | ⟨_,_,_,_,_,_,_,w,late,_,tc,_,home,data,_⟩
  · obtain ⟨_,_,f,d,hf,st⟩ := load_starts adm h hr hx ad key total low did issue ev (unit_data ev data)
    obtain ⟨g,ag,path⟩ := grant_reaches adm h hr hx ad key total (u := u) (by omega) (by unfold pair; omega) d rfl hf
    exact ⟨_,ag,finish ag (path.path st)⟩
  obtain ⟨_,_,f,d,hf,st⟩ := w.starts adm h hr hx ad key total late tc data
  obtain ⟨g,ag,path⟩ := grant_reaches adm h hr hx ad key total (by rw [w.lead.warp]; decide) home d rfl hf
  exact ⟨_,ag,finish ag (path.path st)⟩

include inj

theorem after (ax : Of G runs nm u a b n x) (af : CellFree G nm u f) : G.Cause x f := by
  obtain ⟨t,m,c,v,zero,home,slot,site,nf,ev⟩ := af
  have kz := lane_zero zero
  obtain ⟨m',c',slot',op,site'⟩ := at_tensor kz (.inr (.inr rfl))
  obtain rfl := (sorted_index (tape_sorted _ _) slot slot').2.mp (site.trans site'.symm)
  obtain ⟨_,_,eq,_,hit⟩ := Prog.own_name key ev
  cases eq
  obtain ⟨r,row,_⟩ := Option.bind_eq_some_iff.mp hit
  have took := (Window.full hx).called adm h hr ad (List.getElem?_eq_some_iff.mp row).1.le row slot' op
  rw [site'] at took
  have did : Did runs t (farewell t 881) m r := ⟨row,⟨_,slot',op,site'⟩,took⟩
  have sync : G.allocator f = true := by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,ev]
  have ne : x ≠ f := by
    obtain ⟨_,_,ex,_⟩ := ax.moves_data
    rintro rfl
    cases ex.symm.trans ev
  suffices G.BaseCause x f from this.cause ne (ax.generic hx) (by simp [proxy,ev])
  rcases ax.use.split.2 with ⟨_,_,_,_,_,_,_,low,home',did',issue,ev',data,_⟩ | ⟨_,_,_,_,_,_,_,w,_,early,_,com,home',data,_⟩
  · exact loaded_free adm h hr hx ad key total low did' rfl issue ev' (unit_data ev' data) kz (home'.trans home.symm) did ev sync
  obtain ⟨_,_,_,d,_,hg,ev',_⟩ := w.issued
  exact filled_free adm h hr hx ad key inj total w.lead d (by earlier) d.inside hg com ev' (unit_data ev' data)
    ⟨_,ax.here,spaced hx⟩ kz (by rw [← home',← home]; rfl) did ev sync

theorem tenure : Tenure G nm where
  before use here := by
    obtain ⟨_,ax⟩ := used adm h hr hx ad key here use
    exact before adm h hr hx ad key total ax
  after use here af _ := by
    obtain ⟨_,ax⟩ := used adm h hr hx ad key here use
    exact after adm h hr hx ad key inj total ax af
  written use here rd := by
    obtain ⟨_,ax⟩ := used adm h hr hx ad key here use
    obtain ⟨_,w,aw,wr,ne,path⟩ := fill adm h hr hx ad key inj total ax rd
    exact ⟨w,aw.moves_data,wr,aw.here,ne,path.cause ne (aw.generic hx) (ax.generic hx)⟩

theorem race (tn : Tenure G nm) : ¬G.RaceAt (.cell u a b) := by
  rintro ⟨x,y,wr,mem,ix,iy,ex,ey,unit,at_,xy,yx,_⟩
  have ne := ne_of_conflict wr ix unit at_
  rcases cell_event adm h hr hx ad key ix (.inr wr) ex with ux|gx|fx <;>
    rcases cell_event adm h hr hx ad key iy mem ey with uy|gy|fy
  · obtain ⟨n,ax⟩ := used adm h hr hx ad key ex ux
    obtain ⟨m,ay⟩ := used adm h hr hx ad key ey uy
    have left (p : G.BaseCause x y) := xy (p.cause ne (ax.generic hx) (ay.generic hx))
    have right (p : G.BaseCause y x) := yx (p.cause ne.symm (ay.generic hx) (ax.generic hx))
    rcases lt_trichotomy n m with lt|rfl|lt
    · exact left (order adm h hr hx ad key inj total lt ax ay (.inl wr))
    · rcases peer hx inj ax ay wr with ⟨same,no⟩|p|p
      · rw [unit same] at no; cases no
      · exact left p
      exact right p
    exact right (order adm h hr hx ad key inj total lt ay ax (.inr wr))
  · obtain ⟨_,g,_,p⟩ := tn.before ux ex
    exact yx (CellGrant.one inj g gy ▸ p)
  · exact xy (tn.after ux ex fy ey)
  · obtain ⟨_,g,_,p⟩ := tn.before uy ey
    exact xy (CellGrant.one inj g gx ▸ p)
  · exact ne (CellGrant.one inj gx gy)
  · obtain ⟨_,g,_,p⟩ := grant_free adm h hr hx ad key fy ey
    exact xy (CellGrant.one inj g gx ▸ p)
  · exact yx (tn.after uy ey fx ex)
  · obtain ⟨_,g,_,p⟩ := grant_free adm h hr hx ad key fx ex
    exact yx (CellGrant.one inj g gy ▸ p)
  exact ne (CellFree.one inj fx fy)

end Lachesis.GemmFp4.Cells
#print axioms Lachesis.GemmFp4.Cells.tenure
#print axioms Lachesis.GemmFp4.Cells.race
