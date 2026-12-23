import Proofs.Snapshot.Fp8Gemm.Sound
import Proofs.Snapshot.Fp8Gemm.CLC.Requests

/-! # Every tile is some visit's

A cluster of the grid ran, and then its first visit works on its own tile, or one request cancelled its launch, and then
the requesting cluster's next visit works on that tile. So each half tile of the output is worked on by one CTA in one
visit, which all of the CTA's epilogue threads finish. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output
open Defined.Tile (mine site)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t : Thread ℓ} {i k : Nat}

/-- A finished epilogue thread has ended each of its visits. -/
theorem closed (four : 4 ≤ t.2.val/32) (done : Exited (Prog.env (ℓ.prog program) t) ((v.run t).st (runs t).length))
    (hi : i ≤ (v.book t).last) : ∃ k, Cells.Event v t 1852 i k := by
  have role := Cells.epilogue h four
  obtain ⟨p,s⟩ := (v.log t).chose
  have entered := s.active done
  have high : program.body.length ≤ ((v.run t).st (runs t).length).pc := List.getElem?_eq_none_iff.mp done
  have size : 1853 < program.body.length := by decide +kernel
  have job := role
  unfold View.assigned at job
  obtain ⟨j,band,_⟩ := s.body
  rw [job] at band
  have small : j ≤ (runs t).length := by
    by_contra! late
    have := (band.inside entered late le_rfl).2
    change _ < 1853 at this
    omega
  have pc : ((v.run t).st j).pc = 1853 := band.endAt small
  have past := v.finished role band.le small (by rw [pc]; decide)
  obtain ⟨z,eq,atZ,low,_⟩ := v.boundary t role hi (band.le.trans small)
  have m := (v.grows t).monotone (show i+1 ≤ (v.book t).last+1 by omega)
  exact ⟨z,⟨hi,low,by omega⟩,by omega,atZ (by omega)⟩

/-- The CTA at one place of a cluster. -/
theorem seat (h : Host ℓ program a b c) {u : Fin ℓ.nctas} {ox oy : Nat} (hx : ox < 2) (hy : oy < 2) :
    ∃ u' : Fin ℓ.nctas, ℓ.clusters.clu u' = ℓ.clusters.clu u ∧ spot ℓ u' = (ox,oy) := by
  have c := corner_cta h u.isLt
  have bounds := grid_bounds h
  have even := c.even
  have inside := c.inside
  have grid : ℓ.grid.1 % 2 = 0 ∧ ℓ.grid.2.1 % 2 = 0 := by
    rw [h.grid]; unfold hostGrid; split <;> simp only <;> omega
  generalize (pos ℓ.grid u).1 - (spot ℓ u).1 = x at c even inside
  generalize (pos ℓ.grid u).2.1 - (spot ℓ u).2 = y at c even inside
  have small : linearIndex ℓ.grid (x+ox,y+oy,0) < ℓ.nctas := linearIndex_lt (by change x+ox < _; omega) (by change y+oy < _; omega) (by change 0 < ℓ.grid.2.2; omega)
  have at_ : pos ℓ.grid (linearIndex ℓ.grid (x+ox,y+oy,0)) = (x+ox,y+oy,0) :=
    pos_linearIndex (by change x+ox < _; omega) (by change y+oy < _; omega)
  have place : spot ℓ (linearIndex ℓ.grid (x+ox,y+oy,0)) = (ox,oy) := by
    simp only [spot,at_,Prod.mk.injEq]; omega
  refine ⟨⟨_,small⟩,?_,place⟩
  have own := corner_cta h small
  rw [place,at_,show (x+ox,y+oy,0).1 - (ox,oy).1 = x by simp,show (x+ox,y+oy,0).2.1 - (ox,oy).2 = y by simp] at own
  exact own.index.trans c.index.symm

/-- A reply that names a cluster is a success. -/
theorem success {K : Clusters} {raw C : Nat} (yes : clcAnswer K raw = some (some C)) : raw.testBit clcSuccess = true := by
  unfold clcAnswer at yes
  dsimp only at yes
  split at yes <;> try contradiction
  split at yes
  · cases yes
  simp_all

variable {S : Thread ℓ → State}

include F in
/-- **Every half tile inside the output's tiles is the work of one CTA in one visit.** -/
theorem worked (last : ∀ t, (v.run t).st (runs t).length = S t)
    (fate : ∀ t, Exited (Prog.env (ℓ.prog program) t) (S t) ∨ ∃ t' i, (ℓ.prog program).Cancels runs t' i (ℓ.clusters.clu t.1))
    {r n : Nat} (hr : r < 2*tilesM (M ℓ)) (hn : n < 2*tilesN (N ℓ)) :
    ∃ (u : Fin ℓ.nctas) (i C : Nat), C = linearIndex ℓ.grid (if alongN (M ℓ) (N ℓ) then (2*(n/2),2*(r/2),0) else (2*(r/2),2*(n/2),0)) ∧
      ∀ t : Thread ℓ, t.1 = u → 4 ≤ t.2.val/32 → Exited (Prog.env (ℓ.prog program) t) ((v.run t).st (runs t).length) ∧
        i ≤ (v.book t).last ∧ mine ℓ u (site v t i).1 (site v t i).2 = (r,n) ∧ Works v t C i := by
  obtain ⟨x,y,swap⟩ : ∃ x y, alongN (M ℓ) (N ℓ) = true ∧ x = 2*(n/2)+r%2 ∧ y = 2*(r/2)+n%2 ∨
      alongN (M ℓ) (N ℓ) = false ∧ x = r ∧ y = n := by
    cases alongN (M ℓ) (N ℓ)
    · exact ⟨r,n,.inr ⟨rfl,rfl,rfl⟩⟩
    exact ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩
  have inside : x < ℓ.grid.1 ∧ y < ℓ.grid.2.1 := by
    rw [show ℓ.grid = hostGrid (M ℓ) (N ℓ) from h.grid]
    unfold hostGrid
    rcases swap with ⟨sw,rfl,rfl⟩|⟨sw,rfl,rfl⟩ <;> rw [sw] <;> constructor <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> omega
  have bounds := grid_bounds h
  have small : linearIndex ℓ.grid (x,y,0) < ℓ.nctas := linearIndex_lt inside.1 inside.2 (by change 0 < ℓ.grid.2.2; omega)
  let u₀ : Fin ℓ.nctas := ⟨_,small⟩
  have at_ : pos ℓ.grid u₀ = (x,y,0) := pos_linearIndex inside.1 inside.2
  have spot₀ : spot ℓ u₀ = (x%2,y%2) := by simp only [spot,at_]
  have corner := corner_cta h u₀.isLt
  rw [spot₀,at_] at corner
  have back : ∀ u : Nat, spot ℓ u = (x%2,y%2) → mine ℓ u (x-x%2) (y-y%2) = (r,n) := by
    intro u hu
    unfold mine tile Defined.Tile.swaps
    rw [hu]
    rcases swap with ⟨sw,rfl,rfl⟩|⟨sw,rfl,rfl⟩ <;> simp only [sw,ite_true,ite_false,Bool.false_eq_true,Prod.mk.injEq] <;> omega
  have index : ℓ.clusters.clu u₀ = linearIndex ℓ.grid (if alongN (M ℓ) (N ℓ) then (2*(n/2),2*(r/2),0) else (2*(r/2),2*(n/2),0)) := by
    rw [corner.index]
    have half (z : Nat) : z-z%2 = 2*(z/2) := by omega
    have other (p q : Nat) : 2*(p/2)+q%2-(2*(p/2)+q%2)%2 = 2*(p/2) := by omega
    have down (p q : Nat) : 2*((2*(p/2)+q%2)/2) = 2*(p/2) := by omega
    rcases swap with ⟨sw,rfl,rfl⟩|⟨sw,rfl,rfl⟩ <;> simp only [sw,ite_true,ite_false,Bool.false_eq_true,half,other,down]
  -- the cluster ran, or a request cancelled it
  by_cases cancelled : ∃ t' i, (ℓ.prog program).Cancels runs t' i (ℓ.clusters.clu u₀)
  swap
  · refine ⟨u₀,0,_,index,fun t cta four => ⟨by rw [last]; exact (fate t).resolve_right (by rw [cta]; exact cancelled),Nat.zero_le _,?_,.own (by rw [cta])⟩⟩
    have := back u₀ spot₀
    simp only [site,cta,spot₀,at_]
    exact this
  obtain ⟨t',i',raw,j,ask,ans⟩ := cancelled
  -- the request's own cluster, and its CTA at the tile's place
  obtain ⟨u,same,spot'⟩ := seat h (u := t'.1) (ox := x%2) (oy := y%2) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  obtain ⟨e,name₀⟩ := F.total (.own t' i' 0 j) (by simp [Prog.evAt,ask])
  obtain ⟨row,hrow,part⟩ := Option.bind_eq_some_iff.mp ask
  have ev := v.index.own name₀ hrow part
  have here : InCluster ℓ u t' := same.symm
  obtain ⟨m,q,_,_,_,offer,_,name⟩ := CLC.issuing v u here ev
  have answered : CLC.answered v u m raw := by
    refine ⟨offer,q,?_⟩
    have p := name
    rw [← CLC.turn_index m] at p
    obtain ⟨e',_,packet⟩ := CLC.packet v u (s := CLC.cell m) (n := m/2) (by rw [CLC.turn_index]; assumption) p
    exact ⟨e',by have := packet.bytes; rwa [CLC.turn_index] at this⟩
  obtain ⟨stream,D⟩ := CLC.responses v u F.sch
  obtain ⟨le,value⟩ := D.correct answered
  have more : m < stream.extra := by
    refine (stream.more m).mp ?_
    rw [value]
    exact success ans
  refine ⟨u,m+1,_,index,fun t cta four => ?_⟩
  have role := Cells.epilogue h four
  have ran : Exited (Prog.env (ℓ.prog program) t) ((v.run t).st (runs t).length) := by
    rw [last]
    refine (fate t).resolve_right fun ⟨t₂,i₂,cancel⟩ => ?_
    have none := (F.sch.2.2 _ _ _ cancel).2 t' (by change ℓ.clusters.clu t'.1 = _; rw [← same,cta])
    rw [none] at hrow; cases hrow
  obtain ⟨z,hz⟩ := place_covers h (u := u) (t := t) (by rw [InCluster,cta])
  have reads : z ∈ readers := reader_iff.mpr (by
    unfold View.assigned at role
    rw [← hz,place_job] at role
    rw [role]; nofun)
  obtain ⟨ends,raws⟩ := D.stopped F.sch F.total reads (by rw [hz]; exact ran)
  replace hz : place h u z = t := hz
  simp only [hz] at ends raws
  have got : (v.book t).raw m = raw := (raws m le).trans value
  have c' := corner_answer h ans
  have eq := corner.index.symm.trans c'.index
  have p₁ := pos_linearIndex (e := ℓ.grid) (p := (_,_,0)) corner.inside.1 corner.inside.2
  have p₂ : pos ℓ.grid (linearIndex ℓ.grid (bits raw 0 32,bits raw 32 16,0)) = (bits raw 0 32,bits raw 32 16,0) := pos_linearIndex c'.inside.1 c'.inside.2
  rw [eq,p₂] at p₁
  simp only [Prod.mk.injEq] at p₁
  obtain ⟨ex,ey,_⟩ := p₁
  refine ⟨ran,by omega,?_,.given (by omega) (by rw [got]; exact ans)⟩
  have yes := success ans
  change raw.testBit 64 = true at yes
  simp only [site,got,Defined.Tile.corner,yes,ite_true]
  rw [ex,ey]
  exact back u spot'

end Lachesis.Gemm.Result
