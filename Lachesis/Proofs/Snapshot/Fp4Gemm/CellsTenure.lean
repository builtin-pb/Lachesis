import Proofs.Snapshot.Fp4Gemm.CellsSettled
import Proofs.Snapshot.Fp4Gemm.ValidValues

/-! # A cell is used between its grant and its free

What `Valid.Tenure` asks: `from_grant` and `to_free` say it of the grant and the free that there are, and the use's own thread has
passed barrier 2, so its pair's grant is there (`grant_there`). -/
namespace Lachesis.Fp4.Cells
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {s : Thread ℓ} {u a b n : Nat}
  {p : Spot} {r : StepOut Loc} {e : E}

/-- **Whoever is past barrier 2 has the grant of its pair behind it**, with all their cells. -/
theorem grant_there (W : Whole T) (d : Did T s p n r) (sits : kind s ≠ 5) (part : p.part = 1) (home : u / 2 = pair s) (low : a < 128) (few : b < 512) :
    ∃ g, Of T u a b 0 g := by
  have once : 0 < uses false s := Nat.one_pos
  obtain ⟨_,_,_,b'⟩ := d.before ((visit_iff (visit_line false s 0)).mpr ⟨false,sits,0,once,rfl⟩) (by
    rw [Spot.lt_def]; exact .inl (by rw [part]; simp [visit]))
  let z : Thread ℓ := (s.1,⟨0,by rw [T.host.threads]; decide⟩)
  have kz : kind z = 0 := lane_zero rfl
  obtain ⟨_,_,_,_,_,_,d',_⟩ := b'.passed W sits once (t := z) rfl (show kind z ≠ 5 by omega)
  obtain ⟨t,m,q,S,zero,even,near,_⟩ := Valid.granter W.total d' rfl (by
    rw [show visit false z 0 = ⟨0,0,0,0,644⟩ by simp [visit,kz]]; unfold Valid.grantSpot; earlier)
  obtain ⟨_,_,y,cs,_,_,rec⟩ := Valid.even_record S W.total zero even
  obtain ⟨g,name,ev⟩ := S.own W (k := 4) (j := 0) (by rw [rec]; rfl)
  have near : u / 2 = pair t := home.trans near.symm
  refine ⟨g,?_,low,.grant S zero even near name ev⟩
  rw [Exec.In,Exec.fp,ev]
  cases (Valid.kinds_of W.total S).own (k := 4) (j := 0) (a := ⟨cs,.rmw .weak (.alloc 0 16) none y⟩) (by rw [rec]; rfl) with
  | grant _ _ _ _ fp => exact (fp _).mpr ⟨u,a,b,rfl,near,low,few⟩
  | moved h => cases h.1
  | count _ _ op => rcases op with ⟨_,_,e⟩ | ⟨_,_,_,e⟩ <;> cases e
  | bar _ op => rcases op with ⟨_,_,_,_,e⟩ | ⟨_,_,_,e⟩ <;> cases e
  | query _ op _ | peek _ op => rcases op with e | e <;> cases e
  | _ => rename_i op; cases op

/-- An access that moves data in a cell is a use of a turn between the first and the last. -/
theorem use_turn (W : Whole T) (h : Valid.Uses G e (.cell u a b)) : ∃ n, 0 < n ∧ n < ⊤ ∧ Of T u a b n e ∧ ∃ g, Of T u a b 0 g := by
  obtain ⟨at_,x,act,moves⟩ := h
  have mem : G.IsMemOp e := by
    have touch : ∀ {p : Perf} (o : Op E p), Valid.moves o = true → o.reads = true ∨ o.writes = true := by
      intro p o h; cases o <;> first | exact .inl rfl | exact .inr rfl
    refine (touch x.2 moves).imp (fun rd => by rw [Exec.Reads,act]; exact rd) fun wr => ?_
    unfold Exec.Writes
    split <;> [trivial; (rw [act]; exact wr)]
  have init : ¬G.IsInit e := by rintro ⟨_,_,i⟩; simp [Exec.acc?,i] at act
  obtain ⟨low,n,use⟩ := cover W at_ mem init
  have whole : Of T u a b n e := ⟨at_,low,use⟩
  rcases use.split with ⟨_,_,_,_,_,_,_,_,_,_,_,ev⟩ | ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ | ⟨pos,lt,few,⟨_,_,_,_,_,_,_,low',home,did,_⟩ | ⟨_,_,_,_,_,_,_,w,_,_,_,_,home,_⟩⟩
  iterate 2 rw [Exec.acc?,ev] at act; cases act; cases moves
  · exact ⟨n,pos,lt,whole,grant_there W did (by omega) rfl (by unfold pair; omega) low few⟩
  · obtain ⟨_,_,_,did,_⟩ := w.issued
    exact ⟨n,pos,lt,whole,grant_there W did (by rw [w.lead.warp]; decide) rfl home low few⟩

/-- **Every multiply, copy of factors and load of a cell comes after a grant of the cell and before any free of it.** -/
theorem tenure (W : Whole T) : Valid.Tenure G where
  granted h := by
    obtain ⟨n,pos,_,use,g,ag⟩ := use_turn W h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ := ag.granted
    obtain ⟨inG,_,_,px⟩ := inside ag
    obtain ⟨inE,_,_,py⟩ := inside use
    refine ⟨g,⟨_,_,_,_,_,ev⟩,inG,(from_grant W ag pos use).on_cell inG inE (spaced v) ?_ px py⟩
    rintro rfl
    obtain ⟨_,x,act,moves⟩ := h
    rw [Exec.acc?,ev] at act; cases act; cases moves
  freed {e f u a b} h free inF := by
    obtain ⟨n,_,lt,use,_⟩ := use_turn W h
    obtain ⟨t,m,r,_,_,did,zero,home,name,ev⟩ := Valid.free_at W.total T free inF
    have last : Of T u a b ⊤ _ := ⟨inF,use.low,.free did zero home name ev⟩
    obtain ⟨inE,_,_,px⟩ := inside use
    obtain ⟨_,_,_,py⟩ := inside last
    refine (to_free W use lt last).on_cell inE inF (spaced v) ?_ px py
    rintro rfl
    obtain ⟨_,x,act,moves⟩ := h
    rw [Exec.acc?,ev] at act; cases act; cases moves

end Lachesis.Fp4.Cells
