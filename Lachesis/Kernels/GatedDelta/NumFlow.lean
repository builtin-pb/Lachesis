import Kernels.GatedDelta.NumAnchor

/-! # What the buffers hold at a time

`σ.Left l T v`: the last write of `l` before `T` left `v` there. A read at `T` returns it (`Left.read`); a write leaves
what it wrote until another falls between (`Timed.left`). Which writes there are is read off the scripts (`quiet`). -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {e x : H.E} {l : Loc} {T S : Nat}

/-- The last write of `l` before the time `T` left the slice `v` there. -/
def Scene.Left (σ : Scene H) (l : Loc) (T v : Nat) : Prop := ∃ x S, σ.Timed x l S ∧ H.X.Writes x ∧ S < T ∧
  (∀ {y : H.E} {R : Nat}, σ.Timed y l R → H.X.Writes y → R < T → R ≤ S) ∧
  ∃ j w, (H.X.fp x)[j]? = some l ∧ H.X.wv x = .num w ∧ bits w ((H.X.space l).bits*j) (H.X.space l).bits = v

namespace Scene

theorem Timed.left (X : σ.Timed x l S) (w : H.X.Writes x) (lt : S < T) (quiet : ∀ {y : H.E} {R : Nat}, σ.Timed y l R → H.X.Writes y → S < R → R < T → False)
    {j v : Nat} (hj : (H.X.fp x)[j]? = some l) (hv : H.X.wv x = .num v) : σ.Left l T (bits v ((H.X.space l).bits*j) (H.X.space l).bits) :=
  ⟨x,S,X,w,lt,fun hy hw hR => Nat.le_of_not_lt fun h => quiet hy hw h hR,j,v,hj,hv,rfl⟩

/-- It stays while nothing is written. -/
theorem Left.stay {T' v : Nat} (h : σ.Left l T v) (le : T ≤ T') (quiet : ∀ {y : H.E} {R : Nat}, σ.Timed y l R → H.X.Writes y → T ≤ R → R < T' → False) : σ.Left l T' v := by
  obtain ⟨x,S,X,w,lt,last,rest⟩ := h
  exact ⟨x,S,X,w,by omega,fun hy hw hR => (Nat.lt_or_ge _ T).elim (last hy hw) fun ge => (quiet hy hw ge hR).elim,rest⟩

/-- **A read returns what was left.** -/
theorem Left.read (flow : σ.Flow) (r : H.X.Reads e) (val : Nat → Nat) (h : ∀ i l, (H.X.fp e)[i]? = some l → ∃ T, σ.Timed e l T ∧ σ.Left l T (val i)) (some_ : H.X.fp e ≠ []) :
    ∃ n, H.X.rv e = .num n ∧ n < 2^((H.X.fp e).map fun l => (H.X.space l).bits).sum ∧ ∀ i l, (H.X.fp e)[i]? = some l → bits n ((H.X.space l).bits*i) (H.X.space l).bits = val i := by
  have rf {i l} (hi : (H.X.fp e)[i]? = some l) : ∃ x, H.X.rf x l e ∧ ∃ j w, (H.X.fp x)[j]? = some l ∧ H.X.wv x = .num w ∧ bits w ((H.X.space l).bits*j) (H.X.space l).bits = val i := by
    obtain ⟨T,ht,x,S,X,w,lt,last,rest⟩ := h i l hi
    exact ⟨x,flow ht r X w lt last,rest⟩
  rcases H.ok.wf.rv_wf e r with ⟨obj,x,l,hx,eq⟩ | ⟨⟨n,hn,lt⟩,slices⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (H.ok.wf.rf_wf _ _ _ hx).2.2.2
    obtain ⟨x',hx',j,w,-,hw,-⟩ := rf hi
    obtain rfl := H.ok.wf.rf_unique _ _ _ _ hx hx'
    rw [eq,hw] at obj; cases obj
  · refine ⟨n,hn,lt,fun i l hi => ?_⟩
    obtain ⟨x,hx,j,w,hj,hw,hv⟩ := rf hi
    have := (slices x l hx).2 i j (val i) hi hj (by rw [hw]; exact congrArg some hv)
    rw [hn] at this
    exact Option.some.inj this

end Scene
/-! ## Where a use lies in its stage -/

/-- The first byte or column of a stage. -/
def Zone.start (z : Zone) (N : Nat) : Nat := z.base + z.size*(N%z.depth)

/-- The place `o` in a stage: a byte, or a column in the row `r`. -/
def Zone.loc (z : Zone) (c : Fin k.nctas) (N r o : Nat) : Loc := if z.tensor then .cell c r (z.start N + o) else sm c (z.start N + o)

/-- The rows, of each 32, and the places in the stage that a use names at most. -/
def Use.room (u : Use) : (Nat × Nat) × Nat × Nat := match u.part with
  | .half h => ((0,32),8192*h,8192*h+8192)
  | .lanes q => ((0,32),128*q,128*q+128)
  | .span sh m half row col => ((row,row + if sh = .s32x32b then 32 else 16),col - u.zone.start u.j,col - u.zone.start u.j + sh.width m half)
  | .rows m w col => ((0,m),col - u.zone.start u.j,col - u.zone.start u.j + w)
  | _ => ((0,32),0,u.zone.size)

def Within (R : (Nat × Nat) × Nat × Nat) (r o : Nat) : Prop := (R.1.1 ≤ r%32 ∧ r%32 < R.1.2) ∧ R.2.1 ≤ o ∧ o < R.2.2

theorem Use.inside.room {u : Use} {even : Bool} {n : Nat} (ok : u.inside even = true) (he : even = true → n % 2 = 0) (ha : u.alloc = false)
    (own : ∀ pc, u.part = .own pc → ∀ s ∈ Own.spans t.2 n pc, ∀ b < s.2, u.start n ≤ s.1+b ∧ s.1+b < u.start n + u.zone.size) (h : u.Cells t n l) :
    ∃ r o, Within u.room r o ∧ l = u.zone.loc t.1 (n+u.j) r o ∧ o < u.zone.size ∧ r < 128 := by
  have stage (h : (Nat.beq u.zone.depth 1 || even && Nat.beq u.zone.depth 2) = true) : (n+u.j)%u.zone.depth = u.j%u.zone.depth := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
    rcases h with h | ⟨e,h⟩ <;> rw [h]
    · omega
    · have := he e; omega
  have lane : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold Use.Cells at h
  unfold Use.inside at ok
  unfold Use.start at own
  unfold Use.room Zone.loc Zone.start Within
  dsimp only at h
  have w4 := Nat.mod_lt (wp t) (show 0 < 4 by decide)
  split at h <;> rename_i e <;> rw [e] at ok ⊢ <;> simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at ok <;> dsimp only
  · split at h
    · next z => obtain ⟨r,hr,o,ho,rfl⟩ := h; unfold Zone.Has at ho; exact ⟨r,o-(u.zone.base+u.zone.size*((n+u.j)%u.zone.depth)),by omega,by rw [ite_eq_left z]; congr 1; omega,by omega,by omega⟩
    · next z => obtain ⟨o,ho,rfl⟩ := h; unfold Zone.Has at ho; exact ⟨0,o-(u.zone.base+u.zone.size*((n+u.j)%u.zone.depth)),by omega,by rw [ite_eq_right z]; congr 1; omega,by omega,by omega⟩
  · rename_i g
    obtain ⟨o,ho,rfl⟩ := h
    exact ⟨0,8192*g+o,by omega,by rw [ok.1.1]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega,by omega,by omega⟩
  · rename_i g
    obtain ⟨o,ho,rfl⟩ := h
    exact ⟨0,128*g+4*ln t+o,by omega,by rw [ok.1.1]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega,by omega,by omega⟩
  · obtain ⟨s,hs,o,ho,rfl⟩ := h
    have := own _ e s hs o ho
    exact ⟨0,s.1+o-(u.zone.base+u.zone.size*((n+u.j)%u.zone.depth)),by omega,by rw [ok]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega,by omega,by omega⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    rename_i sh m half row col
    obtain ⟨⟨⟨⟨⟨z,dp⟩,m4⟩,rw_⟩,lo⟩,hi⟩ := ok
    have := column_lt (sh := sh) (half := half) (lane := ln t) hj m4
    have st := stage dp
    have low : (sh.off (ln t) j).1 < if sh = .s32x32b then 32 else 16 := by cases sh <;> simp [TcShape.off] <;> omega
    refine ⟨32*(wp t%4)+row+(sh.off (ln t) j).1,col+tcColumn sh (ln t) j half-(u.zone.base+u.zone.size*(u.j%u.zone.depth)),⟨by omega,by omega⟩,?_,by omega,by omega⟩
    rw [z,ite_eq_left rfl,st]
    unfold tcCell
    congr 1; omega
  · obtain ⟨r,hr,hm,o,h1,h2,rfl⟩ := h
    obtain ⟨⟨⟨z,dp⟩,lo⟩,hi⟩ := ok
    have st := stage dp
    exact ⟨r,o-(u.zone.base+u.zone.size*(u.j%u.zone.depth)),⟨by omega,by omega⟩,by rw [z,ite_eq_left rfl,st]; congr 1; omega,by omega,by omega⟩
  · rw [ha] at ok; cases ok

/-- **A use of a piece** lies in its box. -/
theorem Piece.room {i n : Nat} {B : List Cue} {c : Cue} {u : Use} (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (ha : u.alloc = false) (h : u.Cells t n l) :
    ∃ r o, Within u.room r o ∧ l = u.zone.loc t.1 (n+u.j) r o ∧ o < u.zone.size ∧ r < 128 := by
  obtain ⟨e,even,ok⟩ := p.inside
  refine Use.inside.room (ok c hc u hu) even ha (fun pc hp s hs b hb => ?_) h
  have cell : u.Cells t n (sm t.1 (s.1+b)) := by unfold Use.Cells; rw [hp]; exact ⟨s,hs,b,hb,rfl⟩
  obtain ⟨o,ho⟩ := p.holds hc hu ha cell
  have z : u.zone.tensor = false := by have := ok c hc u hu; unfold Use.inside at this; rw [hp] at this; simpa using this
  have := ho.byte z
  simp only [sm,Loc.byte.injEq,true_and] at this
  have h2 := ho.has
  unfold Zone.Has at h2
  unfold Use.start
  omega

theorem Zone.loc_holds {z : Zone} {c : Fin k.nctas} {N r o : Nat} (hr : r < 128) (ho : o < z.size) : z.Holds c N (z.start N + o) (z.loc c N r o) := by
  refine ⟨?_,fun h => ⟨r,hr,by rw [loc,ite_eq_left h]⟩,fun h => by rw [loc,h]; rfl⟩
  unfold Zone.Has Zone.start; omega

/-- Two places are one only if the buffer, the stage and the place are the same. -/
theorem Zone.loc_same {z z' : Zone} {c c' : Fin k.nctas} {N N' r r' o o' : Nat} (hr : r < 128) (ho : o < z.size) (hr' : r' < 128) (ho' : o' < z'.size) (e : z.loc c N r o = z'.loc c' N' r' o') :
    c = c' ∧ z = z' ∧ N%z.depth = N'%z.depth ∧ o = o' ∧ (z.tensor = true → r = r') := by
  obtain ⟨rfl,rfl,m,s⟩ := (loc_holds (c := c) (N := N) hr ho).same (e ▸ loc_holds (c := c') (N := N') hr' ho')
  refine ⟨rfl,rfl,m,by unfold Zone.start at s; rw [m] at s; omega,fun h => ?_⟩
  unfold loc at e
  rw [ite_eq_left h,ite_eq_left h] at e
  exact (Loc.cell.inj e).2.1

/-! ## Which writes there are -/

def apartB (z : Zone) (R R' : (Nat × Nat) × Nat × Nat) : Bool := z.tensor && (Nat.ble R.1.2 R'.1.1 || Nat.ble R'.1.2 R.1.1) || Nat.ble R.2.2 R'.2.1 || Nat.ble R'.2.2 R.2.1

/-- No line writes in the box `R` of a stage of `z` from the rank `ρ` on and before `ρ'`. -/
def quiet (z : Zone) (R : (Nat × Nat) × Nat × Nat) (ρ ρ' : Nat) : Bool := roles.all fun r => (usesOf r z).all fun x =>
  !x.2.2.write || Nat.blt (rank z r x.2.1.pos) ρ || Nat.ble ρ' (rank z r x.2.1.pos) || apartB z x.2.2.room R

namespace Scene

/-- What a time is made of. -/
theorem Timed.stands (hσ : σ.lines = scriptOf) (h : σ.Timed e l T) : ∃ t i n B c u r o, σ.Uses e l t i n c u ∧ Piece t i n B ∧ c ∈ B ∧ u.alloc = false ∧
    T = 10000*(n+u.j) + rank u.zone (role (wp t)) c.pos ∧ rank u.zone (role (wp t)) c.pos < 10000 ∧ Within u.room r o ∧ l = u.zone.loc t.1 (n+u.j) r o ∧ o < u.zone.size ∧ r < 128 := by
  obtain ⟨t,i,n,c,u,U,ha,rfl⟩ := h.use
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  obtain ⟨_,_,_,τ,-,Q,N⟩ := id U.spot
  obtain ⟨r,o,w,e,ho,hr⟩ := p.room hc U.use ha (N.2.2.2.2 l (by rw [← Q.bytes]; exact U.at_))
  exact ⟨t,i,n,B,c,u,r,o,U,p,hc,ha,rfl,(p.plain hc U.use).2,w,e,ho,hr⟩

/-- Between two times of one stage no write falls in the box. -/
theorem quiet_at (hσ : σ.lines = scriptOf) {z : Zone} {c : Fin k.nctas} {N r o ρ ρ' R : Nat} {Q : (Nat × Nat) × Nat × Nat} (q : quiet z Q ρ ρ' = true) (hq : Within Q r o) (ho : o < z.size) (hr : r < 128)
    (hl : l = z.loc c N r o) (le : ρ' ≤ 10000) (h : σ.Timed e l R) (w : H.X.Writes e) (h1 : 10000*N + ρ ≤ R) (h2 : R < 10000*N + ρ') : False := by
  obtain ⟨t,i,n,B,b,u,r',o',U,p,hc,ha,rfl,lt,W,e',ho',hr'⟩ := h.stands hσ
  obtain ⟨rfl,rfl,m,rfl,row⟩ := Zone.loc_same hr ho hr' ho' (hl.symm.trans e')
  have N' : n+u.j = N := by omega
  have wr : u.write = true := by
    obtain ⟨_,_,_,_,-,T,N⟩ := U.spot
    exact N.2.2.2.1 (T.writes.mp w)
  have := List.all_eq_true.mp (List.all_eq_true.mp q _ (mem_roles (role (wp t)))) _ (mem_usesOf p.mem hc U.use)
  unfold Within at W hq
  simp only [apartB,wr,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at this
  rcases this with (h | h) | (⟨h3,h | h⟩ | h) | h
  · omega
  · omega
  · have := row h3; omega
  · have := row h3; omega
  · omega
  · omega

end Scene
end Lachesis.GatedDelta
