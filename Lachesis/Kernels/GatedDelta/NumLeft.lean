import Kernels.GatedDelta.NumMade

/-! # The nine products

What each run of multiplications of warps 8 and 10 leaves, from what the others left for it. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
open Slice (desc shCells)
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {rl : Role} {n j i : Nat}

theorem Zone.start_one {z : Zone} (h : z.depth = 1) : z.start n = z.base := by unfold Zone.start; rw [h,Nat.mod_one]; rfl

namespace Scene

/-- When the `i`th of `m` multiplications from the cue `r+1` on writes; what the last wrote stays until `E`. -/
def rung (b r m E i : Nat) : Nat := if i < m then b+r+i+1 else E

theorem Walked.leaves {ss : List Step} {at_ : Nat → Nat} (W : σ.Walked t i n ss at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = rl) {op : Contraction} {r m b E : Nat}
    {sh : Shape} {dst : Nat} {l rr : Nat → Nat} {acc : Nat → Bool} (later : ∀ i, acc (i+1) = true) (form : ∀ i, op.piece i ((n+j) % op.depth) = ⟨sh,dst,l i,rr i,acc i⟩)
    (mid : ∀ a < m, ∃ v, ss[r+a]? = some ⟨v,.product op.depth j (op.piece a)⟩) {p q : Nat} {s₀ s₁ : Step} {o₀ o₁ : MbOp}
    (h₀ : ss[p]? = some s₀) (h₁ : ss[q]? = some s₁) (t₀ : s₀.act.tick i n = some o₀) (t₁ : s₁.act.tick i n = some o₁) (pr : p < r) (rq : r+m ≤ q) (ok' : only rl (p+1) (q+1) (r+1) m = true)
    {α β : Mat} (hA : ∀ i < m, ∀ a, σ.During t a n (r+i+1) (r+i+1) → ∃ V, σ.Finds_ t a (some (.mma dst (sh.id.m,sh.id.n))) (Slice.aCells ⟨sh,dst,l i,rr i,acc i⟩ t.1) V ∧ ∀ r < sh.id.m, ∀ x < 16, bits V (16*(16*r+x)) 16 = α r (16*i+x))
    (hB : ∀ i < m, ∀ a, σ.During t a n (r+i+1) (r+i+1) → ∃ V, σ.Finds_ t a (some (.mma dst (sh.id.m,sh.id.n))) (Slice.bCells ⟨sh,dst,l i,rr i,acc i⟩ t.1) V ∧ ∀ s < sh.id.n, ∀ x < 16, bits V (16*(16*s+x)) 16 = β s (16*i+x))
    {z : Zone} {o : Nat} (ht : z.tensor = true) (hd : z.start (n+j) + o = dst) (ho : o + sh.id.n ≤ z.size)
    (ok : ((List.range m).all fun i => spots rl z (some (.mma dst (sh.id.m,sh.id.n))) (Slice.box sh o) (r+i+1) (r+i+1) j (rung b r m E i) (rung b r m E i) && quiet z (Slice.box sh o) (rung b r m E i) (rung b r m E i) &&
      quiet z (Slice.box sh o) (rung b r m E i+1) (rung b r m E (i+1)) && Nat.blt (rung b r m E i) (rung b r m E (i+1)) && Nat.ble (rung b r m E (i+1)) 10000) = true)
    {z₀ : Mat} (h₀' : if acc 0 then ∀ r' < sh.id.m, ∀ s < sh.id.n, σ.Kept [.cell t.1 (Mma.dRow (Slice.op ⟨sh,dst,0,0,true⟩) r') (dst+s)] (10000*(n+j)+rung b r m E 0) (z₀ r' s) else z₀ = fun _ _ => 0) (hm : 0 < m) :
    ∃ w : Mat, ∀ r' < sh.id.m, ∀ s < sh.id.n, Product .tc 16 m (α r') (β s) (z₀ r' s) (w r' s) ∧
      ∀ T, 10000*(n+j)+(b+r+m) < T → T ≤ 10000*(n+j)+E → σ.Kept [.cell t.1 (Mma.dRow (Slice.op ⟨sh,dst,0,0,true⟩) r') (dst+s)] T (w r' s) := by
  subst hr
  have D := W.pins hσ h₀ h₁ t₀ t₁ pr rq mid ok'
  choose! A hA using fun i hi => hA i hi _ (D i hi)
  choose! B hB using fun i hi => hB i hi _ (D i hi)
  obtain ⟨w,hw⟩ := run hσ flow (acc := acc) (at_ := fun i => at_ (r+i)) (p := fun i => r+i+1) (ρ := rung b r m E) later (fun i hi => by
    obtain ⟨v,h⟩ := mid i hi
    obtain ⟨x,hx,u,v,e⟩ := W.item h
    exact ⟨x,u,v,hx,by rw [e,form]⟩) D rfl hA hB ht hd ho (fun i hi => List.all_eq_true.mp ok i (List.mem_range.mpr hi)) h₀' m le_rfl
  refine ⟨w,fun r' hr s hs => ⟨(hw r' hr s hs).1,fun T h1 h2 => (hw r' hr s hs).2 hm T ?_ ?_⟩⟩
  · unfold rung; rw [ite_eq_left (show m-1 < m by omega)]; omega
  · unfold rung; rw [ite_eq_right (lt_irrefl _)]; exact h2

/-! ## Warp 8 -/

theorem square {dst l rr r : Nat} {acc : Bool} : (Slice.op ⟨.square,dst,l,rr,acc⟩).dRow r = 32*(r/16)+r%16 := by rw [Slice.dRow]; rfl

/-- The numbers that the loader left in a stage of the keys or of the queries. -/
def Rows (σ : Scene H) (c : Fin k.nctas) (z : Zone) (N : Nat) (K : Mat) : Prop := ∀ r < 64, ∀ l < 128, σ.Kept (bytes c 2 (z.start N + entry r l)) (10000*N+5000) (K r l)

/-- As `quiet`, for the chunks of the parity `e`: warps 0 to 3 and 8 take two at a time, from an even one on. -/
def quietOf (e : Nat) (z : Zone) (R : (Nat × Nat) × Nat × Nat) (ρ ρ' : Nat) : Bool := roles.all fun r => (usesOf r z).all fun x =>
  !x.2.2.write || Nat.blt (rank z r x.2.1.pos) ρ || Nat.ble ρ' (rank z r x.2.1.pos) || apartB z x.2.2.room R || decide (r = .first) && !Nat.beq (x.2.2.j%2) e

theorem Kept.stillOf (hσ : σ.lines = scriptOf) {fp : List Loc} {v : Nat} {z : Zone} {c : Fin k.nctas} {N ρ ρ' : Nat} {R : (Nat × Nat) × Nat × Nat} (K : σ.Kept fp (10000*N+ρ) v) (lies : Lies z c N R fp)
    (q : quietOf (N%2) z R ρ ρ' = true) (le : ρ' ≤ 10000) {T : Nat} (h1 : 10000*N+ρ ≤ T) (h2 : T ≤ 10000*N+ρ') : σ.Kept fp T v := by
  refine ⟨K.1,fun i l hi => (K.2 i l hi).stay h1 fun {y S} hy hw g1 g2 => ?_⟩
  obtain ⟨r,o,hl,hq,hr,ho⟩ := lies l (List.mem_of_getElem? hi)
  obtain ⟨t,i,n,B,b,u,r',o',U,p,hc,ha,rfl,lt,W,e',ho',hr'⟩ := hy.stands hσ
  obtain ⟨rfl,rfl,m,rfl,row⟩ := Zone.loc_same hr ho hr' ho' (hl.symm.trans e')
  have N' : n+u.j = N := by omega
  have wr : u.write = true := by
    obtain ⟨_,_,_,_,-,T,N⟩ := U.spot
    exact N.2.2.2.1 (T.writes.mp hw)
  have := List.all_eq_true.mp (List.all_eq_true.mp q _ (mem_roles (role (wp t)))) _ (mem_usesOf p.mem hc U.use)
  unfold Within at W hq
  simp only [apartB,wr,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq] at this
  rcases this with ((h | h) | (⟨h3,h | h⟩ | h) | h) | ⟨h,h'⟩
  · omega
  · omega
  · have := row h3; omega
  · have := row h3; omega
  · omega
  · omega
  · have even : n%2 = 0 := by
      cases p <;> first | (rename_i r0 _ _; exact absurd (r0.symm.trans h) (by decide)) | (rename_i r0 _; exact absurd (r0.symm.trans h) (by decide)) | (have := prior_even k t.1 i; omega)
    rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at h'
    omega

/-- What the checks of the four products of warp 8 are. -/
def squareOk (zA : Zone) (r j b E E' : Nat) : Bool :=
  let how := some (AsyncOp.mma (256+64*j) (64,64))
  only .first (r-1) (r+9) (r+1) 8 && ((List.range 8).all fun i => filled_ .first zA how (r+i+1) j && filled_ .first .key how (r+i+1) j) &&
  ((List.range 8).all fun i => spots .first .kk how (Slice.box .square 0) (r+i+1) (r+i+1) j (rung b r 8 E i) (rung b r 8 E i) && quiet .kk (Slice.box .square 0) (rung b r 8 E i) (rung b r 8 E i) &&
      quiet .kk (Slice.box .square 0) (rung b r 8 E i+1) (rung b r 8 E (i+1)) && Nat.blt (rung b r 8 E i) (rung b r 8 E (i+1)) && Nat.ble (rung b r 8 E (i+1)) 10000) &&
  quietOf j .kk (Slice.box .square 0) E E' && Nat.ble E' 10000 && Nat.blt (b+r+8) E && Nat.ble E E' && Nat.beq zA.size 16384

theorem Walked.squares {at_ : Nat → Nat} (W : σ.Walked t i n First.pair at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .first) (even : n%2 = 0) (hj : j < 2) {op : Contraction} {zA : Zone} {r b E E' : Nat} (r2 : 2 ≤ r)
    (dep : op.depth = 4) (form : ∀ i, op.piece i ((n+j) % 4) = ⟨.square,256+64*j,zA.start (n+j) + Contraction.offset i,Zone.key.start (n+j) + Contraction.offset i,i != 0⟩)
    (mid : ∀ a < 8, ∃ v, First.pair[r+a]? = some ⟨v,.product op.depth j (op.piece a)⟩) {s₀ s₁ : Step} {o₀ o₁ : MbOp}
    (h₀ : First.pair[r-2]? = some s₀) (h₁ : First.pair[r+8]? = some s₁) (t₀ : s₀.act.tick i n = some o₀) (t₁ : s₁.act.tick i n = some o₁)
    (ok : squareOk zA r j b E E' = true) {Q K : Mat} (hQ : σ.Rows t.1 zA (n+j) Q) (hK : σ.Rows t.1 .key (n+j) K) :
    ∃ P : Mat, ∀ r < 64, ∀ s < 64, Product .tc 16 8 (Q r) (K s) 0 (P r s) ∧ σ.Kept [.cell t.1 (32*(r/16)+r%16) (256+64*j+s)] (10000*(n+j)+E') (P r s) := by
  unfold squareOk at ok
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩ := ok
  have c2 : ∀ i < 8, _ := fun i hi => by have := List.all_eq_true.mp c2 i (List.mem_range.mpr hi); rwa [Bool.and_eq_true] at this
  have hd : Zone.kk.start (n+j) + 0 = 256+64*j := by change 256+64*((n+j)%2) + 0 = _; omega
  obtain ⟨P,h⟩ := W.leaves hσ flow hr (op := op) (j := j) (r := r) (m := 8) (b := b) (E := E) (acc := fun i => i != 0) (l := fun i => zA.start (n+j) + Contraction.offset i) (rr := fun i => Zone.key.start (n+j) + Contraction.offset i)
    (fun _ => rfl) (by rw [dep]; exact form) mid h₀ h₁ t₀ t₁ (by omega) le_rfl (by rw [show r-2+1 = r-1 by omega]; exact c1) (α := Q) (β := K)
    (fun i hi a D => upright (z := zA) (m := 8) (j := j) hσ flow D hr (c2 i hi).1 rfl (by rw [c8]; omega) hi hQ)
    (fun i hi a D => upright (z := .key) (m := 8) (j := j) hσ flow D hr (c2 i hi).2 rfl (by change 8192*(i/4)+8192 ≤ 16384; omega) hi hK)
    (z := .kk) (o := 0) rfl hd (by decide) c3 (z₀ := fun _ _ => 0) (by exact rfl) (by decide)
  refine ⟨P,fun r' hr' s hs => ⟨(h r' hr' s hs).1,?_⟩⟩
  have K := (h r' hr' s hs).2 (10000*(n+j)+E) (by omega) le_rfl
  rw [square] at K
  refine K.stillOf (z := .kk) hσ (c := t.1) (R := Slice.box .square 0) (fun l hl => ?_) (by rw [show (n+j)%2 = j by omega]; exact c4) c5 (by omega) le_rfl
  obtain rfl := List.mem_singleton.mp hl
  have hs : s < 64 := hs
  have hr' : r' < 64 := hr'
  exact ⟨_,s,by unfold Zone.loc; rw [← hd,Nat.add_zero]; rfl,⟨⟨Nat.zero_le _,by change _ < 16; omega⟩,Nat.zero_le _,by change s < 0+64; omega⟩,by omega,hs⟩

set_option maxRecDepth 4096 in
/-- **The dot products of a chunk's keys**, and those of its queries with them, lie in the chunk's slot in turn. -/
theorem Walked.pairs {at_ : Nat → Nat} (W : σ.Walked t i n First.pair at_) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hr : role (wp t) = .first) (even : n%2 = 0) (hj : j < 2) {K Q : Mat}
    (hK : σ.Rows t.1 .key (n+j) K) (hQ : σ.Rows t.1 .query (n+j) Q) :
    (∃ P : Mat, ∀ r < 64, ∀ s < 64, Product .tc 16 8 (K r) (K s) 0 (P r s) ∧ σ.Kept [.cell t.1 (32*(r/16)+r%16) (256+64*j+s)] (10000*(n+j)+100) (P r s)) ∧
    ∃ P : Mat, ∀ r < 64, ∀ s < 64, Product .tc 16 8 (Q r) (K s) 0 (P r s) ∧ σ.Kept [.cell t.1 (32*(r/16)+r%16) (256+64*j+s)] (10000*(n+j)+300) (P r s) := by
  have q0 : Zone.query.start (n+j) = 1024+16384*j := by change 1024+16384*((n+j)%2) = _; omega
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact ⟨W.squares hσ flow hr even hj (op := .kk) (r := 3) (b := 0) (E := 16) (by decide) rfl (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) rfl rfl rfl rfl (by decide +kernel) hK hK,
      W.squares hσ flow hr even hj (op := .qk) (r := 27) (b := 200) (E := 240) (by decide) rfl (fun _ => by rw [q0]; rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) rfl rfl rfl rfl (by decide +kernel) hQ hK⟩
  · exact ⟨W.squares hσ flow hr even hj (op := .kkNext) (r := 15) (b := 0) (E := 100) (by decide) rfl (fun _ => rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) rfl rfl rfl rfl (by decide +kernel) hK hK,
      W.squares hσ flow hr even hj (op := .qkNext) (r := 39) (b := 200) (E := 300) (by decide) rfl (fun _ => by rw [q0]; rfl) (fun a ha => by interval_cases a <;> exact ⟨_,rfl⟩) rfl rfl rfl rfl (by decide +kernel) hQ hK⟩

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Walked.leaves
#print axioms Lachesis.GatedDelta.Scene.Walked.pairs
