import Kernels.GatedDelta.NumOps

/-! # What the lanes of a warp give each other, and what a matrix moves -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {a a' n p₀ p₁ j ρ ρ' v T pc pc' : Nat} {z : Zone} {R : (Nat × Nat) × Nat × Nat}
  {rl : Role} {G G' : Nat → Nat} {x y : Tree.Item} {o o' : Op}

/-- What a lane offers the warp at the operation, if it is one for that. -/
def Op.offers (G : Nat → Nat) : Op → Option Nat
  | .ldm _ o _ | .stm _ o _ => some (adr o)
  | .dot _ _ ab _ => some (syncOffer (ab.map G))
  | .shfl _ r _ _ => some (G r % 2^32)
  | _ => none

namespace Scene

theorem Does.sent (D : σ.Does t a pc o G x) {arg : Nat} (h : o.offers G = some arg) : (x.recd.own[0]?).bind (·[0]?) = some (.meet (.meet t.1 (wp t) full x.m) ⟨pc,arg⟩ x.told.ins) := by
  have e := D.eff
  cases o <;> simp only [Op.offers,reduceCtorEq,Option.some.injEq] at h <;> subst h <;>
    exact (congrArg (fun r : Rec => (r.own[0]?).bind (·[0]?)) e).trans (Tree.meetRecord_offer ..)

/-- **A lane is told what the other offered** at the same count of meetings. -/
theorem Does.hears (D : σ.Does t a pc o G x) (D' : σ.Does t' a' pc' o' G' y) (hc : t'.1 = t.1) (hw : wp t' = wp t) (hm : y.m = x.m) {arg arg' : Nat} (h : o.offers G = some arg) (h' : o'.offers G' = some arg') :
    x.told.ins ⟨ln t',Nat.mod_lt _ (by decide)⟩ = some ⟨pc',arg'⟩ := by
  have own {t : Thread k} {a pc arg : Nat} {o : Op} {G : Nat → Nat} {x : Tree.Item} (D : σ.Does t a pc o G x) (h : o.offers G = some arg) :
      ownAt H.runs t a 0 0 = some (.meet (.meet t.1 (wp t) full x.m) ⟨pc,arg⟩ x.told.ins) := by rw [ownAt,σ.item D.tag]; exact D.sent h
  refine (H.issued.2.1 _ _ _ _ _ _ _ (own D h) _ _).mpr ⟨t',a',0,0,y.told.ins,?_,rfl⟩
  rw [← hc,← hw,← hm]; exact own D' h'

/-- The places of an element that a lane moves, the row's lane having named `A`. -/
def half (c : Fin k.nctas) (A : Nat → Nat) (l : Fin 32) (tr : Bool) (i h : Nat) : List Loc :=
  (List.range 2).map fun b => sm c (A (matrixCoord l 2 tr i h).1 + (matrixCoord l 2 tr i h).2 + b)

theorem rows_at {l : Fin 32} {tr : Bool} : ∀ {z i h : Nat}, i < z → h < 2 → (Own.rows l tr z)[2*i+h]? = some (matrixCoord l 2 tr i h) := by
  intro z i h hi hh
  have len : ∀ z, (Own.rows l tr z).length = 2*z := fun z => by
    unfold Own.rows
    induction z with
    | zero => rfl
    | succ z ih => rw [List.range_succ (n := z),List.flatMap_append,List.length_append,ih]; simp; omega
  induction z with
  | zero => omega
  | succ z ih =>
    have e : Own.rows l tr (z+1) = Own.rows l tr z ++ (List.range 2).map fun h => matrixCoord l 2 tr z h := by unfold Own.rows; rw [List.range_succ (n := z),List.flatMap_append]; simp
    rw [e]
    by_cases lt : i < z
    · rw [List.getElem?_append_left (by rw [len]; omega)]; exact ih lt
    · obtain rfl : i = z := by omega
      rw [List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]; simp [hh]

theorem half_span {c : Fin k.nctas} {A : Nat → Nat} {l : Fin 32} {tr : Bool} {i h : Nat} : span H (half c A l tr i h) = 16 := by
  rw [span_eq (b := 8) (fun l hl => by obtain ⟨y,-,rfl⟩ := List.mem_map.mp hl; rw [(space_sm H _ _).1]; rfl)]; rfl

private theorem moved (h : Setup k d) {access : Told → List (List Loc) → List (Ev Loc)} {check : Told → Pick → Prop} {arg z m : Nat} {tr : Bool} {u : Told} {p : Pick} {r : Rec} {A : Nat → Nat} (fit : ∀ q < 32, A q % 16 = 0 ∧ A q + 16 ≤ smBytes)
    (hear : ∀ q o, u.ins q = some o → o.arg = adr (A q)) (e : (Tree.matrix (env k d t) t pc arg tr z access check).effect m u p r) (g : r.fails = false) :
    r = ⟨Tree.met t m pc arg false u ++ [access u ((Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr z).map fun r => (List.range 2).map fun b => sm t.1 (A r.1 + r.2 + b))],[]⟩ := by
  have e : r = Tree.meetRecord t m pc arg false ((env k d t).matrixOk z u.ins) (((env k d t).matrixCells 2 tr z u.ins).map (access u)).toList ((env k d t).matrixCells 2 tr z u.ins).isSome u := e
  rw [e] at g
  obtain ⟨some_,good⟩ := meetRecord_good g
  obtain ⟨ls,hl⟩ := Option.isSome_iff_exists.mp some_
  rw [e,good,hl,Tree.Spells.cells_known h fit hear hl]
  rfl

theorem Does.ldm {tr : Bool} {b : Nat} {ds : List Nat} (S : σ.Does t a pc (.ldm tr b ds) G x) (nd : ds.Nodup) {A : Nat → Nat} (fit : ∀ q < 32, A q % 16 = 0 ∧ A q + 16 ≤ smBytes)
    (hear : ∀ q o, x.told.ins q = some o → o.arg = adr (A q)) {i h : Nat} (hi : i < ds.length) (hh : h < 2) :
    σ.Took t a none (half t.1 A ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr i h) (bits (G (ds.getD i 0)) (16*h) 16 = ·) := by
  obtain ⟨F,-,hF⟩ := S.outs
  have e := moved H.setup fit hear S.eff S.good.1
  refine took_own S.tag (p := 2) (j := 2*i+h) (w := 2+(2*i+h)) (by simp [half]) (by rw [e]; simp [Tree.met,List.getElem?_zipIdx,rows_at hi hh,half]) fun v lt hv => ?_
  rw [half_span] at lt
  rw [← hF (ds.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  refine (congrArg (bits · (16*h) 16) (over_zipIdx nd hi)).trans ?_
  unfold matrixWord
  dsimp only
  have g : (x.told.own (2+(2*i+h))).loaded 2 (x.pick.num (2*i+h)) = v := by rw [hv]; exact loaded_num (w := 2) lt _
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · rw [Nat.add_zero] at g
    rw [← g]; unfold cat bits; omega
  · rw [← g]; unfold cat bits; omega

theorem Does.stm {tr : Bool} {b : Nat} {ds : List Nat} (S : σ.Does t a pc (.stm tr b ds) G x) {A : Nat → Nat} (fit : ∀ q < 32, A q % 16 = 0 ∧ A q + 16 ≤ smBytes)
    (hear : ∀ q o, x.told.ins q = some o → o.arg = adr (A q)) {i h : Nat} (hi : i < ds.length) (hh : h < 2) :
    σ.Wrote t a none (half t.1 A ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr i h) (bits (G (ds.getD i 0)) (16*h) 16) := by
  have e := moved H.setup fit hear S.eff S.good.1
  have two : ∀ (l : List Nat) (i : Nat), i < l.length → (l.flatMap fun w => (List.range 2).map fun h => bits w (16*h) 16)[2*i+h]? = some (bits (l.getD i 0) (16*h) 16) := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons w l ih =>
      intro i hi
      rw [List.flatMap_cons]
      cases i with
      | zero => rw [List.getElem?_append_left (by simp; omega)]; simp [hh]
      | succ i =>
        rw [List.getElem?_append_right (by simp; omega),show 2*(i+1)+h-((List.range 2).map fun h => bits w (16*h) 16).length = 2*i+h by simp; omega]
        simpa using ih i (by simpa using hi)
  refine wrote_own S.tag (p := 2) (j := 2*i+h) ?_ (by rw [half_span]; exact Nat.mod_lt _ (by decide))
  have w := two (ds.map G) i (by simpa using hi)
  rw [show (ds.map G).getD i 0 = G (ds.getD i 0) by simp [List.getD_eq_getElem?_getD,hi]] at w
  rw [e]
  simp only [Tree.met,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map]
  rw [(List.getElem?_zip_eq_some (z := ( half t.1 A ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr i h,bits (G (ds.getD i 0)) (16*h) 16))).mpr ⟨by rw [List.getElem?_map,rows_at hi hh]; rfl,w⟩]
  rfl

/-- **An MMA of the warp** multiplies what its lanes hold. -/
theorem Does.dot {width : Nat} {ds ab cs : List Nat} (S : σ.Does t a pc (.dot width ds ab cs) G x) (nd : ds.Nodup) (hw : width = 8 ∨ width = 16) (la : ab.length = width/4 + width/8) (lc : cs.length = 4) (ld : ds.length = 4)
    {F : Nat → Nat → Nat} (hear : ∀ q : Fin 32, ∃ s, x.told.ins q = some ⟨s,syncOffer (ab.map (F q))⟩) {j : Nat} (hj : j < 4) :
    Product (.sync 16) width 1 (tileAt F (fun x => ab.getD (2*x + j/2) 0) (ln t/4)) (tileAt F (fun x => ab.getD (width/4 + x) 0) (2*(ln t%4) + j%2)) (bits (G (cs.getD j 0)) 0 32) (G (ds.getD j 0)) := by
  obtain ⟨F',same,hF⟩ := S.outs
  have e : x.recd = Tree.meetRecord t x.m pc _ false true [] (syncWords (env k d t) width (cs.map G) x.told x.pick).isSome x.told := S.eff
  have g := S.good.1
  rw [e] at g
  obtain ⟨ws,h⟩ := Option.isSome_iff_exists.mp (meetRecord_good g).1
  obtain ⟨w,h1,h2⟩ := mma_product hw la lc hear h hj
  suffices G (ds.getD j 0) = w by rw [this]; exact h2
  rw [← hF (ds.getD j 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)]
  refine over_zip nd (by omega) ?_
  have len : ws.length = 4 := by
    unfold syncWords at h
    obtain ⟨es,hes,rfl⟩ := Option.map_eq_some_iff.mp h
    unfold mmaSyncOuts at hes
    have len {α β : Type} (f : α → Option β) : ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ys.length = l.length := by
      intro l
      induction l with
      | nil => intro ys h; simp at h; simp [h]
      | cons a l ih =>
        intro ys h
        rw [List.mapM_cons] at h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl := Option.some.inj h
        simp [ih hz]
    simpa using len _ hes
  have lt : w < 2^32 := by
    obtain ⟨r,-,e1,h⟩ := h2
    rw [← e1]; exact (h 0 (by omega)).1
  rw [List.map_congr_left fun r hr => same r (List.mem_append_right _ hr),h]
  obtain ⟨a,b,c,d',rfl⟩ : ∃ a b c d, ws = [a,b,c,d] := by
    match ws, len with
    | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩
  have one (x : Nat) : cat 32 0 x = x % 2^32 := by unfold cat; omega
  rw [show syncRegs ((some [a,b,c,d']).getD []) = [cat 32 0 a,cat 32 0 b,cat 32 0 c,cat 32 0 d'] from rfl]
  simp only [one]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at h1 ⊢ <;> subst h1 <;> exact Nat.mod_eq_of_lt lt

/-- A shuffle gives what the lane asked holds. -/
theorem Does.shfl {q r y p : Nat} (S : σ.Does t a pc (.shfl q r y p) G x) (ne : y ≠ p) {v s : Nat} (hear : x.told.ins (Fin.ofNat 32 q) = some ⟨s,v⟩) : G y = v := by
  obtain ⟨F',same,hF⟩ := S.outs
  rw [← hF y (.head _)]
  have : over F' [(y,((x.told.ins (Fin.ofNat 32 q)).map Offer.arg).getD 0),(p,1)] y = v := by
    unfold over
    have : (y == p) = false := beq_false_of_ne ne
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.lookup_cons,this,beq_self_eq_true,hear]
    rfl
  exact this

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Does.stm
#print axioms Lachesis.GatedDelta.Scene.Does.dot
