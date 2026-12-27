import Kernels.GatedDelta.NumKept
import Kernels.GatedDelta.NumTrace
import Kernels.GatedDelta.NumMeet

/-! # What the loads of a body give and its stores leave

The items of a stretch of a path, with the registers `G` that it leaves. A load's registers are what was kept, and what
a store took from its registers is kept. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {a n p₀ p₁ j ρ ρ' v T pc q : Nat} {how : Option AsyncOp}
  {z : Zone} {R : (Nat × Nat) × Nat × Nat} {rl : Role} {G F : Nat → Nat} {x : Tree.Item} {o : Op}

/-- The number of a load is the one read. -/
theorem loaded_num {w v : Nat} (h : v < 2^(8*w)) (n : Nat) : (Val.num v).loaded w n = v := Nat.mod_eq_of_lt h

private theorem sub : ∀ ds vs : List Nat, List.Sublist ((ds.zip vs).map Prod.fst) ds
  | [], _ => by simp
  | _::_, [] => by simp
  | d::ds, v::vs => by simpa using sub ds vs

theorem over_zip {F : Nat → Nat} {ds vs : List Nat} (nd : ds.Nodup) {j v : Nat} (hj : j < ds.length) (hv : vs[j]? = some v) : over F (ds.zip vs) (ds.getD j 0) = v := by
  have mem : (ds.getD j 0,v) ∈ (ds.zip vs).reverse := by
    rw [List.mem_reverse]
    exact List.mem_of_getElem? (i := j) (List.getElem?_zip_eq_some.mpr ⟨by simp [List.getD_eq_getElem?_getD,hj],hv⟩)
  have keys_ : (keys (ds.zip vs).reverse).Nodup := by
    unfold keys
    rw [List.map_reverse,List.nodup_reverse]
    exact nd.sublist (sub ds vs)
  unfold over
  rw [Inverse.lookup_nodup keys_ mem]; rfl

theorem over_zipIdx {F xs : Nat → Nat} {ds : List Nat} (nd : ds.Nodup) {j : Nat} (hj : j < ds.length) : over F (ds.zipIdx.map fun r => (r.1,xs r.2)) (ds.getD j 0) = xs j := by
  have e : (ds.zipIdx.map fun r => (r.1,xs r.2)) = ds.zip ((List.range ds.length).map xs) := by
    rw [List.zipIdx_eq_zip_range',List.range_eq_range']
    rw [List.zip_map_right]
    rfl
  rw [e]
  exact over_zip nd hj (by simp [hj])

namespace Scene

/-- The item `a` does the operation `o` of the line `pc`, on the registers `G` and into them. -/
structure Does (σ : Scene H) (t : Thread k) (a pc : Nat) (o : Op) (G : Nat → Nat) (x : Tree.Item) : Prop where
  tag : (σ.tags t)[a]? = some (some x)
  act : x.act = o.action (env k d t) t pc G
  eff : (o.action (env k d t) t pc G).effect x.m x.told x.pick x.recd
  good : x.Good
  outs : ∃ F, (∀ r ∈ o.reads, F r = G r) ∧ ∀ r ∈ o.outs, o.next (env k d t) F x.told x.pick r = G r

/-- The item wrote `v` to the places `fp`. -/
def Wrote (σ : Scene H) (t : Thread k) (a : Nat) (how : Option AsyncOp) (fp : List Loc) (v : Nat) : Prop := v < 2^span H fp ∧ ∃ e, σ.Did e t a how fp ∧ H.X.Writes e ∧ H.X.wv e = .num v
/-- The item read the places `fp`, and what it found there satisfies `P`. -/
def Took (σ : Scene H) (t : Thread k) (a : Nat) (how : Option AsyncOp) (fp : List Loc) (P : Nat → Prop) : Prop := fp ≠ [] ∧ ∃ e, σ.Did e t a how fp ∧ H.X.Reads e ∧ ∀ v < 2^span H fp, H.X.rv e = .num v → P v

theorem Took.kept {fp : List Loc} {P : Nat → Prop} (S : σ.Took t a how fp P) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (W : σ.During t a n p₀ p₁) (hr : role (wp t) = rl)
    (ok : spots rl z how R p₀ p₁ j ρ ρ' = true) (lies : Lies z t.1 (n+j) R fp) (q : quiet z R ρ ρ' = true) (le : ρ' ≤ 10000) (K : σ.Kept fp (10000*(n+j)+ρ) v) : P v := by
  obtain ⟨ne,e,D,r,h⟩ := S
  exact h v K.1 (K.read hσ flow D r W hr ok lies ne q le)

theorem Wrote.kept {fp : List Loc} (S : σ.Wrote t a how fp v) (hσ : σ.lines = scriptOf) (W : σ.During t a n p₀ p₁) (hr : role (wp t) = rl)
    (ok : spots rl z how R p₀ p₁ j ρ ρ = true) (lies : Lies z t.1 (n+j) R fp) (q : quiet z R (ρ+1) ρ' = true) (le : ρ' ≤ 10000)
    (h1 : 10000*(n+j)+ρ < T) (h2 : T ≤ 10000*(n+j)+ρ') : σ.Kept fp T v := by
  obtain ⟨lt,e,D,w,h⟩ := S
  exact Kept.write hσ D w h lt W hr ok lies q le h1 h2

theorem span_sm {c : Fin k.nctas} {w b : Nat} : span H ((List.range w).map fun y => sm c (b + y)) = 8*w := by
  rw [span_eq (b := 8) (fun l hl => by obtain ⟨y,-,rfl⟩ := List.mem_map.mp hl; rw [(space_sm H _ _).1]; rfl),List.length_map,List.length_range]

/-- An own load, by its access and the register. -/
theorem took_own {p j : Nat} {fp : List Loc} {w : Nat} (hx : (σ.tags t)[a]? = some (some x)) (ne : fp ≠ []) (h : (x.recd.own[p]?).bind (·[j]?) = some (.acc ⟨fp,.read .weak .ret (x.told.own w)⟩)) {P : Nat → Prop}
    (hP : ∀ v < 2^span H fp, x.told.own w = .num v → P v) : σ.Took t a none fp P := by
  obtain ⟨e',he,τ,hQ⟩ := σ.own_access hx h (.inr rfl)
  refine ⟨ne,e',⟨_,τ,hQ⟩,by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads],fun v lt hv => hP v lt ?_⟩
  rw [← hv]; simp [Exec.rv,Exec.acc?,he]

theorem wrote_own {p j : Nat} {fp : List Loc} {v : Nat} (hx : (σ.tags t)[a]? = some (some x)) (h : (x.recd.own[p]?).bind (·[j]?) = some (.acc ⟨fp,.write .weak v⟩)) (lt : v < 2^span H fp) : σ.Wrote t a none fp v := by
  obtain ⟨e',he,τ,hQ⟩ := σ.own_access hx h (.inl rfl)
  exact ⟨lt,e',⟨_,τ,hQ⟩,by unfold Exec.Writes; rw [he]; simp [Exec.acc?,he,Op.writes],by unfold Exec.wv; rw [he]; simp [Exec.acc?,he]⟩

theorem Does.ld {w b : Nat} {ds : List Nat} (S : σ.Does t a pc (.ld w b ds) G x) (nd : ds.Nodup) (hw : 0 < w) {i : Nat} (hi : i < ds.length) :
    σ.Took t a none ((List.range w).map fun y => sm t.1 (b + i*w + y)) (G (ds.getD i 0) = ·) := by
  obtain ⟨F,-,hF⟩ := S.outs
  have e : x.recd = _ := S.eff
  refine took_own S.tag (p := 0) (j := i) (w := i) (by simp; omega) (by rw [e]; simp [cells,List.getElem?_zipIdx,hi]) fun v lt hv => ?_
  rw [span_sm] at lt
  rw [← hF (ds.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  refine (over_zipIdx nd hi).trans ?_
  unfold values
  rw [hv,loaded_num lt]

theorem Does.st {w b : Nat} {ds : List Nat} (S : σ.Does t a pc (.st w b ds) G x) {i : Nat} (hi : i < ds.length) :
    σ.Wrote t a none ((List.range w).map fun y => sm t.1 (b + i*w + y)) (G (ds.getD i 0) % 2^(8*w)) := by
  have e : x.recd = _ := S.eff
  exact wrote_own S.tag (p := 0) (j := i) (by rw [e]; simp [cells,hi,List.getD_eq_getElem?_getD]) (by rw [span_sm]; exact Nat.mod_lt _ (Nat.two_pow_pos _))

/-- A load from given places. -/
theorem Does.gld {w : Nat} {ls : List (List Loc)} {ds : List Nat} (S : σ.Does t a pc (.gld w ls ds) G x) (nd : ds.Nodup) {i : Nat} (hi : i < ds.length) {fp : List Loc} (hl : ls[i]? = some fp) (ne : fp ≠ []) (hs : span H fp = 8*w) :
    σ.Took t a none fp (G (ds.getD i 0) = ·) := by
  obtain ⟨F,-,hF⟩ := S.outs
  have e : x.recd = _ := S.eff
  refine took_own S.tag (p := 0) (j := i) (w := i) ne (by rw [e]; simp [List.getElem?_zipIdx,hl]) fun v lt hv => ?_
  rw [hs] at lt
  rw [← hF (ds.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  refine (over_zipIdx nd hi).trans ?_
  unfold values
  rw [hv,loaded_num lt]

theorem Does.gst {w : Nat} {ls : List (List Loc)} {ds : List Nat} (S : σ.Does t a pc (.gst w ls ds) G x) {i : Nat} (hi : i < ds.length) {fp : List Loc} (hl : ls[i]? = some fp) (hs : span H fp = 8*w) :
    σ.Wrote t a none fp (G (ds.getD i 0) % 2^(8*w)) := by
  have e : x.recd = _ := S.eff
  exact wrote_own S.tag (p := 0) (j := i) (by rw [e]; simp [hl,hi,List.getD_eq_getElem?_getD,List.getElem?_zip_eq_some]) (by rw [hs]; exact Nat.mod_lt _ (Nat.two_pow_pos _))

theorem span_cell {c : Fin k.nctas} {r o : Nat} : span H [.cell c r o] = 32 := by
  unfold span
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,H.graph.space]; rfl

theorem started {a' : Nat} {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)} {check : Told → Pick → Prop} {m : Nat} {u : Told} {p : Pick} {r : Rec}
    (e : (Tree.transfer t pc a' op accesses check).effect m u p r) (g : r.fails = false) : r = ⟨[.issue op] :: Tree.met t m pc a' false u,[accesses u]⟩ := by
  have e : r = ⟨[.issue op] :: (Tree.meetRecord t m pc a' false (ArgOk a' u.ins) [] true u).own,[accesses u]⟩ := e
  subst e
  have g : (Tree.meetRecord t m pc a' false (ArgOk a' u.ins) [] true u).fails = false := by simpa [StepOut.fails] using g
  rw [(meetRecord_good g).2,List.append_nil]

theorem Does.tcLd {sh : TcShape} {half row col : Nat} {ds : List Nat} (S : σ.Does t a pc (.tcLd sh half row col ds) G x) (nd : ds.Nodup) {i : Nat} (hi : i < ds.length) :
    σ.Took t a (some .tcLd) [tcCell t sh half row col i] (G (ds.getD i 0) = ·) := by
  obtain ⟨F,-,hF⟩ := S.outs
  have e := started S.eff S.good.1
  obtain ⟨e',s,c,he,-,-,hv,-,τ,hQ⟩ := σ.unit_access S.tag (u := 0) (j := i) (op := .tcLd) (A := ⟨[tcCell t sh half row col i],.read .weak (.feed .tmem) (x.told.unit 0 i)⟩) (by
    rw [e]; simp [List.getElem?_zipIdx,tcSpan,hi]) (by rw [e]; rfl) (by rw [e]; exact le_rfl) (.inr (by simp [Lachesis.Op.reads,Lachesis.Op.rv?]))
  have acc : H.X.acc? e' = some ⟨.unit,c.op⟩ := by simp [Exec.acc?,he]
  have rd : H.X.Reads e' := by unfold Exec.Reads; rw [acc]; simpa using (show c.op.reads = true by change c.op.rv?.isSome = true; rw [hv]; rfl)
  have rv' : H.X.rv e' = x.told.unit 0 i := by unfold Exec.rv; rw [acc,Option.bind_some,hv]; rfl
  refine ⟨by simp,e',⟨_,τ,hQ⟩,rd,fun v lt hv => ?_⟩
  rw [show tcCell t sh half row col i = .cell t.1 _ _ from rfl,span_cell] at lt
  rw [← hF (ds.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  refine (over_zip nd hi (v := (x.told.unit 0 i).loaded 4 (x.pick.num i)) (by simp [tcValues,hi])).trans ?_
  rw [← rv',hv,loaded_num lt]

theorem Does.tcSt {sh : TcShape} {half row col : Nat} {ds : List Nat} (S : σ.Does t a pc (.tcSt sh half row col ds) G x) {i : Nat} (hi : i < ds.length) :
    σ.Wrote t a (some .tcSt) [tcCell t sh half row col i] (G (ds.getD i 0) % 2^32) := by
  have e := started S.eff S.good.1
  have un (xs : List Nat) : xs.flatMap (tcUnpack false) = xs.map (· % 2^32) := by
    exact List.map_eq_flatMap.symm
  obtain ⟨e',s,c,he,-,ho,-,hw,τ,hQ⟩ := σ.unit_access S.tag (u := 0) (j := i) (op := .tcSt) (A := ⟨[tcCell t sh half row col i],.write .weak (G (ds.getD i 0) % 2^32)⟩) (by
    rw [e]; simp [un,tcSpan,hi,List.getD_eq_getElem?_getD]) (by rw [e]; rfl) (by rw [e]; exact le_rfl) (.inl rfl)
  have ho := ho _ rfl
  have acc : H.X.acc? e' = some ⟨.unit,c.op⟩ := by simp [Exec.acc?,he]
  exact ⟨by rw [show tcCell t sh half row col i = .cell t.1 _ _ from rfl,span_cell]; exact Nat.mod_lt _ (by decide),e',⟨_,τ,hQ⟩,by unfold Exec.Writes; rw [he,acc]; simp [ho,Op.writes],by unfold Exec.wv; rw [he,acc,ho]⟩

end Scene
end Lachesis.GatedDelta
