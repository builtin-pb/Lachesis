import Kernels.Gemm.Tiles

/-! # The rules for tiles copied by the engine -/

namespace Lachesis.Gemm
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n pc m cl : Nat} {q : St} {b : Regs} {F : List Entry} {v j i mm : Nat} {le : Bool}

/-- The six maps, by their places. -/
theorem map_at (h : Setup k d) {p : Nat} {A : Arr} (hp : p = 128 ∧ A = .tokens ∨ p = 384 ∧ A = .weight ∨ p = 1664 ∧ A = .out) :
    (env k d t).tmap (place p) = some (A.map k) ∧ (A.map k).Ok ∧ ((env k d t).locate (.sp .global) (A.map k).align (A.map k).base).isSome ∧ A.Tiled := by
  have h1 : (place p, A.map k) ∈ k.maps := by rw [h.host.maps]; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [six, Arr.map, Arr.lines]
  obtain ⟨h2, -, h3⟩ := h.admits.maps _ h1
  refine ⟨?_, h2, by rw [h.global]; exact h3, by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Arr.Tiled]⟩
  change k.maps.lookup _ = _
  rw [h.host.maps]
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The unit of a tile's load into the block of rank `r`. -/
def loadUnit (k : KLaunch) (A : Arr) (X Y Z : Int) (c o c' o' : Nat) (v u : Val) : List (Access Loc Nat .unit) :=
  [⟨arrFp k A X Y Z, .read .weak (.feed .src) v⟩, ⟨smFp A c o (ins k A X Y Z), .copy 0⟩, .signal (mb c' o') (.mb 0 (-(8192 : Nat))) u] ++
    if (smFp A c o (outs k A X Y Z)) = [] then [] else [⟨smFp A c o (outs k A X Y Z), .write .weak 0⟩]

theorem load_ok (h : Setup k d) {A : Arr} (hA : A = .tokens ∨ A = .weight) {c o c' o' x y z : Nat} {v u : Val} (hx : x < 2 ^ 31) (hy : y < 2 ^ 32 ∧ y % 64 = 0) (hz : z < 2 ^ 31) :
    LoadUnit k d c o c' o' A x y z (loadUnit k A (toInt 32 x) (toInt 32 y) (toInt 32 z) c o c' o' v u) := by
  have ha : A.Tiled := hA.imp_right .inl
  have hne : A ≠ .out := by rcases hA with rfl | rfl <;> decide
  have hbox : A.box.1 = 128 ∧ A.elem = 1 := by rcases hA with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hlines : A.lines k < 2 ^ 31 := by have := h.host.rows; have := h.host.columns; rcases hA with rfl | rfl <;> simp only [Arr.lines] <;> omega
  have hz' : ((toInt 32 z : Int) = z) := toInt_small hz
  refine ⟨_, _, _, v, u, rfl, fun l hl => ?_, fun l => mem_smFp ha, fun l => smFp_apart ha, by simp [arrFp, smFp], fun q1 h1 q0 h0 => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
    obtain ⟨l, hl, hg⟩ := arr_get h ha (mem_ins.1 hw).2
    rw [hl]; exact hg hne
  · have e := from_eq (k := k) (z := z) (y := y) (x := x) (X := toInt 32 x) (Y := toInt 32 y) (q1 := q1) (q0 := q0) (e := 0) ha (by omega) (by omega) (by rw [toInt_small hx]; omega)
      (by unfold toInt; omega) (toInt_small hx)
    rw [← hz'] at e
    have hu : q1 * (A.box.1 * A.elem) + q0 * A.elem + 0 < 8192 := by rw [hbox.1, hbox.2]; omega
    rw [spot_swz]
    cases hat : A.at k x y z q1 q0 0 with
    | some l => rw [hat] at e; exact fp_at h ha hu e
    | none =>
      rw [hat] at e
      refine List.mem_map.2 ⟨_, mem_outs.2 ⟨hu, ?_⟩, rfl⟩
      cases hf : A.from_ k (toInt 32 x) (toInt 32 y) (toInt 32 z) (q1 * (A.box.1 * A.elem) + q0 * A.elem + 0) with
      | none => rfl
      | some g => obtain ⟨l, hl, -⟩ := arr_get h ha (by rw [hf]; rfl); rw [e] at hl; cases hl

/-- The step of a tile's load, for any environment: the kernel would unfold the thread's own. -/
theorem load_step {env : Env Reg Loc} {s : State} {dst src mb' xr yr zr : Src Reg} {cm : Option (Src Reg)} {D S B r1 r2 : Nat} {ws : List Nat} {u : Option Nat} {mp : Tmap} {ps : List (Option Nat × Nat)} {ls : Fp} {us : List (List (Access Loc Nat .unit))}
    (hD : s.val env dst = some D) (hS : s.val env src = some S) (hB : s.val env mb' = some B) (c0 : [[xr, yr, zr]].flatten.mapM (s.val env) = some ws) (m1 : env.tmap S = some mp) (hcp : env.copies s .cluster (.sp .global) D S (some mp) (.tile [[xr, yr, zr]]) = some ps)
    (hr1 : env.rank D = some r1) (hr2 : env.rank B = some r2) (hrt : route true r1 r2 = r2) (hfp : (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ls) (hcm : cm.mapM (s.val env) = some u) (told : Told) (pick : Pick)
    (hus : (env.dests .cluster u).zipIdx.mapM (fun p => ((ps.filter (·.1.isSome)).mapM fun q => (p.1.2 q.2).bind (env.locate p.1.1 1)).bind fun ld => ((ps.filter (·.1.isNone)).mapM fun q => (p.1.2 q.2).bind (env.locate p.1.1 1)).bind fun lf =>
      ((p.1.2 B).bind fun x => (env.rank x).bind fun a => (env.mapa x (route true a r2)).bind fun x => env.mbar p.1.1 x).bind fun l =>
        some ([(⟨ls, .read .weak (.feed .src) (told.unit p.2 1)⟩ : Access Loc Nat .unit), ⟨ld, .copy 0⟩, .signal l (.mb 0 (-ps.length)) (told.unit p.2 2)] ++ if lf = [] then [] else [⟨lf, .write .weak 0⟩])) = some us) (hne : us ≠ []) :
    Instr.step env s told pick (.cpBulk .cluster (.sp .global) dst src (.tile [[xr, yr, zr]]) (some mb') cm true) = some (⟨[us.map fun _ => .issue .bulkMb], us⟩, s.adv) := by
  have c1 : (guard (Win.sp Space.global = Win.sp Space.shared ∧ True → (env.locate (.sp .shared) 1 D).isNone = true) : Option Unit) = some () := ite_eq_left nofun
  have c2 : (guard ((!false) = true → ∀ m ∈ some B, ((env.rank m).bind fun r => some (route true r1 r)) = env.rank m) : Option Unit) = some () :=
    ite_eq_left fun _ m hm => by cases hm; rw [hr2, Option.bind_some, hrt]
  have none_ (l : List (Option Nat × Nat)) : l.filter (not ∘ fun x => x.1.isSome) = l.filter (·.1.isNone) := List.filter_congr fun x _ => by cases h : x.1 <;> simp [h]
  have emp (l : Fp) (x : List (Access Loc Nat .unit)) : (if l.isEmpty = true then [] else x) = if l = [] then [] else x := by cases l <;> rfl
  have he : env.dests .cluster u ≠ [] := fun e => hne (by rw [e] at hus; exact (Option.some.inj hus).symm)
  simp only [Instr.step, hD, hS, hB, c0, c1, c2, m1, hcp, hr1, hcm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.mapM_some, Option.map_eq_map, Option.map_some, List.partition_eq_filter_filter, filterMap_filter_isSome, hfp, none_,
    ite_true, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false, Option.isSome_none, Option.toList, List.map_nil, List.nil_append, emp, hr2]
  rw [show (env.dests .cluster u).zipIdx.mapM _ = some us from Eq.trans (congrArg (fun f => List.mapM f _) (funext fun p => ?_)) hus]
  · simp [guard, he]
  · refine congrArg _ (funext fun ld => congrArg _ (funext fun lf => ?_))
    cases p.1.2 B with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases env.rank x with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        cases env.mapa x (route true a r2) with
        | none => rfl
        | some x =>
          simp only [Option.bind_some]
          cases env.mbar p.1.1 x <;> rfl

/-- A tile of 128 numbers of 64 lines into the blocks of the ranks `ds`, each told to its pair's first block. The mask names the blocks; without one it is the block of the address. -/
theorem Go.load (h : Setup k d) {ds : List Nat} {o o' x y z x' y' z' p u : Nat} {A : Arr} {dst src mb' xr yr zr : Src Reg} {cm : Option (Src Reg)} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .cpBulk .cluster (.sp .global) dst src (.tile [[xr, yr, zr]]) (some mb') cm true)) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true)
    (hd : opd (win t) b dst = some (adr (mate (rk k t.1)) o)) (hs : opd (win t) b src = some (place p)) (hA : p = 128 ∧ A = .tokens ∨ p = 384 ∧ A = .weight) (hb : opd (win t) b mb' = some (adr (lead (rk k t.1)) o'))
    (hx : opd (win t) b xr = some x) (hy : opd (win t) b yr = some y) (hz : opd (win t) b zr = some z) (hxl : x < 2 ^ 31 ∧ x % 128 = 0) (hyl : y < 2 ^ 32 ∧ y % 64 = 0) (hzl : z < 2 ^ 31)
    (hcm : cm = none ∧ ds = [mate (rk k t.1)] ∨ ∃ e, cm = some e ∧ opd (win t) b e = some u ∧ u < 16 ∧ ds = (List.range 4).filter u.testBit ∧ ds ≠ [])
    (ho : o + 8192 ≤ smBytes ∧ (1024 + o) % 1024 = 0) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0) (ex : x' = x) (ey : y' = y) (ez : z' = z)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .load ds o o' A x' y' z', le⟩ :: F) := by
  subst ex ey ez
  have hrk := h.rk_lt t.1
  have hmt : mate (rk k t.1) < 4 := by unfold mate; split <;> omega
  have hld : lead (rk k t.1) < 4 := by unfold lead; omega
  obtain ⟨m1, m2, m3, ha⟩ := map_at (t := t) h (p := p) (A := A) (by rcases hA with h | h <;> simp [h])
  have hne : A ≠ .out := by rcases hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hturn : A.turn = 8 := by rcases hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have him : (A.map k).im2col = none := by rcases hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  obtain ⟨hps, hlen⟩ := tile_list h ha m2 (x := toInt 32 x') (y := toInt 32 y') (z := toInt 32 z') (sh := adr (mate (rk k t.1)) o) ⟨by rw [toInt_small hxl.1]; omega, fun _ => by rw [toInt_small hxl.1]; omega⟩
  -- one destination
  have unit {ad : Nat → Option Nat} {r r' : Nat} (hr : r < 4) (had : ∀ w < smBytes, ad (adr (mate (rk k t.1)) w) = some (adr r w)) (hr' : r' < 4 ∧ lead r' = lead r) :
      ((tileList k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (adr (mate (rk k t.1)) o)).filter (·.1.isSome)).mapM (fun p => (ad p.2).bind ((env k d t).locate .cluster 1)) = some (smFp A (bl k t.1 r) o (ins k A (toInt 32 x') (toInt 32 y') (toInt 32 z'))) ∧
      ((tileList k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (adr (mate (rk k t.1)) o)).filter (·.1.isNone)).mapM (fun p => (ad p.2).bind ((env k d t).locate .cluster 1)) = some (smFp A (bl k t.1 r) o (outs k A (toInt 32 x') (toInt 32 y') (toInt 32 z'))) ∧
      (env k d t).rank (adr r' o') = some r' ∧ (env k d t).mapa (adr r' o') (route true r' (lead (rk k t.1))) = some (adr (lead r) o') ∧ (env k d t).mbar .cluster (adr (lead r) o') = some (mb (bl k t.1 (lead r)) o') := by
    have g : ∀ w < smBytes, (ad (adr (mate (rk k t.1)) w)).bind ((env k d t).locate .cluster 1) = some (sm (bl k t.1 r) w) := fun w hw => by rw [had w hw, Option.bind_some, h.all t hr hw (Nat.mod_one _) (Nat.mod_one _)]
    refine ⟨by rw [tile_ins]; exact sm_fp h ha hr ⟨ho.1, by rw [hturn]; exact ho.2⟩ rfl g fun u hu => (mem_ins.1 hu).1, by rw [tile_outs]; exact sm_fp h ha hr ⟨ho.1, by rw [hturn]; exact ho.2⟩ rfl g fun u hu => (mem_outs.1 hu).1, h.rankOf t hr'.1 (by omega), ?_, eightB h (by unfold lead; omega) ho'.1 ho'.2⟩
    rw [show route true r' (lead (rk k t.1)) = lead r by rw [← hr'.2]; simp only [route, ite_true]; unfold lead; omega]
    exact h.mapaAdr t hr'.1 (by omega) (by unfold lead; omega)
  have key (s : State) (hs' : At s pc m cl q b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.cpBulk .cluster (.sp .global) dst src (.tile [[xr, yr, zr]]) (some mb') cm true) =
      some (⟨[ds.map fun _ => .issue .bulkMb], ds.zipIdx.map fun (r, i) => loadUnit k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (bl k t.1 r) o (bl k t.1 (lead r)) o' (told.unit i 1) (told.unit i 2)⟩, s.adv) := by
    have hrt : route true (mate (rk k t.1)) (lead (rk k t.1)) = lead (rk k t.1) := by simp only [route, ite_true]; unfold mate lead; split <;> omega
    have hr1 := h.rankOf t hmt (show o < smBytes by omega)
    have hr2 := h.rankOf t hld (show o' < smBytes by omega)
    have hloc : ((env k d t).locate .cluster 128 (adr (mate (rk k t.1)) o)).isSome := by rw [h.all t hmt (by omega) (by omega) (by decide)]; rfl
    have hfp := arr_fp (t := t) h ha (X := toInt 32 x') (Y := toInt 32 y') (Z := toInt 32 z') (sh := adr (mate (rk k t.1)) o)
    have hcp : (env k d t).copies s .cluster (.sp .global) (adr (mate (rk k t.1)) o) (place p) (some (A.map k)) (.tile [[xr, yr, zr]]) = some (tileList k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (adr (mate (rk k t.1)) o)) := by
      simp [Env.copies_tile, hs'.opd h hx, hs'.opd h hy, hs'.opd h hz, m3, him, hloc, hps]
    have c0 : [[xr, yr, zr]].flatten.mapM (s.val (env k d t)) = some [x', y', z'] := by simp [hs'.opd h hx, hs'.opd h hy, hs'.opd h hz]
    have go := fun u us hcm hus hne => load_step (cm := cm) (u := u) (us := us) (hs'.opd h hd) (hs'.opd h hs) (hs'.opd h hb) c0 m1 hcp hr1 hr2 hrt hfp hcm told pick hus hne
    rcases hcm with ⟨rfl, rfl⟩ | ⟨e, rfl, he, hu, rfl, hne'⟩
    · obtain ⟨u1, u2, u3, u4, u5⟩ := unit (ad := some) hmt (fun _ _ => rfl) (r' := lead (rk k t.1)) ⟨hld, by unfold mate lead; split <;> omega⟩
      refine go none [loadUnit k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (bl k t.1 (mate (rk k t.1))) o (bl k t.1 (lead (mate (rk k t.1)))) o' (told.unit 0 1) (told.unit 0 2)] rfl ?_ (List.cons_ne_nil _ _)
      rw [show ((env k d t).dests .cluster none).zipIdx = [((.cluster, some), 0)] from rfl, List.mapM_cons, List.mapM_nil, u1, Option.bind_some, u2, Option.bind_some, Option.bind_some, u3, Option.bind_some, u4, Option.bind_some, u5, Option.bind_some, hlen]
      rfl
    · refine (go (some u) (((List.range 4).filter u.testBit).zipIdx.map fun p => loadUnit k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (bl k t.1 p.1) o (bl k t.1 (lead p.1)) o' (told.unit p.2 1) (told.unit p.2 2)) (by simp [hs'.opd h he]) (dests_eq hu fun p hr => ?_) (by simpa using hne')).trans ?_
      · have had : ∀ ρ < 4, ∀ w < smBytes, ((guard ((env k d t).locate .cluster 1 (adr ρ w)).isSome : Option Unit).bind fun _ => (env k d t).mapa (adr ρ w) p.1) = some (adr p.1 w) := fun ρ hρ w hw => by
          rw [h.all t hρ hw (Nat.mod_one _) (Nat.mod_one _), show (guard ((some (sm (bl k t.1 ρ) w)).isSome = true) : Option Unit) = some () from rfl, Option.bind_some, h.mapaAdr t hρ hw hr]
        obtain ⟨u1, u2, u3, u4, u5⟩ := unit (ad := fun n => (guard ((env k d t).locate .cluster 1 n).isSome : Option Unit).bind fun _ => (env k d t).mapa n p.1) hr (had _ hmt) (r' := p.1) ⟨hr, rfl⟩
        simp only
        rw [u1, Option.bind_some, u2, Option.bind_some, had _ hld o' (by omega), Option.bind_some, u3, Option.bind_some, u4, Option.bind_some, u5, Option.bind_some, hlen]
        rfl
      · have e {β : Type} (x : Ev Loc) (f : Nat × Nat → β) (l : List Nat) : (l.zipIdx.map f).map (fun _ => x) = l.map fun _ => x := List.ext_getElem? fun j => by by_cases hj : j < l.length <;> simp [hj]
        rw [e]
  refine .entry h hp hc hi hm hl ⟨rfl, nofun⟩ (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) (fun s r z hs ⟨told, pick, hr⟩ => ?_) cont
  cases (key s hs told pick).symm.trans hr
  refine ⟨?_, rfl⟩
  have e : ([ds.map fun _ => .issue .bulkMb] : List (List (Ev Loc))) = [(ds.zipIdx.map fun (r, i) => loadUnit k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (bl k t.1 r) o (bl k t.1 (lead r)) o' (told.unit i 1) (told.unit i 2)).map fun _ => .issue .bulkMb] := by
    rw [List.map_map]
    refine congrArg (· :: []) (List.ext_getElem? fun j => ?_)
    by_cases hj : j < ds.length <;> simp [hj]
  rw [e]
  refine .load (by simp) fun i r hr => ⟨loadUnit k A (toInt 32 x') (toInt 32 y') (toInt 32 z') (bl k t.1 r) o (bl k t.1 (lead r)) o' (told.unit i 1) (told.unit i 2), by simp [hr], ?_⟩
  exact load_ok h (hA.imp And.right And.right) hxl.1 hyl hzl

/-- A quarter of the store buffers to the result. For a senseless square there may be no such copy. -/
theorem Go.store (h : Setup k d) {c x y z x' y' z' : Nat} {src mp xr yr zr : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .cpBulk (.sp .global) (.sp .shared) mp src (.tile [[xr, yr, zr]]) none none false)) (hi : i = pc) (hm : mm = m) (hV : 0 < v)
    (hd : opd (win t) b src = some (adr (rk k t.1) (bufAt c))) (hs : opd (win t) b mp = some (place 1664)) (hx : opd (win t) b xr = some x) (hy : opd (win t) b yr = some y) (hz : opd (win t) b zr = some z)
    (hxl : x < 2 ^ 32 ∧ x % 32 = 0) (hyl : y < 2 ^ 32 ∧ y % 128 = 0) (hzl : z < 2 ^ 31) (hr : Real k a (v - 1) → x < 2 ^ 31 ∧ y < 2 ^ 31) (hq : c < 4) (ex : x' = x) (ey : y' = y) (ez : z' = z)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .store c x' y' z', false⟩ :: F) := by
  subst ex ey ez
  have hrk := h.rk_lt t.1
  obtain ⟨m1, m2, m3, ha⟩ := map_at (t := t) h (p := 1664) (A := .out) (.inr (.inr ⟨rfl, rfl⟩))
  have hN := h.host.columns.2.2
  have hbuf : (1024 + bufAt c) % (128 * Arr.out.turn) = 0 ∧ bufAt c + 8192 ≤ smBytes := by change (1024 + bufAt c) % 512 = 0 ∧ _; unfold bufAt smBytes; omega
  by_cases hs0 : x' < 2 ^ 31 ∧ y' < 2 ^ 31
  · obtain ⟨hps, -⟩ := tile_list h ha m2 (x := toInt 32 x') (y := toInt 32 y') (z := toInt 32 z') (sh := adr (rk k t.1) (bufAt c)) ⟨by rw [toInt_small hs0.1]; omega, fun h => absurd rfl h⟩
    -- the copy's bytes, in order
    have pair : ∀ u < 8192, (Arr.out.from_ k (toInt 32 x') (toInt 32 y') (toInt 32 z') u).bind (k.allocLoc 1) = Arr.out.at k x' y' z' (u / 64) (u / 2 % 32) (u % 2) := fun u hu => by
      have e := from_eq (k := k) (z := z') (y := y') (x := x') (X := toInt 32 x') (Y := toInt 32 y') (q1 := u / 64) (q0 := u / 2 % 32) (e := u % 2) ha (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by rw [toInt_small hs0.1]; omega)
        (by rw [toInt_small hs0.2]; omega) (toInt_small hs0.1)
      rw [← toInt_small hzl, show u / 64 * (Arr.out.box.1 * Arr.out.elem) + u / 2 % 32 * Arr.out.elem + u % 2 = u by change u / 64 * 64 + u / 2 % 32 * 2 + u % 2 = u; omega] at e
      exact e
    have outs_ : ∀ us : List Nat, (∀ u ∈ us, u < 8192) → ((us.map fun u => (Arr.out.from_ k (toInt 32 x') (toInt 32 y') (toInt 32 z') u, swz Arr.out.turn (adr (rk k t.1) (bufAt c) + u))).filterMap fun p => p.1.map fun _ => p.2).mapM ((env k d t).locate (.sp .shared) 1) =
          some ((us.filterMap fun u => (Arr.out.at k x' y' z' (u / 64) (u / 2 % 32) (u % 2)).map (sm t.1 (bufAt c + Arr.out.spot (u / 64) (u / 2 % 32) (u % 2)), ·)).map (·.1)) ∧
        ((us.map fun u => (Arr.out.from_ k (toInt 32 x') (toInt 32 y') (toInt 32 z') u, swz Arr.out.turn (adr (rk k t.1) (bufAt c) + u))).filterMap (·.1)).mapM ((env k d t).locate (.sp .global) 1) =
          some ((us.filterMap fun u => (Arr.out.at k x' y' z' (u / 64) (u / 2 % 32) (u % 2)).map (sm t.1 (bufAt c + Arr.out.spot (u / 64) (u / 2 % 32) (u % 2)), ·)).map (·.2)) := fun us => by
      induction us with
      | nil => intro _; exact ⟨rfl, rfl⟩
      | cons u us ih =>
        intro hu
        obtain ⟨i1, i2⟩ := ih fun v hv => hu v (.tail _ hv)
        have hu := hu u (.head _)
        have e := pair u hu
        have hlt := swz_lt (S := Arr.out.turn) (.inr rfl) hu
        have e1 : (env k d t).locate (.sp .shared) 1 (swz Arr.out.turn (adr (rk k t.1) (bufAt c) + u)) = some (sm t.1 (bufAt c + Arr.out.spot (u / 64) (u / 2 % 32) (u % 2))) := by
          rw [swz_adr ha hbuf.1, h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _), spot_swz]
          congr 4; change u = u / 64 * 64 + u / 2 % 32 * 2 + u % 2; omega
        cases hf : Arr.out.from_ k (toInt 32 x') (toInt 32 y') (toInt 32 z') u with
        | none =>
          rw [hf] at e
          simp only [List.map_cons, hf, List.filterMap_cons, Option.map_none, ← e, Option.bind_none]
          exact ⟨i1, i2⟩
        | some g =>
          obtain ⟨l, hl, -⟩ := arr_get h ha (by rw [hf]; rfl)
          rw [hl] at e
          rw [hf, Option.bind_some] at hl
          simp only [List.map_cons, hf, List.filterMap_cons, Option.map_some, ← e, List.mapM_cons, e1, h.global, hl, i1, i2, Option.bind_eq_bind, Option.bind_some]
          exact ⟨rfl, rfl⟩
    obtain ⟨o1, o2⟩ := outs_ (List.range 8192) fun u hu => List.mem_range.1 hu
    rw [← tileList_eq] at o1 o2
    have key (s : State) (hs' : At s pc m cl q b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.cpBulk (.sp .global) (.sp .shared) mp src (.tile [[xr, yr, zr]]) none none false) =
        some (⟨[[.issue .bulkGroup]], [[⟨(outPairs k t.1 (bufAt c) x' y' z').map (·.1), .read .weak (.feed .src) (told.unit 0 1)⟩, ⟨(outPairs k t.1 (bufAt c) x' y' z').map (·.2), .copy 0⟩]]⟩, s.adv) := by
      have hn (r : Src Reg) (w : Nat) (hr : opd (win t) b r = some w) : s.num (env k d t) r = w ∧ (s.val (env k d t) r).isSome := by have := hs'.opd h hr; exact ⟨by simp [TState.num, this], by rw [this]; rfl⟩
      refine step_cpTileStore_some told pick (m := Arr.out.map k) (ps := tileList k .out (toInt 32 x') (toInt 32 y') (toInt 32 z') (adr (rk k t.1) (bufAt c))) (by rw [(hn _ _ hs).1]; exact m1) m3 rfl
        (by rw [(hn _ _ hd).1, h.own t (by omega) (by change (1024 + bufAt c) % 512 = 0 ∧ _ at hbuf; omega) (by decide)]; rfl) rfl ?_ ?_ ?_ o1 o2 ?_
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [(hn _ _ hx).1, toInt_small hs0.1]; omega
        · rw [(hn _ _ hy).1, toInt_small hs0.2]; omega
        · rw [(hn _ _ hz).1, toInt_small hzl]; omega
      · simp only [List.map_cons, List.headD_cons, (hn _ _ hx).1, toInt_small hs0.1]
        change decide (min (N k - ((x' : Int) / (1 : Nat)).toNat) 32 * 2 % 16 = 0) = true
        rw [decide_eq_true_eq]; omega
      · simp only [List.map_cons, List.map_nil, (hn _ _ hx).1, (hn _ _ hy).1, (hn _ _ hz).1, (hn _ _ hd).1]; exact hps
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        exacts [(hn _ _ hs).2, (hn _ _ hd).2, (hn _ _ hx).2, (hn _ _ hy).2, (hn _ _ hz).2]
    refine .entry h hp hc hi hm nofun ⟨rfl, nofun⟩ (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) (fun s r z hs ⟨told, pick, hr⟩ => ?_) cont
    cases (key s hs told pick).symm.trans hr
    exact ⟨.store ⟨_, rfl⟩, rfl⟩
  · -- a senseless square: such a copy faults
    have hv : 0 < v ∧ ¬Real k a (v - 1) := ⟨hV, fun e => hs0 (hr e)⟩
    refine .frail h hp hc (.inr ⟨rfl, hv⟩) ?_ rfl (fun s r z hs' ⟨told, pick, hr'⟩ => ?_) fun s hs' _ => ⟨_, q, m, F, .lost hv rfl nofun, hs'.mt, cont⟩
    · intro r hr
      simp [Instr.srcs] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [⟨_, hs⟩, ⟨_, hd⟩, ⟨_, hx⟩, ⟨_, hy⟩, ⟨_, hz⟩]
    · exfalso
      obtain ⟨b, ps, ls, ld, lf, sg, hd', ha', hb', hps, -⟩ := bulk_one hr' (.inr (by rw [ite_eq_right (by decide), show s.num (env k d t) mp = place 1664 by simp [TState.num, hs'.opd h hs], m1]; rfl))
      cases hb'
      simp only [Env.copies_tile, reduceCtorEq, Win.sp.injEq, if_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hps
      obtain ⟨xs, hxs, m0, -, _, -, _, hg, -⟩ := hps
      have hg := ((Option.guard_eq_some' _).1 hg).2.2.2
      simp [hs'.opd h hx, hs'.opd h hy, hs'.opd h hz] at hxs
      subst hxs
      have h1 := hg _ (.head _); have h2 := hg _ (.tail _ (.head _))
      refine hs0 ⟨?_, ?_⟩
      · by_contra hh; revert h1; unfold toInt; omega
      · by_contra hh; revert h2; unfold toInt; omega

end Lachesis.Gemm
