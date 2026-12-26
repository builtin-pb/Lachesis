import Kernels.MoeGemmSecond.Tiles

/-! # The rules for the copies of tiles -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

/-- A matrix as a plane. -/
def Mat.plane (k : KLaunch) (a : Mat) : Plane := ⟨a.base k, a.cols k, a.elem, a.box.1, a.rows k, a.pitch k, a.box.2.1, a.box.2.2⟩
theorem Mat.plane_map (a : Mat) : (a.plane k).map = a.map k (a.base k) := rfl

theorem Mat.mapOk (h : Setup k d) (a : Mat) : (a.plane k).map.Ok ∧ (k.allocLoc 16 (a.base k)).isSome := by
  have hm : (a.place, a.map k (a.base k)) ∈ k.maps := by rw [h.host.maps]; exact List.mem_map.2 ⟨a, by cases a <;> simp, rfl⟩
  have hmaps := h.admits.maps
  obtain ⟨h1, -, h3⟩ := hmaps _ hm
  exact ⟨h1, h3⟩

theorem Mat.numbers (a : Mat) : (0 < (a.plane k).span / 16 ∧ (a.plane k).span / 16 ≤ 8) ∧ (a.plane k).box1 * ((a.plane k).box0 * (a.plane k).elem) % 128 = 0 ∧ 0 < a.box.2.1 * (a.box.1 * a.elem) := by
  cases a <;> simp [plane, box, elem]

theorem toInt_small {x : Nat} (h : x < 2 ^ 31) : toInt 32 x = x := by unfold toInt; omega

theorem given_of (h : Setup k d) {a : Mat} (ha : a ≠ .out) {p q w : Nat} (hw : k.Written q w) (h1 : q ≤ p ∧ p < q + w) (h2 : a.base k ≤ p ∧ p < a.base k + a.size k) {l : Loc} (hl : k.allocLoc 1 p = some l) : Given k d l := by
  obtain ⟨_, _, -, -, -, e⟩ := allocLoc_byte hl
  refine ⟨⟨_, _, e⟩, ?_, fun j hj hl' => ?_⟩
  · have := KLaunch.Written.init h.admits hw h1 hl
    subst e
    simp only [KLaunch.init, Loc.init] at this ⊢
    split at this
    · exact ⟨_, rfl⟩
    · exact (this rfl).elim
  · have := KLaunch.allocLoc_inj hl' hl
    rcases h.host.apart.2 a ha with g | g <;> omega

theorem Mat.swz_spot (a : Mat) {c o : Nat} (ho : o % (128 * (a.box.2.2 / 16)) = 0) (q1 q0 e : Nat) : (a.plane k).swz ((a.plane k).lin (adr c o) q0 q1 e) = adr c (o + a.spot q1 q0 e) := by
  have h8 : a.box.2.2 / 16 = 8 ∨ a.box.2.2 / 16 = 1 := by cases a <;> decide
  have h0 : adr c o % 128 = 0 ∧ (a.box.2.2 / 16 = 8 ∧ adr c o / 128 % 8 = 0 ∨ a.box.2.2 / 16 = 1) := by
    rw [adr_eq]; rcases h8 with h | h <;> rw [h] at ho ⊢ <;> omega
  have e1 : (a.plane k).lin (adr c o) q0 q1 e = adr c o + (q1 * (a.box.1 * a.elem) + q0 * a.elem + e) := by simp only [Plane.lin, plane]; omega
  rw [spot, ← adr_add, ← xor_past h0.1 h0.2, ← e1]; rfl

theorem Mat.spot_lt (a : Mat) {q1 q0 e : Nat} (h1 : q1 < a.box.2.1) (h0 : q0 < a.box.1) (he : e < a.elem) : a.spot q1 q0 e < a.box.2.1 * (a.box.1 * a.elem) := by
  have h8 : a.box.2.2 / 16 = 8 ∨ a.box.2.2 / 16 = 1 := by cases a <;> decide
  have hb : q1 * (a.box.1 * a.elem) + q0 * a.elem + e < a.box.2.1 * (a.box.1 * a.elem) := by
    have g0 := Nat.mul_le_mul_right a.elem (show q0 + 1 ≤ a.box.1 from h0)
    have g1 := Nat.mul_le_mul_right (a.box.1 * a.elem) (show q1 + 1 ≤ a.box.2.1 from h1)
    rw [Nat.add_mul, Nat.one_mul] at g0 g1; omega
  have hN : a.box.2.2 / 16 = 1 ∨ a.box.2.1 * (a.box.1 * a.elem) % 128 = 0 := by cases a <;> decide
  unfold spot
  generalize q1 * (a.box.1 * a.elem) + q0 * a.elem + e = b at hb
  rcases h8 with h | h <;> rw [h] at hN ⊢
  · have h2 := xor_low (u := b / 128) (v := b % 128) (t := b / 128 % 8 * 16) (Nat.mod_lt _ (by decide)) (by omega)
    have h3 : (b % 128) ^^^ (b / 128 % 8 * 16) < 2 ^ 7 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
    rw [show 128 * (b / 128) + b % 128 = b by omega] at h2
    show b ^^^ b / 128 % 8 * 16 < _
    omega
  · show b ^^^ b / 128 % 1 * 16 < _
    rw [Nat.mod_one, Nat.zero_mul, Nat.xor_zero]; exact hb

theorem firsts {ps : List (Option Nat × Nat)} (h : ∀ p ∈ ps, p.1.isSome) : ps.filterMap (·.1) = ps.map fun p => p.1.getD 0 := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h z (.head _))
    rw [List.filterMap_cons, hg, List.map_cons, hg, ih fun z hz => h z (.tail _ hz)]; rfl

theorem Mat.from_addr (a : Mat) (x y q0 q1 e : Nat) : (a.plane k).from_ x y q0 q1 e = a.addr k (y + q1) (x + q0) e := by
  change a.base k + ((x + q0) * a.elem + (y + q1) * a.pitch k) + e = a.base k + (y + q1) * a.pitch k + a.elem * (x + q0) + e
  rw [Nat.mul_comm a.elem]; omega

/-- What the rule for a load asks of its place in the matrix. -/
structure Within (k : KLaunch) (a : Mat) (x y : Nat) : Prop where
  inx : x + a.box.1 ≤ a.cols k
  iny : y + a.box.2.1 ≤ a.rows k
  al : (x * a.elem + y * a.pitch k) % 16 = 0
  small : x < 2 ^ 31 ∧ y < 2 ^ 31

theorem Within.fits (h : Setup k d) {a : Mat} {x y sh : Nat} (hw : Within k a x y) : (a.plane k).Fits x y sh :=
  ⟨(a.mapOk h).1, by
    have h1 := (h.host.buffers a).1; have h2 := hw.al
    change (a.base k + (x * a.elem + y * a.pitch k)) % 16 = 0
    omega, hw.inx, hw.iny, by cases a <;> exact Nat.le_of_ble_eq_true rfl⟩

theorem Within.byte {a : Mat} {x y : Nat} (hw : Within k a x y) {q0 q1 e : Nat} (h0 : q0 < a.box.1) (h1 : q1 < a.box.2.1) (he : e < a.elem) :
    a.base k ≤ (a.plane k).from_ x y q0 q1 e ∧ (a.plane k).from_ x y q0 q1 e < a.base k + a.size k := by
  have g0 := Nat.mul_le_mul_right a.elem (show x + q0 + 1 ≤ a.cols k by have := hw.inx; omega)
  have g1 := Nat.mul_le_mul_right (a.pitch k) (show y + q1 + 1 ≤ a.rows k by have := hw.iny; omega)
  have e1 : (a.plane k).from_ x y q0 q1 e = a.base k + ((x + q0) * a.elem + (y + q1) * a.pitch k) + e := rfl
  have e2 : a.size k = a.rows k * a.pitch k := rfl
  have e3 : a.pitch k = a.elem * a.cols k := rfl
  rw [e1, e2]
  rw [Nat.add_mul (x + q0), Nat.one_mul] at g0
  rw [Nat.add_mul (y + q1), Nat.one_mul] at g1
  rw [Nat.mul_comm (a.cols k), ← e3] at g0
  omega

theorem Go.load (h : Setup k d) {ph q mm c c' o o' x y nn : Nat} {a : Mat} {dst src mb' cx cy : Src Reg} {g : Bool} (hp : Nat.blt pc 1536 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) dst src (.tile [[cx, cy]]) (some mb') none g)) (hm : mm = m) (hD : opd (win t) b dst = some (adr t.1 o)) (hS : opd (win t) b src = some a.place)
    (hB : opd (win t) b mb' = some (adr c o')) (hX : opd (win t) b cx = some x) (hY : opd (win t) b cy = some y) (ha : a ≠ .out) (hw : Within k a x y) (ec : c' = c) {f : Mat × Nat × Nat} (ef : f = (a, x, y)) (hal : o % (128 * (a.box.2.2 / 16)) = 0) (hcc : ld c = ld t.1) (hg : g = false → c = t.1)
    (hn : nn = a.box.2.1 * (a.box.1 * a.elem)) (ho : o + nn ≤ smBytes ∧ o % 128 = 0) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0)
    (hsrc : ∀ q1 < a.box.2.1, ∀ q0 < a.box.1, ∀ e < a.elem, ∃ p w, k.Written p w ∧ p ≤ (a.plane k).from_ x y q0 q1 e ∧ (a.plane k).from_ x y q0 q1 e < p + w)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .load nn o c' o' f⟩ :: F) := by
  subst ec ef
  have hne : 0 < nn := by rw [hn]; exact (a.numbers (k := k)).2.2
  have hf := hw.fits h (sh := adr t.1 o)
  have h128 : adr t.1 o % 128 = 0 := by rw [adr_eq]; omega
  obtain ⟨ps, hps, hlen, hmem⟩ := (a.plane k).bytes_eq hf
  have hshared := (a.plane k).shared_all hf a.numbers.1 h128 a.numbers.2.1 hps
  have hN : (a.plane k).box1 * ((a.plane k).box0 * (a.plane k).elem) = nn := hn.symm
  rw [hN] at hlen
  have hsh (z) (hz : z ∈ ps) : ∃ j < nn, z.2 = adr t.1 (o + j) := by
    have := (hshared z.2).1 ⟨z, hz, rfl⟩
    rw [hN] at this
    exact ⟨z.2 - adr t.1 o, by omega, by rw [← adr_add]; omega⟩
  have hsome : ∀ z ∈ ps, z.1.isSome := fun z hz => by obtain ⟨_, _, _, _, _, _, rfl⟩ := (hmem z).1 hz; rfl
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap (·.1)) (f := (env k d t).locate (.sp .global) 1) fun g hg => by
    obtain ⟨z, hz, hzg⟩ := List.mem_filterMap.1 hg
    obtain ⟨q1, h1, q0, h0, e, he, rfl⟩ := (hmem z).1 hz
    cases hzg
    have := hw.byte h0 h1 he
    obtain ⟨l, h1, -⟩ := h.allocAt (h.host.buffers a).2 this.1 (al := 1) (by omega) Nat.one_pos (Nat.mod_one _)
    rw [h.global, h1]; rfl)
  obtain ⟨lt, hlt⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps) (f := fun p => (env k d t).locate .cluster 1 p.2) fun z hz => by
    obtain ⟨j, hj, e⟩ := hsh z hz
    rw [e, h.both t rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl)
  have key (s : State) (hs : At s pc m cl b) := load_step (g := g) (hs.kn.opd (h.text t) hD) (hs.kn.opd (h.text t) hS) (hs.kn.opd (h.text t) hB) (hs.kn.opd (h.text t) hX) (hs.kn.opd (h.text t) hY) (h.tmap t a)
    (by rw [h.global]; exact (a.mapOk h).2) rfl (by rw [h.both t rfl (by omega) ho.2 (by decide)]; rfl) (by rw [toInt_small hw.small.1, toInt_small hw.small.2]; exact hps) hsome hls hlt
    (h.rankOf t (by omega)) (h.rankOf t (c := c') (by omega))
    (by cases g with
      | true => unfold route; simp
      | false => rw [hg rfl]; rfl)
    ⟨by cases g <;> unfold route <;> simp, by
      have := h.mapa t (c := c') (r := c' % 2) (x := 1024 + o') (by have : smBytes = 213820 := rfl; omega) (Nat.mod_lt _ Nat.two_pos)
      rw [← adr_own] at this; exact this⟩ (eightB h t hcc ho'.1 ho'.2)
  refine .one h hp hc hm rfl (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  cases (key s hs told pick).symm.trans hr
  rw [hlen]
  refine ⟨.load ⟨?_, fun l hl => ?_⟩ (fun l => ?_) fun q1 h1 q0 h0 e he => ?_, _, hs.next, cont⟩
  · intro e
    have := (Front.mapM_getElem? hls).1
    rw [e] at this
    have : ps.filterMap (·.1) = [] := List.length_eq_zero_iff.1 this.symm
    have hne : 0 < nn := by rw [hn]; exact (a.numbers (k := k)).2.2
    obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (hlen ▸ hne)
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hsome z hz)
    rw [List.filterMap_eq_nil_iff] at this
    rw [this z hz] at hg; cases hg
  · obtain ⟨g, hg, hl⟩ := mapM_mem hls l hl
    obtain ⟨z, hz, hzg⟩ := List.mem_filterMap.1 hg
    obtain ⟨q1, h1, q0, h0, e, he, rfl⟩ := (hmem z).1 hz
    cases hzg
    rw [h.global] at hl
    obtain ⟨p, w, hw', hp1, hp2⟩ := hsrc q1 h1 q0 h0 e he
    exact given_of h ha hw' ⟨hp1, hp2⟩ (hw.byte h0 h1 he) hl
  · rw [mem_by]
    constructor
    · intro hl
      obtain ⟨z, hz, hl⟩ := mapM_mem hlt l hl
      obtain ⟨j, hj, e⟩ := hsh z hz
      rw [e, h.both t rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)] at hl
      cases hl; exact ⟨_, rfl, by omega, by omega⟩
    · rintro ⟨p, rfl, h1, h2⟩
      obtain ⟨z, hz, e⟩ := (hshared (adr t.1 p)).2 (by rw [hN, adr_eq, adr_eq]; omega)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      have := (Front.mapM_getElem? hlt).2 i
      rw [hi, Option.bind_some, e, h.both t rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)] at this
      exact List.mem_of_getElem? this.symm
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((hmem _).2 ⟨q1, h1, q0, h0, e, he, rfl⟩)
    obtain ⟨l, hl, -⟩ := h.allocAt (h.host.buffers a).2 (hw.byte h0 h1 he).1 (al := 1) (by have := (hw.byte (k := k) h0 h1 he).2; omega) Nat.one_pos (Nat.mod_one _)
    refine ⟨i, l, ?_, ?_, by rw [← a.from_addr]; exact hl⟩
    · rw [← (Front.mapM_getElem? hls).2, firsts hsome, List.getElem?_map, hi]
      simp only [Option.map_some, Option.getD_some, Option.bind_some, h.global]; exact hl
    · rw [← (Front.mapM_getElem? hlt).2, hi, Option.bind_some, a.swz_spot hal, h.both t rfl (by have := a.spot_lt h1 h0 he; omega) (Nat.mod_one _) (Nat.mod_one _)]

theorem Go.store (h : Setup k d) {ph q mm o x x' y y' : Nat} {dst src cx cy : Src Reg} (hp : Nat.blt pc 1536 = true)
    (hc : line pc = (none, .cpBulk (.sp .global) (.sp .shared) dst src (.tile [[cx, cy]]) none none false)) (hm : mm = m) (hD : opd (win t) b dst = some Mat.out.place) (hS : opd (win t) b src = some (adr t.1 o))
    (hX : opd (win t) b cx = some x) (hY : opd (win t) b cy = some y) (hw : Within k .out x y) (hx : x % 64 = 0) (ex : x' = x) (ey : y' = y) (ho : o + 2048 ≤ smBytes ∧ o % 128 = 0) (hal : o % 1024 = 0)
    (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .store o x' y'⟩ :: F) := by
  subst ex ey
  have hf := hw.fits h (sh := adr t.1 o)
  have h128 : adr t.1 o % 128 = 0 := by rw [adr_eq]; omega
  obtain ⟨ps, hps, hlen, hmem⟩ := (Mat.out.plane k).bytes_eq hf
  have hshared := (Mat.out.plane k).shared_all hf Mat.out.numbers.1 h128 Mat.out.numbers.2.1 hps
  have hN : (Mat.out.plane k).box1 * ((Mat.out.plane k).box0 * (Mat.out.plane k).elem) = 2048 := rfl
  rw [hN] at hlen
  have hsh (z) (hz : z ∈ ps) : ∃ j < 2048, z.2 = adr t.1 (o + j) := by
    have := (hshared z.2).1 ⟨z, hz, rfl⟩
    rw [hN] at this
    exact ⟨z.2 - adr t.1 o, by omega, by rw [← adr_add]; omega⟩
  have hsome : ∀ z ∈ ps, z.1.isSome := fun z hz => by obtain ⟨_, _, _, _, _, _, rfl⟩ := (hmem z).1 hz; rfl
  have hsrcs : (ps.filterMap fun p => p.1.map fun _ => p.2) = ps.map (·.2) := by
    clear hlen hmem hshared hsh hps
    induction ps with
    | nil => rfl
    | cons z ps ih =>
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hsome z (.head _))
      rw [List.filterMap_cons, hg, Option.map_some, List.map_cons, ih fun z hz => hsome z (.tail _ hz)]
  obtain ⟨lt, hlt⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap (·.1)) (f := (env k d t).locate (.sp .global) 1) fun g hg => by
    obtain ⟨z, hz, hzg⟩ := List.mem_filterMap.1 hg
    obtain ⟨q1, h1, q0, h0, e, he, rfl⟩ := (hmem z).1 hz
    cases hzg
    have := hw.byte h0 h1 he
    obtain ⟨l, h1, -⟩ := h.allocAt (h.host.buffers .out).2 this.1 (al := 1) (by omega) Nat.one_pos (Nat.mod_one _)
    rw [h.global, h1]; rfl)
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.map (·.2)) (f := (env k d t).locate (.sp .shared) 1) fun u hu => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
    obtain ⟨j, hj, e⟩ := hsh z hz
    rw [e, h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl)
  have key (s : State) (hs : At s pc m cl b) := store_step (hs.kn.opd (h.text t) hD) (hs.kn.opd (h.text t) hS) (hs.kn.opd (h.text t) hX) (hs.kn.opd (h.text t) hY) (h.tmap t .out)
    (by rw [h.global]; exact (Mat.out.mapOk h).2) rfl (by rw [h.own t (by omega) ho.2 (by decide)]; rfl) rfl (by rw [toInt_small hw.small.1, toInt_small hw.small.2]; exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩)
    (by
      rw [toInt_small hw.small.1]
      have hin : x' + 64 ≤ 7168 := hw.inx
      change decide (min (7168 - ((x' : Int) / (1 : Nat)).toNat) 64 * 2 % 16 = 0) = true
      rw [decide_eq_true_eq]; omega)
    (by rw [toInt_small hw.small.1, toInt_small hw.small.2]; exact hps) (by rw [hsrcs]; exact hls) hlt
  refine .one h hp hc hm rfl (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  cases (key s hs told pick).symm.trans hr
  refine ⟨.store (fun l => ?_) (fun l => ?_) (fun q1 h1 q0 h0 e he => ?_) (by rw [(Front.mapM_getElem? hlt).1, firsts hsome, List.length_map, hlen]), _, hs.next, cont⟩
  · rw [mem_by]
    constructor
    · intro hl
      obtain ⟨u, hu, hl⟩ := mapM_mem hls l hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
      obtain ⟨j, hj, e⟩ := hsh z hz
      rw [e, h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)] at hl
      cases hl; exact ⟨_, rfl, by omega, by omega⟩
    · rintro ⟨p, rfl, h1, h2⟩
      obtain ⟨z, hz, e⟩ := (hshared (adr t.1 p)).2 (by rw [hN, adr_eq, adr_eq]; omega)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_map.2 ⟨z, hz, e⟩)
      have := (Front.mapM_getElem? hls).2 i
      rw [hi, Option.bind_some, h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)] at this
      exact List.mem_of_getElem? this.symm
  · have hfr (q0 q1 e : Nat) : (Mat.out.plane k).from_ x' y' q0 q1 e = Mat.out.base k + (y' + q1) * 14336 + 2 * x' + (2 * q0 + e) := by
      change Mat.out.base k + ((x' + q0) * 2 + (y' + q1) * 14336) + e = _; omega
    constructor
    · intro hl
      obtain ⟨g, hg, hl⟩ := mapM_mem hlt l hl
      obtain ⟨z, hz, hzg⟩ := List.mem_filterMap.1 hg
      obtain ⟨q1, h1, q0, h0, e, he, rfl⟩ := (hmem z).1 hz
      cases hzg
      rw [h.global, hfr] at hl
      have h0' : q0 < 64 := h0
      have he' : e < 2 := he
      exact ⟨q1, h1, 2 * q0 + e, by omega, hl⟩
    · rintro ⟨i, hi, j, hj, hl⟩
      have hz := (hmem (some ((Mat.out.plane k).from_ x' y' (j / 2) i (j % 2)), _)).2 ⟨i, hi, j / 2, (by change _ < 64; omega), j % 2, Nat.mod_lt _ Nat.two_pos, rfl⟩
      obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 (List.mem_filterMap (f := fun z : Option Nat × Nat => z.1).2 ⟨_, hz, rfl⟩)
      have := (Front.mapM_getElem? hlt).2 u
      rw [hu, Option.bind_some, h.global, hfr, show 2 * (j / 2) + j % 2 = j by omega, hl] at this
      exact List.mem_of_getElem? this.symm
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((hmem _).2 ⟨q1, h1, q0, h0, e, he, rfl⟩)
    obtain ⟨l, hl, -⟩ := h.allocAt (h.host.buffers .out).2 (hw.byte h0 h1 he).1 (al := 1) (by have := (hw.byte (k := k) h0 h1 he).2; omega) Nat.one_pos (Nat.mod_one _)
    refine ⟨i, l, ?_, ?_, by rw [← Mat.out.from_addr]; exact hl⟩
    · rw [← (Front.mapM_getElem? hlt).2, firsts hsome, List.getElem?_map, hi]
      simp only [Option.map_some, Option.getD_some, Option.bind_some, h.global]; exact hl
    · rw [← (Front.mapM_getElem? hls).2, List.getElem?_map, hi, Option.map_some, Option.bind_some, Mat.out.swz_spot hal, h.own t (by have := Mat.out.spot_lt h1 h0 he; change _ < 213820; have : smBytes = 213820 := rfl; have : Mat.out.box.2.1 * (Mat.out.box.1 * Mat.out.elem) = 2048 := rfl; omega) (Nat.mod_one _) (Nat.mod_one _)]

end
end Lachesis.MoeGemmSecond
