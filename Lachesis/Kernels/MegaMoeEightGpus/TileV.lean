import Kernels.MegaMoeEightGpus.Tiles

/-! # The tile loads have their step -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The places of the maps of one kind, from the parameters' start. -/
def scaL : List Nat := [1572864, 3932160, 5242880, 2883584]
def matL : List Nat := [1835008, 4194304, 5505024, 3145728]
def wsL : List Nat := [2097152, 4456448, 5767168, 3407872]
/-- Which maps a load may name: the number its address is made of, the numbers that this may be, how many coordinates, and how many bytes the tile takes. -/
def mapKinds : Nat → Option (List Nat × Nat × Nat)
  | 118432 => some (tokL, 2, 12288)
  | 119200 => some (scaL, 2, 1024)
  | 124064 => some (matL, 4, 16384)
  | 124832 => some (wsL, 2, 512)
  | _ => none
/-- A map's form but for its place. -/
def mform (m : Tmap) : Nat × Nat × Nat := (m.axes.length, m.room, m.pack)
/-- Every map's place, coordinates, room and elements to a byte container. -/
def mapLooks : List (Nat × Nat × Nat × Nat) := (placed 0 fun _ => 0).map fun x => (x.1, mform x.2)
theorem mapKinds_ok : ([118432, 119200, 124064, 124832].all fun v => (mapKinds v).any fun (L, n, R) => L.all fun x => mapLooks.any fun (a, b, c, e) => Nat.beq a (2 ^ 42 + x) && Nat.beq b n && Nat.ble c R && Nat.blt x (2 ^ 24) && (Nat.beq e 1 || Nat.beq v 124064)) = true := by decide +kernel
theorem c1659 : constOk 124064 1659 matL = true := by decide +kernel
theorem dom1659 : domOk 1659 [(1450, 1631), (1660, 1952)] = true := by decide +kernel

/-- Numbers that are multiples of `2 ^ e` however they are made. -/
def byPow (e : Nat) : Term → Bool
  | .lit n => Nat.beq (n % 2 ^ e) 0
  | .binary (.shl 32) _ (.lit k) => Nat.ble e k && Nat.ble k 32
  | .binary (.or 32) x y | .binary (.add 32) x y => byPow e x && byPow e y
  | .ternary .selp x y _ => byPow e x && byPow e y
  | _ => false
theorem byPow_ok (ρ : Valuation) {e : Nat} (he : e ≤ 32) : ∀ {t : Term}, byPow e t = true → 2 ^ e ∣ t.eval ρ := by
  have hd : 2 ^ e ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 he
  have low : ∀ {x : Nat}, 2 ^ e ∣ x → 2 ^ e ∣ x % 2 ^ 32 := fun h => (Nat.dvd_mod_iff hd).2 h
  intro t
  induction t with
  | lit n => intro h; rw [byPow, Nat.beq_eq] at h; exact Nat.dvd_of_mod_eq_zero h
  | binary o x y ihx ihy =>
    intro h
    unfold byPow at h
    split at h
    · rename_i heq; cases heq
    · rename_i k heq; cases heq
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
      simp only [Term.eval]; rw [op_shl _ _ _ h.2 (by omega)]
      exact low (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 h.1) _)
    · rename_i heq; cases heq
      rw [Bool.and_eq_true] at h
      simp only [Term.eval, op_or]
      refine low (Nat.dvd_of_mod_eq_zero ?_)
      rw [Nat.or_mod_two_pow, Nat.mod_eq_zero_of_dvd (ihx h.1), Nat.mod_eq_zero_of_dvd (ihy h.2)]; rfl
    · rename_i heq; cases heq
      rw [Bool.and_eq_true] at h
      simp only [Term.eval, op_add]
      exact low (Nat.dvd_add (ihx h.1) (ihy h.2))
    · rename_i heq; cases heq
    · cases h
  | ternary o x y z ihx ihy =>
    intro h
    unfold byPow at h
    split at h
    all_goals first | (rename_i heq; cases heq; done) | skip
    · rename_i heq; cases heq
      rw [Bool.and_eq_true] at h
      simp only [Term.eval, op_sel]; split <;> [exact ihy h.2; exact ihx h.1]
    · cases h
  | var | unary | part | disp => intro h; cases h

/-- A tile's shared side and its barrier: the first on 128 bytes with all its room, both in one window. -/
def side128 (R r v : Nat) : Bool := (Nat.beq (v / 2 ^ 24) r) && Nat.ble 1024 (v % 2 ^ 24) && Nat.beq (v % 128) 0 && Nat.ble (v % 2 ^ 24 + R) (1024 + smBytes)
def tileK (p : Nat) (src : Src Nat) : Option (Nat × List Nat × Nat × Nat) := match mapv p src with
  | some v => (mapKinds v).map fun x => (v, x)
  | none => none
def tileC (p : Nat) (dst c mb : Src Nat) (l v n R : Nat) : Bool :=
  Nat.beq (l + 1) n && ((rd (bankAt p) dst).any fun t => tryAt p t fun _ r _ _ v => side128 R r v) && ((rd (bankAt p) mb).any fun t => tryAt p t fun _ r _ _ v => inSm 8 false r v) &&
    ((rd (bankAt p) c).any (byPow (bif Nat.beq v 124064 then 7 else 4))) &&
    (Nat.beq v 118432 && Nat.beq p 1413 || Nat.beq v 119200 && within [(1329, 1450)] p || Nat.beq v 124064 && within [(1450, 1631), (1660, 1952)] p || Nat.beq v 124832 && within [(1450, 1631), (1672, 1952)] p)
def tileOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk .cluster (.sp .global) dst src (.tile [c :: cs]) (some mb) none false) => g.isNone && Nat.ble 118 p && Nat.blt p 6503 && (match tileK p src with
    | some (v, _, n, R) => tileC p dst c mb cs.length v n R
    | none => false)
  | (_, .cpBulk .cluster (.sp .global) _ _ (.tile _) _ _ _) => false
  | _ => true
theorem tiles_ok : ((List.range len).all tileOk) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

theorem form_line (b w l s x : Nat) : mform (lineMap b w l s x) = mform (lineMap 0 w l s x) := rfl
theorem form_scale (b l c x : Nat) : mform (scaleMap b l c x) = mform (scaleMap 0 l c x) := rfl
theorem form_shared (b n m : Nat) : mform (sharedMap b n m) = mform (sharedMap 0 n m) := rfl
theorem form_expert (b n m : Nat) : mform (expertMap b n m) = mform (expertMap 0 n m) := rfl
theorem mform_def (m : Tmap) : mform m = (m.axes.length, m.room, m.pack) := rfl
theorem mapLooks_def : mapLooks = (placed 0 fun _ => 0).map fun x => (x.1, mform x.2) := rfl
attribute [local irreducible] mform
theorem forms_all (b : Nat) (a : Arr → Nat) : (placed b a).map (fun x => (x.1, mform x.2)) = (placed 0 fun _ => 0).map (fun x => (x.1, mform x.2)) := by
  have h1 : (eighteen b a).map mform = (eighteen 0 fun _ => 0).map mform := by
    simp only [eighteen, List.map_cons, List.map_nil, form_line (_ + _), form_scale (_ + _), form_scale (a _), form_shared (a _), form_expert (a _)]
  have h2 : ∀ (l l' : List Tmap) (n : Nat), l.map mform = l'.map mform → ((l.zipIdx n).map fun (m, i) => (place i, m)).map (fun x => (x.1, mform x.2)) = ((l'.zipIdx n).map fun (m, i) => (place i, m)).map (fun x => (x.1, mform x.2)) := by
    intro l
    induction l with
    | nil => intro l' n h; cases l' with | nil => rfl | cons => cases h
    | cons x l ih =>
      intro l' n h
      cases l' with
      | nil => cases h
      | cons y l' =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.zipIdx_cons, List.map_cons, h.1, ih l' (n + 1) h.2]
  have h3 : (low b).map (fun x => (x.1, mform x.2)) = (low 0).map (fun x => (x.1, mform x.2)) := by
    simp only [low, List.map_flatMap, List.map_map, Function.comp_def, form_line (_ + _)]
  have h4 : ((low b).map fun (off, m) => (place 22 + off, m)).map (fun x => (x.1, mform x.2)) = ((low 0).map fun (off, m) => (place 22 + off, m)).map (fun x => (x.1, mform x.2)) := by
    have := congrArg (List.map fun x : Nat × Nat × Nat × Nat => (place 22 + x.1, x.2)) h3
    simpa only [List.map_map, Function.comp_def] using this
  unfold placed
  rw [List.map_append, List.map_append, h2 _ _ 4 h1, h4]

/-- The map that a place holds. -/
theorem kind_map {v x n R : Nat} {L : List Nat} (hv : v ∈ [118432, 119200, 124064, 124832]) (hk : mapKinds v = some (L, n, R)) (hx : x ∈ L) : ∃ m, (2 ^ 42 + x, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g) ∧ m.axes.length = n ∧ m.room ≤ R ∧ x < 2 ^ 24 ∧ (m.pack = 1 ∨ v = 124064) := by
  have h := List.all_eq_true.1 mapKinds_ok v hv
  rw [hk] at h
  have h := List.all_eq_true.1 h x hx
  obtain ⟨⟨a, b, c, e⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have h1 : (a, b, c, e) ∈ (placed (C.buffer k.r k.r) (Arr.addr k.g)).map (fun x => (x.1, mform x.2)) := by rw [forms_all, ← mapLooks_def]; exact h1
  obtain ⟨⟨p, m⟩, h3, h4⟩ := List.mem_map.1 h1
  have h4 : p = a ∧ m.axes.length = b ∧ m.room = c ∧ m.pack = e := by
    have : (p, (m.axes.length, m.room, m.pack)) = (a, b, c, e) := by rw [← mform_def]; exact h4
    simpa using this
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
  obtain ⟨⟨⟨⟨rfl, h5⟩, h6⟩, h7⟩, h8⟩ := h2
  exact ⟨m, h3, h5, h6, h7, h8⟩

theorem side128_ok {t : Thread k} {R v : Nat} (h : side128 R (rk t) v = true) : ∃ o, v = adr t.1 o ∧ o % 128 = 0 ∧ o + R ≤ smBytes := by
  simp only [side128, Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hrk : rk t = t.1.val % 2 := rfl
  exact ⟨v % 2 ^ 24 - 1024, by rw [adr_def]; omega, by omega, by omega⟩

theorem tileC_kind {p v n R l : Nat} {dst c mb : Src Nat} (h : tileC p dst c mb l v n R = true) : v ∈ [118432, 119200, 124064, 124832] := by
  simp only [tileC, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

namespace World
/-- The number that a load's map is named by. -/
theorem tile_num {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hn : Named W t i) (hlt : W.pc t i < 6503) {v n R l : Nat} {L : List Nat} {dst c mb : Src Nat} (h : tileC (W.pc t i) dst c mb l v n R = true) (hk : mapKinds v = some (L, n, R)) : W.ρ t i v ∈ L := by
  have T := W.way t
  simp only [tileC, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  have dom : ∀ {H : Nat} {l : List (Nat × Nat)}, domOk H l = true → within l (W.pc t i) = true → 0 < cnt (W.st t) H i := fun h1 h2 => T.dom h1 hi.le h2 hlt
  rcases h.2 with ((⟨rfl, hp⟩ | ⟨rfl, hp⟩) | ⟨rfl, hp⟩) | ⟨rfl, hp⟩
  · cases hk; exact hn hp
  · cases hk; exact T.consts c1423 hi.le (.inl (dom dom1423 hp))
  · cases hk; exact T.consts c1659 hi.le (.inl (dom dom1659 hp))
  · cases hk; exact T.consts c1721 hi.le (.inl (dom dom1721 hp))

/-- **Every load of a tile has its step.** -/
theorem tile_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : Named W t i) {g : Guard Nat} {dst src : Src Nat} {bs : List (List (Src Nat))} {mb' cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk .cluster (.sp .global) dst src (.tile bs) mb' cm gg)) :
    Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 tiles_ok _ (List.mem_range.2 N.lt)
  change tileOk (W.pc t i) = true at h
  unfold tileOk at h
  rw [hl] at h
  split at h
  rotate_left
  · cases h
  · rename_i hne; exact absurd rfl (hne _ _ _ _ _ _ _)
  rename_i c cs mb heq
  cases heq
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, h118⟩, hlt⟩, h⟩ := h
  rw [blt_dec, decide_eq_true_eq] at hlt
  obtain rfl := Option.isNone_iff_eq_none.1 hg
  split at h
  swap
  · cases h
  rename_i v L n R hk
  unfold tileK at hk
  split at hk
  swap
  · cases hk
  rename_i v' hmv
  obtain ⟨x, hkv, hx⟩ := Option.map_eq_some_iff.1 hk
  cases hx
  have hnum := tile_num hi hn hlt h hkv
  obtain ⟨m, hm, hlen, hroom, hsmall, hpack⟩ := kind_map (k := k) (C := C) (tileC_kind h) hkv hnum
  obtain ⟨hM, hstride⟩ := placed_ok W hm
  have h' := h
  simp only [tileC, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h'
  rw [Nat.beq_eq] at h1
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by omega
  obtain ⟨td, a1, a2⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h3
  obtain ⟨tc, c1, c2⟩ := (Option.any_eq_true _ _).1 h4
  obtain ⟨_, a3, -⟩ := tried hi hp h24 a2
  obtain ⟨_, b3, -⟩ := tried hi hp h24 b2
  obtain ⟨o, a4, a5, a6⟩ := side128_ok a3
  have b4 := inSm_ok b3
  obtain ⟨c', o', b5, -, b6, b7, b8, -⟩ := b4
  obtain rfl := b5 rfl
  obtain ⟨ts, s1, s2⟩ := Option.bind_eq_some_iff.1 (show (rd (bankAt (W.pc t i)) src).bind mapT = some v from hmv)
  have vd := rd_ok N.win N.lt32 N.on.2 a1
  have vb := rd_ok N.win N.lt32 N.on.2 b1
  have vc := rd_ok N.win N.lt32 N.on.2 c1
  have vs := rd_ok N.win N.lt32 N.on.2 s1
  have e1 := (mapT_ok s2 (W.ρ t i)).2 hsmall
  have isS : ∀ x ∈ dst :: src :: mb :: (c :: cs), ((W.st t i).val (env k t) x).isSome := fun x hx => by
    obtain ⟨tm, -, hv⟩ := N.reads hl x (List.mem_append_right _ (by
    simp only [Instr.srcs, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with h | h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr (.inl h)))
    · exact .inl (.inr (by simp [h]))
    · exact .inl (.inl (.inr (.inr (by simp [h]))))
    · exact .inl (.inl (.inr (.inr (by simp [h]))))))
    rw [hv]; rfl
  have nd : (W.st t i).num (env k t) dst = adr t.1 o := by rw [TState.num_of_val vd, a4]
  have nb : (W.st t i).num (env k t) mb = adr t.1 o' := by rw [TState.num_of_val vb, b6]
  have ns : (W.st t i).num (env k t) src = 2 ^ 42 + W.ρ t i v := by rw [TState.num_of_val vs, e1]
  have hsm : smBytes = 229764 := rfl
  obtain ⟨q, sz, hB, hq1, hq2, hq3⟩ := hM.room
  have hcs : ((c :: cs).map fun x => toInt 32 ((W.st t i).num (env k t) x)) = ((W.st t i).num (env k t) c :: cs.map ((W.st t i).num (env k t))).map (toInt 32) := by simp
  obtain ⟨ps, hps⟩ := tile_some (sh := adr t.1 o) hM (c := (W.st t i).num (env k t) c) (cs := cs.map ((W.st t i).num (env k t))) (by rw [List.length_cons, List.length_map, h1, hlen])
    ⟨fun a _ => Dvd.dvd.mul_right (by
        rw [TState.num_of_val vc]
        refine dvd_trans ?_ (byPow_ok (W.ρ t i) (by rw [beq_dec, Bool.cond_eq_ite]; split <;> decide) c2)
        rw [beq_dec, Bool.cond_eq_ite]; split <;> decide) _, fun h16 => by
      have hv : v = 124064 := hpack.resolve_left (by rw [h16]; decide)
      subst hv; rw [TState.num_of_val vc]; exact byPow_ok (W.ρ t i) (by decide) c2⟩ hstride
  have hR0 : ∀ p ∈ ps, adr t.1 o ≤ p.2 ∧ p.2 < adr t.1 o + m.room := tile_room hps (by rw [adr_def]; omega)
  have hE := tile_ext hps
  obtain ⟨l0, g0⟩ := Option.isSome_iff_exists.1 hM.loc
  have hloc : ∀ p ∈ ps, ((env k t).locate .cluster 1 p.2).isSome := fun p hp => by
    obtain ⟨r1, r2⟩ := hR0 p hp
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le r1
    have hj' : j < m.room := by omega
    rw [hj, adr_add, W.set.both t rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl
  obtain ⟨ls, ld', lf, lm, hst⟩ := step_cpTile_exists (dw := .cluster) (dst := dst) (src := src) (mb := mb) (cs := c :: cs) (m := m) (ps := ps) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all
    (by rw [ns]; exact Setup.tmap (t := t) W.set hm) (by rw [W.set.global, g0]; rfl) hM.im
    (by rw [nd, W.set.both t rfl (by omega) a5 (by decide)]; rfl) (by rw [nd, hcs]; exact hps)
    (fun p hp g hg => by
      obtain ⟨r1, r2⟩ := hE p hp g hg
      obtain ⟨l, g1, -⟩ := W.set.allocAt hB (a := g) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
      rw [W.set.global, g1]; rfl)
    hloc (by rw [nb, W.set.bytesBoth t rfl b7 (by decide) b8 (by decide)]; rfl) (by rw [nd, nb, W.set.rankOf t (by omega), W.set.rankOf t (by omega)]) isS
  exact N.takes (N.valid_of hl hst)
end World
end Lachesis.MegaMoeEightGpus
