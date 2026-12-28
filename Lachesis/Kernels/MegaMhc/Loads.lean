import Kernels.MegaMhc.Values
import Kernels.MegaMhc.Laid
import Kernels.MegaMhc.PostText
import Kernels.MegaMhc.SumNums
import Kernels.MegaMhc.Results

/-! # What Post and the lanes that add load

`Ways.loads`: a register that a lane loads from its block's array has the bytes of the write that its access reads from. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

deriving instance DecidableEq for Rel

/-- The `n`-th load of a leg takes `cnt` registers of `w` bytes each, from `o` and what `r` says of the thread. -/
noncomputable def Log.loadsAt (P : Log) (n o : Nat) (r : Rel) (cnt w : Nat) : Bool := match P.nth (fun | .ld .. => true | _ => false) n with
  | some it => it.on.isNone && (match it.place with | some (.sm false s o' r') => Nat.beq s (w * cnt) && Nat.beq o' o && decide (r' = r) | _ => false) &&
      (match (lines it.pc).2 with | .ld .weak (.sp .shared) w' ds _ => Nat.beq w' w && Nat.beq ds.length cnt && decide ds.Nodup | _ => false)
  | none => false

theorem Log.loads_item {P : Log} {n o : Nat} {r : Rel} {cnt w : Nat} (h : P.loadsAt n o r cnt w = true) :
    ∃ it ∈ P.items, it.on = none ∧ it.place = some (.sm false (w * cnt) o r) ∧ (∃ ds a, (lines it.pc).2 = .ld .weak (.sp .shared) w ds a ∧ ds.length = cnt ∧ ds.Nodup) ∧ ∀ k, P.got n k = told it.o k := by
  unfold loadsAt at h
  split at h
  · next it hn =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨it, List.mem_of_mem_filter (List.mem_of_getElem? hn), h1, ?_, ?_, fun k => congrArg (fun z : Option Item => told (z.elim 0 (·.o)) k) hn⟩
    · split at h2
      · next h4 =>
        simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h2
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2; exact h4
      · cases h2
    · split at h3
      · next h4 =>
        simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h3
        obtain ⟨⟨rfl, h5⟩, h6⟩ := h3; exact ⟨_, _, h4, h5, h6⟩
      · cases h3
  · cases h

/-- The bytes of a word that is `w` long. -/
theorem bits_byte (m q : Nat) : bits m (8 * q) 8 = m / 256 ^ q % 256 := by unfold bits; rw [Nat.pow_mul]; norm_num

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item}

/-- **What a load of the block's array leaves in a register**: byte by byte what the writes say that it reads from. -/
theorem loads (hx : W.tag u j = some x) (hit : it ∈ x.1.log.items) (ho : it.on = none) {n o : Nat} {r : Rel} (hp : it.place = some (.sm false n o r)) {w : Nat} {ds : List Nat} {a : Src Nat} (hl : (lines it.pc).2 = .ld .weak (.sp .shared) w ds a)
    (hd : ds.Nodup) (h0 : 0 < w * ds.length) (h8 : ds.length ≤ 8) (ha : (o + r.at (W.who u).w (W.who u).l) % (w * ds.length) = 0) (hal : 1024 % (w * ds.length) = 0)
    (hi : W.base u j + it.o < (X.all u).length) (hh : X.Here u (W.base u j + it.o + 1)) {k : Nat} (hk : k < ds.length) {f : Nat → Nat}
    (H : ∀ e a q, q < w → W.Use e u j x it (.sm false n o r) false → X.H.rf a (sm ⟨S, u.1⟩ u.2.1 (o + r.at (W.who u).w (W.who u).l + k * w + q)) e → X.H.Puts a (sm ⟨S, u.1⟩ u.2.1 (o + r.at (W.who u).w (W.who u).l + k * w + q)) (f q) ∧ ∃ n, X.H.wv a = .num n) {q : Nat} (hq : q < w) :
    W.val u j (told it.o k) < 256 ^ w ∧ W.val u j (told it.o k) / 256 ^ q % 256 = f q := by
  have hwho := Who.at_of (W.fits u).w hx
  have K := W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le (hh.mono (Nat.le_succ _)))
  have I := K.item it hit le_rfl hi
  have A := I.at_ (W.coded u) (W.next u hi) ho
  have hp' : MegaMhc.place (lines it.pc).2 it.args = some (.sm false n o r) := by unfold Item.place at hp; simpa [ho] using hp
  have told := fun d m => W.val_told (u := u) hx (o := it.o) (k := k) (d := d) (n := m)
  rw [I.pc] at told
  rw [hl] at A hp' told
  -- its address
  unfold MegaMhc.place at hp'
  rw [ite_eq_right (by simp [still])] at hp'
  simp only [simple] at hp'
  obtain ⟨⟨o', r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp'
  dsimp only at h2
  split at h2 <;> cases h2
  next hs =>
  have N := W.nums hx hwho
  obtain ⟨e1, e2⟩ := shAt_eval h1 N.lane.1 N.warp.1 N.lane.2 N.warp.2 hs.2
  have hlen := vals_length A.args
  obtain ⟨a0, ha0⟩ := List.length_eq_one_iff.1 (by simpa [Instr.srcs] using hlen : it.args.length = 1)
  rw [ha0] at A e1
  simp only [List.map_cons, List.map_nil] at A
  rw [show a0.eval _ = _ from e1] at A
  rw [← W.isW u, ← W.isL u] at A e2
  obtain ⟨g, p, hr, hregs⟩ := At.ld_shared (X.setup u.1) A hd (by have := hs.1; omega) h0 ha hal
  obtain ⟨e, he⟩ := Guide.own_ev (k := 0) (j := k) (z := .acc ⟨smw ⟨S, u.1⟩ u.2.1 (o + r.at (W.who u).w (W.who u).l + k * w) w, .read .weak .ret (g k)⟩) hh (by rw [Guide.own_rec hi, hr]; simp [hk])
  have fp_ : X.H.fp e = smw ⟨S, u.1⟩ u.2.1 (o + r.at (W.who u).w (W.who u).l + k * w) w := by
    rw [Exec.fp_own he]
    simp only [Ev.fp, smw, List.map_map]
    exact List.map_congr_left fun q _ => byte_sm (k := ⟨S, u.1⟩) ..
  have rv_ : X.H.rv e = g k := by simp [Exec.rv, he, Op.rv?, Exec.acc?]
  have re : X.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
  have U : W.Use e u j x it (.sm false _ o r) false := ⟨hx, hwho, hit, hp, .inl ⟨_, _, he⟩, by simp [Exec.Writes, Exec.acc?, he, Op.writes]⟩
  have at_ : ∀ q < w, (X.H.fp e)[q]? = some (sm ⟨S, u.1⟩ u.2.1 (o + r.at (W.who u).w (W.who u).l + k * w + q)) := fun q hq => by rw [fp_]; simp [smw, hq]
  obtain ⟨m, hm⟩ := (X.ha.wf.rv_wf e re).number fun a l hrf => by
    have := (X.ha.wf.rf_wf _ _ _ hrf).2.2.2
    rw [Exec.In, fp_] at this
    obtain ⟨q, h3, rfl⟩ := List.mem_map.1 this
    obtain ⟨n, hn⟩ := (H e a q (List.mem_range.1 h3) U hrf).2
    rw [hn]; rfl
  obtain ⟨a', hrf⟩ := X.ha.wf.rf_total e _ re (List.mem_of_getElem? (at_ q hq))
  have G := (H e a' q hq U hrf).1.gets X.ha hrf ⟨m, hm⟩ (sm_bits X) q (at_ q hq)
  rw [hm] at G
  have hd' : ds[k]? = some ds[k] := List.getElem?_eq_getElem hk
  rw [show W.val u j (MegaMhc.told it.o k) = _ from told _ _ (by omega) (by simp [Instr.dsts]) (hregs k _ hd'), ← rv_, hm]
  simp only [Val.part, Option.some.injEq] at G
  rw [← G, bits_byte]
  simp only [Val.loaded]
  refine ⟨lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [Nat.pow_mul]), ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hq
  rw [show 2 ^ (8 * (q + t + 1)) = 256 ^ q * (256 * 256 ^ t) by rw [Nat.pow_mul]; norm_num; ring, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
/-- **What a read of a slot finds that a copy filled**: the host's byte at the copy's box, the split's by the copy's leg; 0 past the buffer's end. -/
theorem filled_byte (B : W.Begun) {e a : X.E} {κ : Fin S.launches.length} {c o : Nat} {p : Place} (U : W.Use e u j x it p false) (np : ∀ b o' y, p ≠ .save b o' y) (ho : o < 225280) (hrf : X.H.rf a (sm ⟨S, κ⟩ c o) e)
    {i w : Nat} {b : Buf} {o' q v : Nat} {y : Box} (hc : copyAt o (rankOf (j + (W.who u).skip) x.1 p - 1) = (i, w, .fill b o' q y)) (hin : b ∈ inputs) (h128 : o' % 128 = 0) (hv : put b o' v = o) (hq : o < q) :
    X.H.Puts a (sm ⟨S, κ⟩ c o) (((b.at (Job.rows ⟨S, κ⟩) (y.coords c (c + 148 * (i - 7))) v).map (Job.byteAt ⟨S, κ⟩ b)).getD 0) ∧ ∃ n, X.H.wv a = .num n := by
  obtain ⟨-, -, t, j', x', it', p', rfl, rfl, -, U', key⟩ := filled_source B U np ho hrf
  rw [hc] at key
  obtain ⟨rfl, rfl, rfl⟩ : j' + (W.who t).skip = i ∧ (W.who t).w = w ∧ p' = _ := by simpa using key
  subst hv
  obtain ⟨wa, -, la, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have ia : ¬X.H.IsInit a := fun ⟨_, _, h⟩ => by rcases U'.step with ⟨_, _, h'⟩ | ⟨_, _, _, h', _⟩ <;> rw [h] at h' <;> cases h'
  refine ⟨?_, slot_num B wa ia la (by omega)⟩
  have F := fill_byte hin U' h128 hq la
  suffices h : y.coords t.2.1.val x'.2.d = y.coords t.2.1.val (t.2.1.val + 148 * (j' + (W.who t).skip - 7)) by rwa [h] at F
  obtain ⟨t', j1, x1, it1, p1, wr1, hc1, U1, D, T⟩ := ranked B ia (.inr wa) la (by omega)
  obtain ⟨-, -, rfl, -, rfl, -⟩ := U'.one U1
  have hw := U'.who
  unfold Who.At at hw
  have hb := W.isB t
  cases D with
  | residual ht | x ht =>
    rw [ht] at hw
    obtain ⟨-, -, s, -, hj, -, -, hs⟩ := hw
    rw [hs, hj, show 7 + s - 7 = s by omega, ← hb]; rfl
  | fn ht =>
    rw [ht] at hw
    obtain ⟨-, -, s, -, hj, -, hs⟩ := hw
    rw [hs, hj, show 7 + s - 7 = s by omega, ← hb]; rfl
  | coef ht _ hp =>
    rcases ht with ⟨-, -, rfl⟩ | ⟨q, last, ht, -, -⟩
    · cases hp; rfl
    · rw [ht] at hw
      obtain ⟨-, -, s, -, hj, -, -, hs⟩ := hw
      rw [hs, hj, show 7 + s - 7 = s by omega, ← hb]; rfl
  | newResidual _ _ hp | y _ _ hp | mul _ _ hp | row _ _ hp | rowX _ _ hp | prePost _ _ _ hp | comb _ _ hp | sum _ _ hp | drain _ _ hp | lane _ _ hp | setBase _ hp | getBase _ hp | setTicket _ hp | ticket _ hp => cases hp
  | barrier _ h => omega
end Ways

/-! ## The numbers of the host -/

/-- Bytes up to the `n`-th make less than `256 ^ n`. -/
private theorem sum_bytes (f : Nat → Nat) (h : ∀ j, f j < 256) : ∀ n, ((List.range n).map fun j => f j * 256 ^ j).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := sum_bytes f h n
    have h1 := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ (h n))
    rw [List.range_succ, List.map_append, List.sum_append, Nat.pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    generalize 256 ^ n = P at *
    omega
private theorem byte_opt : ∀ x : Option (Fin 256), (x.map Fin.val).getD 0 < 256
  | none => Nat.zero_lt_succ _
  | some x => x.isLt
private theorem opt_lt {α : Type} {f : α → Nat} {n : Nat} (h0 : 0 < n) (h : ∀ a, f a < n) : ∀ x : Option α, (x.map f).getD 0 < n
  | none => h0
  | some a => h a
theorem Job.word_lt (k : Job) (p : Nat) : k.ℓ.word p < 256 ^ 4 := by
  unfold KLaunch.word
  exact opt_lt (Nat.pow_pos (by omega)) (fun A : Alloc => sum_bytes (fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0) (fun _ => byte_opt _) 4) _
/-- Numbers of `n` bytes that have the same are one. -/
theorem bytes_ext : ∀ {n m z : Nat}, m < 256 ^ n → z < 256 ^ n → (∀ q < n, m / 256 ^ q % 256 = z / 256 ^ q % 256) → m = z
  | 0, m, z, h1, h2, _ => by rw [Nat.pow_zero] at h1 h2; omega
  | n + 1, m, z, h1, h2, h => by
    have h0 := h 0 (Nat.succ_pos n)
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h0
    have ih := bytes_ext (n := n) (m := m / 256) (z := z / 256) (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h1)) (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h2)) fun q hq => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]; exact h (q + 1) (Nat.succ_lt_succ hq)
    omega
theorem part_byte {z a w q : Nat} (hq : q < w) : z / 256 ^ a % 256 ^ w / 256 ^ q % 256 = z / 256 ^ (a + q) % 256 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hq
  rw [show 256 ^ (q + t + 1) = 256 ^ q * (256 * 256 ^ t) by ring, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
/-- A word by its bytes, and a half. -/
theorem Job.word_bytes (k : Job) (b : Buf) (i : Nat) {m : Nat} (hm : m < 256 ^ 4) (h : ∀ q < 4, m / 256 ^ q % 256 = k.byteAt b (4 * i + q)) : m = k.ℓ.word (b.addr k.ℓ + 4 * i) := by
  refine bytes_ext hm (k.word_lt _) fun q hq => ?_
  rw [h q hq]
  unfold Job.byteAt
  rw [show (4 * i + q) / 4 = i by omega, show (4 * i + q) % 4 = q by omega]
theorem Job.half_bytes (k : Job) (b : Buf) (i : Nat) {m : Nat} (hm : m < 256 ^ 2) (h : ∀ q < 2, m / 256 ^ q % 256 = k.byteAt b (2 * i + q)) : m = (k.ℓ.word (b.addr k.ℓ + 4 * (i / 2))).field (2 * (i % 2)) 2 := by
  refine bytes_ext hm (Nat.mod_lt _ (Nat.pow_pos (by omega))) fun q hq => ?_
  rw [h q hq]
  unfold Job.byteAt Nat.field
  rw [part_byte hq, show (2 * i + q) / 4 = i / 2 by omega, show (2 * i + q) % 4 = 2 * (i % 2) + q by omega]
theorem bits_half (v b : Nat) : bits v (16 * b) 16 < 256 ^ 2 := lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos 16)) (by norm_num)

/-- What the host gives for a row, nothing past the last. -/
noncomputable def Job.row (k : Job) (r : Nat) : RowInput := if r < k.rows then input k.ℓ r else ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, 0, 0, 0, 0⟩

/-! ## Post, in a hidden block -/

theorem swiz (a : Nat) (_ : a < 8) (z : Nat) (hz : z < 8) (m : Nat) (hm : m < 16) : (16 * a + m) ^^^ (z * 16) = 16 * (z ^^^ a) + m := by
  have h1 : ((16 * a + m) ^^^ (z * 16)) / 2 ^ 4 = (16 * a + m) / 2 ^ 4 ^^^ (z * 16) / 2 ^ 4 := Nat.xor_div_two_pow
  have h2 : ((16 * a + m) ^^^ (z * 16)) % 2 ^ 4 = (16 * a + m) % 2 ^ 4 ^^^ (z * 16) % 2 ^ 4 := Nat.xor_mod_two_pow
  rw [show (16 * a + m) / 2 ^ 4 = a by omega, show z * 16 / 2 ^ 4 = z by omega, Nat.xor_comm a z] at h1
  rw [show (16 * a + m) % 2 ^ 4 = m by omega, show z * 16 % 2 ^ 4 = 0 by omega, Nat.xor_zero] at h2
  omega
theorem half_zero {m : Nat} (hm : m < 256 ^ 2) (h : ∀ q < 2, m / 256 ^ q % 256 = 0) : m = 0 :=
  bytes_ext hm (Nat.pow_pos (by omega)) fun q hq => by rw [h q hq, Nat.zero_div]
theorem row_index {r R h q : Nat} (hR : R < 64) (hq : q < 2) (hr : r < 4) {v : Nat} (hv : v = 128 * (64 * r + R) + 4 * (h % 64 / 2) + (2 * (h % 2) + q)) : v / 2 % 64 = h % 64 ∧ v / 128 % 64 = R ∧ v / 8192 % 4 = r ∧ v % 2 = q := by
  have e : v = 8192 * r + (128 * R + (2 * (h % 64) + q)) := by omega
  clear hv; subst e
  refine ⟨by omega, by omega, by omega, by omega⟩
theorem row_put {b : Buf} (h8 : b.mix = 8) {o a R m : Nat} (ho : o % 1024 = 0) (ha : a < 8) (hm : m < 16) : put b o (128 * R + 16 * a + m) = o + 128 * R + 16 * (R % 8 ^^^ a) + m := by
  unfold put
  rw [h8, show (o + (128 * R + 16 * a + m)) / 128 % 8 = R % 8 by omega, xor_low (by omega), show (128 * R + 16 * a + m) / 128 * 128 = 128 * R by omega, show (128 * R + 16 * a + m) % 128 = 16 * a + m by omega, swiz a ha _ (by omega) m hm]
  omega

theorem half_of {v b q : Nat} (hq : q < 2) : bits v (16 * b) 16 / 256 ^ q % 256 = v / 256 ^ (2 * b + q) % 256 := by
  rw [show bits v (16 * b) 16 = v / 256 ^ (2 * b) % 256 ^ 2 by unfold bits; rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, show 8 * (2 * b) = 16 * b by ring]]
  exact part_byte hq

/-- A leg's twenty loads for each of the lane's two rows. -/
noncomputable def rowsOk (P : Log) (g k : Nat) : Bool := (List.range 4).all fun t => (List.range 2).all fun b => P.loadsAt (10 * t + 5 * b) (131072 + 8192 * k + 8192 * 0 + 1024 * b) (.row (2 * t + g)) 1 4 && (List.range 4).all fun r => P.loadsAt (10 * t + 5 * b + (r + 1)) (32768 * k + 8192 * r + 1024 * b) (.row (2 * t + g)) 1 4
set_option maxRecDepth 100000 in
private theorem rows_ok : (Tag.all.all fun t => match t with | .postK g _ _ k => rowsOk t.log g k | _ => true) = true := by decide +kernel

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item}

theorem row_loads (B : W.Begun) (hx : W.tag u j = some x) {g q k : Nat} {el : Bool} (ht : x.1 = .postK g el q k) (hl : W.base u j + x.1.log.len ≤ (X.all u).length) (hh : X.Here u (W.base u j + x.1.log.len))
    {t b0 n : Nat} (hb0 : b0 < 2) (ht4 : t < 4) {b : Buf} {o q' r : Nat} {y : Box} (hit : x.1.log.loadsAt n (o + 8192 * r + 1024 * b0) (.row (2 * t + g)) 1 4 = true) (h8 : b.mix = 8) (hin : b ∈ inputs) (ho : o % 1024 = 0) (hlt : o + 8192 * r + 8192 ≤ 163840) (hq : 163840 ≤ q')
    (hc : ∀ s, ∀ v < 8192, copyAt (o + 8192 * r + v) (3 * s) = (7 + s, 0, .fill b o q' y)) {z : Nat} (hz : z < 4) :
    W.val u j (x.1.log.got n 0) / 256 ^ z % 256 = ((b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) (128 * (64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) + 16 * (2 * t + g) + (4 * ((W.who u).l % 4) + z))).map (Job.byteAt ⟨S, u.1⟩ b)).getD 0 := by
  obtain ⟨it, hi, hon, hp, ⟨ds, a, hln, hlen, hd⟩, hgot⟩ := Log.loads_item hit
  have hwho := Who.at_of (W.fits u).w hx
  have hL := (W.fits u).l
  have hw := hwho
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨w4, w12, hg, -, hk4, s, -, hj, -, hs⟩ := hw
  have hio := Tag.item_lt (W.tag_ok u hx) hi
  have hrow := row_put h8 (b := b) (o := o) (a := 2 * t + g) (R := 64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) (m := 4 * ((W.who u).l % 4) + z) ho (by omega) (by omega)
  have hx8 := xor_lt8 (a := (W.who u).l / 4) (b := 2 * t + g) (by omega) (by omega)
  rw [show (64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) % 8 = (W.who u).l / 4 by omega] at hrow
  rw [hgot]
  refine (W.loads hx hi hon hp hln hd (by omega) (by omega) (by rw [hlen]; simp only [Rel.at, laneRow]; omega) (by rw [hlen]) (by omega) (hh.mono (by omega)) (k := 0) (by omega) (q := z) (w := 4)
    (f := fun z => ((b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) (128 * (64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) + 16 * (2 * t + g) + (4 * ((W.who u).l % 4) + z))).map (Job.byteAt ⟨S, u.1⟩ b)).getD 0) (fun e a z hz U hrf => ?_) hz).2
  have hrow := row_put h8 (b := b) (o := o) (a := 2 * t + g) (R := 64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) (m := 4 * ((W.who u).l % 4) + z) ho (by omega) (by omega)
  rw [show (64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) % 8 = (W.who u).l / 4 by omega] at hrow
  have hsk := W.isB u
  have hr : rankOf (j + (W.who u).skip) x.1 (.sm false (4 * 1) (o + 8192 * r + 1024 * b0) (.row (2 * t + g))) - 1 = 3 * s := by rw [ht]; simp only [rankOf]; omega
  have ha : o + 8192 * r + 1024 * b0 + (Rel.row (2 * t + g)).at (W.who u).w (W.who u).l + 0 * 4 + z = o + 8192 * r + (1024 * b0 + 128 * (16 * ((W.who u).w % 4) + (W.who u).l / 4) + 16 * ((W.who u).l / 4 ^^^ (2 * t + g)) + 4 * ((W.who u).l % 4) + z) := by simp only [Rel.at, laneRow]; omega
  have F := filled_byte B U nofun (by rw [ha]; omega) hrf (i := 7 + s) (w := 0) (b := b) (o' := o) (q := q') (y := y) (by rw [hr, ha]; exact hc s _ (by omega)) hin (by omega) (v := 128 * (64 * r + (16 * ((W.who u).w % 4) + 8 * b0 + (W.who u).l / 4)) + 16 * (2 * t + g) + (4 * ((W.who u).l % 4) + z)) (by rw [hrow, ha]; omega) (by rw [ha]; omega)
  rwa [show u.2.1.val + 148 * (7 + s - 7) = x.2.d by rw [hs, ← W.isB u]; change _ = (W.who u).b + 148 * s; omega] at F

/-- **What Post loads in a hidden block is the row's activation and residuals.** -/
theorem post_loads (B : W.Begun) (hx : W.tag u j = some x) {g q k : Nat} {el : Bool} (ht : x.1 = .postK g el q k) (hl : W.base u j + x.1.log.len ≤ (X.all u).length) (hh : X.Here u (W.base u j + x.1.log.len))
    {i h : Nat} (hi : i < 16) (h256 : h < 256) (hg : h / 8 % 2 = g) (hk : h / 64 = k) (hL : (W.who u).l = laneAt i h) :
    bits (W.val u j (x.1.log.got (10 * turnAt h + 5 * (i / 8)) 0)) (16 * (h % 2)) 16 = (Job.row ⟨S, u.1⟩ (64 * (x.2.d / 20) + 16 * ((W.who u).w % 4) + i)).x (256 * (x.2.d % 20) + h) ∧
    ∀ r < 4, bits (W.val u j (x.1.log.got (10 * turnAt h + 5 * (i / 8) + (r + 1)) 0)) (16 * (h % 2)) 16 = (Job.row ⟨S, u.1⟩ (64 * (x.2.d / 20) + 16 * ((W.who u).w % 4) + i)).residual r (256 * (x.2.d % 20) + h) := by
  have hq : q < 2 := by
    have hw := Who.at_of (W.fits u).w hx
    unfold Who.At at hw; rw [ht] at hw
    obtain ⟨-, -, -, -, -, s, -, -, hq, -⟩ := hw; omega
  have e1 : turnAt h = h / 16 % 4 := rfl
  have hL : (W.who u).l = 4 * (i % 8) + h / 2 % 4 := hL
  have H := List.all_eq_true.1 rows_ok _ (Tag.mem_all _ (W.tag_ok u hx))
  rw [ht] at H; dsimp only at H
  unfold rowsOk at H
  have H := List.all_eq_true.1 (List.all_eq_true.1 H (turnAt h) (List.mem_range.2 (by omega))) (i / 8) (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true] at H
  have i1 := H.1
  have i2 := fun r (hr : r < 4) => List.all_eq_true.1 H.2 r (List.mem_range.2 hr)
  rw [← ht] at i1 i2
  have ev : ∀ r z, 128 * (64 * r + (16 * ((W.who u).w % 4) + 8 * (i / 8) + (W.who u).l / 4)) + 16 * (2 * turnAt h + g) + (4 * ((W.who u).l % 4) + z) = 128 * (64 * r + (16 * ((W.who u).w % 4) + i)) + 4 * (h % 64 / 2) + z := by
    intro r z
    have h1 : (W.who u).l / 4 = i % 8 := by omega
    have h2 : (W.who u).l % 4 = h / 2 % 4 := by omega
    have h3 : 16 * (2 * turnAt h + g) + 4 * (h / 2 % 4) = 4 * (h % 64 / 2) := by omega
    rw [h1, h2]; omega
  obtain ⟨R, hR, hR'⟩ : ∃ R < 64, R = 16 * ((W.who u).w % 4) + i := ⟨_, by omega, rfl⟩
  rw [Nat.add_assoc (64 * _), ← hR']
  simp only [← hR'] at ev
  constructor
  · have L := fun z hz => row_loads B hx ht hl hh (by omega) (by omega) (b := .x) i1 rfl (by simp [inputs]) (by omega) (by omega) (q' := 226304 + 8 * k) (by omega) (y := .big k false) (fun s v hv => by
      unfold copyAt
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [show (131072 + 8192 * k + 8192 * 0 + v - 131072) / 8192 = k by omega, show 3 * s / 3 = s by omega]) (z := z) hz
    simp only [Box.coords, Bool.false_eq_true, ite_false, ev, at_x] at L
    unfold Job.row
    split
    · next hr =>
      refine Job.half_bytes ⟨S, u.1⟩ .x _ (bits_half _ _) fun q hq => ?_
      obtain ⟨c1, c2, c3, c4⟩ := row_index (h := h) hR hq (show 0 < 4 by omega) rfl
      rw [half_of hq, L (2 * (h % 2) + q) (by omega)]
      simp only [c1, c2, c3, c4]
      rw [ite_eq_left (by omega), Option.map_some, Option.getD_some]
      congr 1; omega
    · next hr =>
      exact half_zero (bits_half _ _) fun q (hq : q < 2) => (half_of (v := W.val u j (x.1.log.got (10 * turnAt h + 5 * (i / 8)) 0)) hq).trans ((L (2 * (h % 2) + q) (by omega)).trans (by obtain ⟨c1, c2, c3, c4⟩ := row_index (h := h) hR hq (show 0 < 4 by omega) rfl; simp only [c1, c2, c3, c4]; rw [ite_eq_right (by omega)]; rfl))
  · intro r hr4
    have L := fun z hz => row_loads B hx ht hl hh (by omega) (by omega) (b := .residual) (i2 r hr4) rfl (by simp [inputs]) (by omega) (by omega) (q' := 226304 + 8 * k) (by omega) (y := .big k true) (fun s v hv => by
      unfold copyAt
      rw [ite_eq_left (by omega)]
      simp only [show (32768 * k + 8192 * r + v) / 32768 = k by omega, show 3 * s / 3 = s by omega]) (z := z) hz
    simp only [Box.coords, ite_true, ev, at_residual] at L
    unfold Job.row
    split
    · next hr =>
      refine Job.half_bytes ⟨S, u.1⟩ .residual _ (bits_half _ _) fun q hq => ?_
      obtain ⟨c1, c2, c3, c4⟩ := row_index (h := h) hR hq hr4 rfl
      rw [half_of hq, L (2 * (h % 2) + q) (by omega)]
      simp only [c1, c2, c3, c4]
      rw [ite_eq_left (by omega), Option.map_some, Option.getD_some]
      congr 1; omega
    · next hr =>
      exact half_zero (bits_half _ _) fun q (hq : q < 2) => (half_of (v := W.val u j (x.1.log.got (10 * turnAt h + 5 * (i / 8) + (r + 1)) 0)) hq).trans ((L (2 * (h % 2) + q) (by omega)).trans (by obtain ⟨c1, c2, c3, c4⟩ := row_index (h := h) hR hq hr4 rfl; simp only [c1, c2, c3, c4]; rw [ite_eq_right (by omega)]; rfl))
end Ways
end Lachesis.MegaMhc
