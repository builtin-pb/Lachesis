import Kernels.MegaMhc.ActsMeet
import Proofs.Kit.Copy

/-!
# What a tile's copy records

The bytes of a box are counted as the shared memory holds them before its swizzle: byte `u` is byte `u % stride` of the box's element `u / stride`, the first axis fastest. `Buf.at` says which byte of its buffer that is, if any, and `put` which byte of shared memory. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- The coordinates in a box of its element `i`. -/
def digits : List Axis → Nat → List Nat
  | [], _ => []
  | a :: as, i => i % a.box :: digits as (i / a.box)
/-- The byte of a tensor that a box at `cs` has as its byte `u`: none past an edge. -/
def boxAt (axes : List Axis) (cs : List Nat) (u : Nat) : Option Nat :=
  let w := (axes.head?.map (·.stride)).getD 1
  let xs := (cs.zip axes).zip (digits axes (u / w))
  if xs.all fun ((c, a), d) => c + d < a.size then some ((xs.map fun ((c, a), d) => (c + d) * a.stride).sum + u % w) else none

theorem range_flat {α : Type} (f : Nat → Nat → α) {B : Nat} (hB : 0 < B) : ∀ C, ((List.range C).flatMap fun y => (List.range B).map (f y)) = (List.range (B * C)).map fun i => f (i / B) (i % B)
  | 0 => rfl
  | C + 1 => by
    rw [List.range_succ, List.flatMap_append, range_flat f hB C, List.flatMap_singleton, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [List.mem_range] at hx
    simp only [Function.comp, Nat.mul_add_div hB, Nat.div_eq_of_lt hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.add_zero]

theorem offs_eq : ∀ {axes : List Axis}, (∀ a ∈ axes, 0 < a.box ∧ a.step = 1) → axes.foldr (fun a qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]] = (List.range (axes.map (·.box)).prod).map (digits axes)
  | [], _ => rfl
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := h a (by simp)
    rw [List.foldr_cons, offs_eq fun x hx => h x (by simp [hx]), h2, Nat.add_sub_cancel, Nat.div_one, List.flatMap_map, range_flat (fun y x => x :: digits as y) h1]
    rfl

theorem fits_eq : ∀ {axes : List Axis} (cs ds : List Nat), (∀ a ∈ axes, a.step = 1) →
    (((cs.map (Nat.cast : Nat → Int)).zip axes).zip ds).map (fun ((c, a), j) => (c + (j * a.step : Nat), a)) = ((cs.zip axes).zip ds).map fun ((c, a), d) => (((c + d : Nat) : Int), a)
  | [], cs, ds, _ => by simp
  | _ :: _, [], ds, _ => by simp
  | _ :: _, _ :: _, [], _ => by simp
  | a :: as, c :: cs, d :: ds, h => by
    have := fits_eq (axes := as) cs ds fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.zip_cons_cons, this, h a (by simp), Nat.mul_one, Nat.cast_add]

/-- **The bytes of a box**, one for each `u`. -/
theorem bytes_eq {m : Tmap} {a0 : Axis} {as : List Axis} (ha : m.axes = a0 :: as) (hk : m.pack = 1) (hp : m.pad = 0) (hs : a0.box * a0.stride = m.pitch) (h1 : ∀ a ∈ m.axes, 0 < a.box ∧ a.step = 1) (h0 : 0 < a0.stride)
    (ok : m.Ok) {cs : List Nat} (hl : cs.length = m.axes.length) (h16 : (m.base + ((cs.zip m.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0) (sh : Nat) :
    m.bytes (cs.map (Nat.cast : Nat → Int)) sh = some ((List.range (a0.stride * (m.axes.map (·.box)).prod)).map fun u => ((boxAt m.axes cs u).map (m.base + ·), (sh + u) ^^^ (sh + u) / 128 % (m.span / m.atom) * m.atom)) := by
  have hh : m.axes.head? = some a0 := by rw [ha]; rfl
  have hc : (cs.map (Nat.cast : Nat → Int)).modifyHead (· / (m.pack : Int)) = cs.map (Nat.cast : Nat → Int) := by rw [hk]; cases cs <;> simp
  have hsum : (((cs.map (Nat.cast : Nat → Int)).zip m.axes).map fun (c, a) => c * (a.stride : Int)).sum = ((((cs.zip m.axes).map fun (c, a) => c * a.stride).sum : Nat) : Int) := by
    generalize m.axes = l
    clear h16 hl hc
    induction cs generalizing l with
    | nil => simp
    | cons c cs ih => cases l with
      | nil => simp
      | cons a l => simp [ih]
  have h2 := (h1 a0 (by rw [ha]; simp))
  unfold Tmap.bytes
  simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hc]
  simp only [hk, hp, Nat.cast_one, Int.emod_one, true_or, and_self, guard, ↓reduceIte]
  rw [ite_eq_left ⟨ok, by simpa using hl, by rw [hsum]; exact_mod_cast h16⟩]
  refine Eq.trans (b := some _) rfl (congrArg some ?_)
  rw [offs_eq h1, show ∀ n (f : Nat → List Nat), ((List.range n).map f).zipIdx = (List.range n).map fun j => (f j, j) from fun n f => by simpa using zip_range f id n, List.flatMap_map]
  simp only [fits_eq cs _ fun a h => (h1 a h).2, h2.2, Nat.add_sub_cancel, Nat.div_one, Nat.add_zero]
  rw [range_flat (fun i b => _) h0]
  refine List.map_congr_left fun u _ => ?_
  have hl : sh + u / a0.stride / a0.box * m.pitch + u / a0.stride % a0.box * a0.stride + u % a0.stride = sh + u := by
    rw [← hs, ← Nat.mul_assoc, Nat.add_assoc sh, ← Nat.add_mul, Nat.div_add_mod', Nat.add_assoc, Nat.div_add_mod']
  simp only [hl, Prod.mk.injEq, and_true, boxAt, hh, Option.map_some, Option.getD_some, List.all_map, List.map_map]
  have : ∀ x : (Nat × Axis) × Nat, ((fun x : Int × Axis => decide (0 ≤ x.1 ∧ x.1 < (x.2.size : Int))) ∘ fun x : (Nat × Axis) × Nat => (((x.1.1 + x.2 : Nat) : Int), x.1.2)) x = decide (x.1.1 + x.2 < x.1.2.size) := fun x => by
    simp only [Function.comp, decide_eq_decide]; omega
  split <;> rename_i h3 <;> split <;> rename_i h4
  · simp only [Option.map_some, Option.some.injEq, Function.comp_def, Int.toNat_natCast]; omega
  · exact absurd (by rw [← h3]; exact List.all_congr rfl fun x => (this x).symm) h4
  · exact absurd (by rw [← h4]; exact List.all_congr rfl this) h3
  · rfl


/-- The bytes of a box of the tensor of `b`. -/
def Buf.box : Buf → Nat
  | .residual | .newResidual => 32768
  | .x | .y => 8192
  | .fn => 12288
  | .comb => 4096
  | _ => 1024
/-- Which byte of the buffer `b` byte `u` of the box at `cs` is. -/
def Buf.at (t : Nat) (b : Buf) (cs : List Nat) (u : Nat) : Option Nat := boxAt (axesOf t b) cs u
/-- Among how many places of 16 bytes the swizzle of the tensor of `b` moves one. -/
def Buf.mix : Buf → Nat
  | .comb => 4
  | .post | .pre => 1
  | _ => 8
/-- Where shared memory holds byte `u` of a box put at `o`. -/
def put (b : Buf) (o u : Nat) : Nat := o + (u ^^^ (o + u) / 128 % b.mix * 16)

theorem at_residual {t c0 c1 c2 u : Nat} : Buf.at t .residual [c0, c1, c2] u = if c0 + u / 2 % 64 < 5120 ∧ c1 + u / 128 % 64 < t ∧ c2 + u / 8192 % 4 < 4 then some ((c0 + u / 2 % 64) * 2 + (c1 + u / 128 % 64) * 40960 + (c2 + u / 8192 % 4) * 10240 + u % 2) else none := by
  simp [Buf.at, boxAt, axesOf, digits, Nat.div_div_eq_div_mul, Nat.add_assoc, and_assoc]
theorem at_newResidual {t : Nat} {cs : List Nat} {u : Nat} : Buf.at t .newResidual cs u = Buf.at t .residual cs u := rfl
theorem at_x {t c0 c1 u : Nat} : Buf.at t .x [c0, c1] u = if c0 + u / 2 % 64 < 5120 ∧ c1 + u / 128 % 64 < t then some ((c0 + u / 2 % 64) * 2 + (c1 + u / 128 % 64) * 10240 + u % 2) else none := by
  simp [Buf.at, boxAt, axesOf, digits, Nat.div_div_eq_div_mul, Nat.add_assoc]
theorem at_y {t : Nat} {cs : List Nat} {u : Nat} : Buf.at t .y cs u = Buf.at t .x cs u := rfl
theorem at_fn {t c0 c1 c2 u : Nat} : Buf.at t .fn [c0, c1, c2] u = if c0 + u / 4 % 32 < 5120 ∧ c1 + u / 128 % 24 < 24 ∧ c2 + u / 3072 % 4 < 4 then some ((c0 + u / 4 % 32) * 4 + (c1 + u / 128 % 24) * 81920 + (c2 + u / 3072 % 4) * 20480 + u % 4) else none := by
  simp [Buf.at, boxAt, axesOf, digits, Nat.div_div_eq_div_mul, Nat.add_assoc, and_assoc]
theorem at_comb {t c0 c1 u : Nat} : Buf.at t .comb [c0, c1] u = if c0 + u / 4 % 16 < 16 ∧ c1 + u / 64 % 64 < t then some ((c0 + u / 4 % 16) * 4 + (c1 + u / 64 % 64) * 64 + u % 4) else none := by
  simp [Buf.at, boxAt, axesOf, digits, Nat.div_div_eq_div_mul, Nat.add_assoc]
theorem at_post {t c0 c1 u : Nat} : Buf.at t .post [c0, c1] u = if c0 + u / 4 % 4 < 4 ∧ c1 + u / 16 % 64 < t then some ((c0 + u / 4 % 4) * 4 + (c1 + u / 16 % 64) * 16 + u % 4) else none := by
  simp [Buf.at, boxAt, axesOf, digits, Nat.div_div_eq_div_mul, Nat.add_assoc]
theorem at_pre {t : Nat} {cs : List Nat} {u : Nat} : Buf.at t .pre cs u = Buf.at t .post cs u := rfl

theorem xor_low {x y : Nat} (hy : y < 128) : x ^^^ y = x / 128 * 128 + (x % 128 ^^^ y) := by
  have h1 : (x ^^^ y) / 2 ^ 7 = x / 2 ^ 7 ^^^ y / 2 ^ 7 := Nat.xor_div_two_pow
  have h2 : (x ^^^ y) % 2 ^ 7 = x % 2 ^ 7 ^^^ y % 2 ^ 7 := Nat.xor_mod_two_pow
  rw [Nat.div_eq_of_lt (by omega : y < 2 ^ 7), Nat.xor_zero] at h1
  rw [Nat.mod_eq_of_lt (by omega : y < 2 ^ 7)] at h2
  have := Nat.div_add_mod (x ^^^ y) (2 ^ 7)
  rw [h1, h2] at this
  exact (this.symm.trans (by rw [Nat.mul_comm]; rfl))
theorem mix_lt {x : Nat} (b : Buf) : x % b.mix * 16 < 128 := by cases b <;> simp only [Buf.mix] <;> omega
/-- The swizzle keeps a byte in its 128. -/
theorem put_near {b : Buf} {o u : Nat} : ∃ v < 128, put b o u = o + (u / 128 * 128 + v) :=
  ⟨u % 128 ^^^ (o + u) / 128 % b.mix * 16, Nat.xor_lt_two_pow (n := 7) (Nat.mod_lt _ (by norm_num)) (mix_lt b), by rw [put, xor_low (mix_lt b)]⟩
/-- Where one box is put no two of its bytes meet. -/
theorem put_inj {b : Buf} {o u u' : Nat} (ho : o % 128 = 0) (h : put b o u = put b o u') : u = u' := by
  obtain ⟨v, h1, h2⟩ := put_near (b := b) (o := o) (u := u)
  obtain ⟨v', h1', h2'⟩ := put_near (b := b) (o := o) (u := u')
  have hq : (o + u) / 128 = (o + u') / 128 := by omega
  unfold put at h
  rw [hq] at h
  exact Nat.xor_right_injective (x := _) (by simpa only [Nat.xor_comm] using Nat.add_left_cancel h)

theorem box_eq {t a o : Nat} {b : Buf} (hb : b ∈ tiled) (ha : a % 16 = 0) (ho : o % 128 = 0) {cs : List Nat} (hl : cs.length = (axesOf t b).length) (h0 : cs.headD 0 % 8 = 0) :
    (tensor t a b).bytes (cs.map (Nat.cast : Nat → Int)) (1024 + o) = some ((List.range b.box).map fun u => ((b.at t cs u).map (a + ·), 1024 + put b o u)) := by
  have ok := tensor_ok t a hb
  have hq : ∀ u, 1024 + put b o u = (1024 + o + u) ^^^ (1024 + o + u) / 128 % ((tensor t a b).span / (tensor t a b).atom) * (tensor t a b).atom := fun u => by
    have hm : (o + u) / 128 % b.mix * 16 = (1024 + o + u) / 128 % ((tensor t a b).span / (tensor t a b).atom) * (tensor t a b).atom := by
      cases b <;> simp only [tensor, Buf.mix] <;> omega
    have hy := mix_lt (x := (o + u) / 128) b
    rw [put, ← hm, xor_low hy, xor_low (x := 1024 + o + u) hy, show (1024 + o + u) % 128 = u % 128 by omega]
    omega
  simp only [hq]
  simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine (bytes_eq (m := tensor t a _) rfl rfl rfl (by simp [Tmap.pitch, tensor, axesOf]) (by simp [tensor, axesOf]) (by norm_num) ok hl ?_ _).trans (congrArg some ?_)
    rotate_left
    · exact congrArg (fun n => List.map _ (List.range n)) (by simp [tensor, axesOf, Buf.box])
    simp only [axesOf, List.length_cons, List.length_nil] at hl
    first
    | obtain ⟨c0, c1, rfl⟩ := List.length_eq_two.1 hl
      simp only [tensor, axesOf, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.headD_cons] at h0 ⊢
      omega
    | obtain ⟨c0, c1, c2, rfl⟩ := List.length_eq_three.1 hl
      simp only [tensor, axesOf, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.headD_cons] at h0 ⊢
      omega

/-! ## The lines -/

section
variable {k : Job} (h : Setup k) {t : Thread k} {s s' : State} {r : StepOut Loc}
include h

/-- What the bytes of a box are called. -/
theorem Setup.box_names {w : Win} (hw : Near w) {b : Buf} (hb : b ∈ tiled) {cs : List Nat} {o : Nat} (ho : o + b.box ≤ smBytes) (h128 : o % 128 = 0) (hl : cs.length = (axesOf k.rows b).length) (h0 : cs.headD 0 % 8 = 0) :
    ∃ ps, (MegaMhc.tensor k.rows (b.addr k.ℓ) b).bytes (cs.map (Nat.cast : Nat → Int)) (1024 + o) = some ps ∧ ps.length = b.box ∧
      (ps.filterMap (·.1)).mapM ((env k t).locate (.sp .global) 1) = some (((List.range b.box).filterMap (b.at k.rows cs)).map (gl k b)) ∧
      (∀ f : Option Nat → Bool, (ps.filter fun p => f p.1).mapM (fun p => (env k t).locate w 1 p.2) = some (((List.range b.box).filter fun u => f ((b.at k.rows cs u).map (b.addr k.ℓ + ·))).map fun u => sm k t.1 (put b o u))) := by
  have h16 : b.addr k.ℓ % 16 = 0 := by
    have := h.aligned b
    simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Buf.align] at this <;> omega
  have he := box_eq hb h16 h128 hl h0
  refine ⟨_, he, by simp, ?_, fun f => ?_⟩
  · rw [List.filterMap_map]
    have : ∀ g ∈ (List.range b.box).filterMap ((·.1) ∘ fun u => ((b.at k.rows cs u).map (b.addr k.ℓ + ·), 1024 + put b o u)), (env k t).locate (.sp .global) 1 g = some (gl k b (g - b.addr k.ℓ)) := fun g hg => by
      obtain ⟨u, hu, hg⟩ := List.mem_filterMap.1 hg
      obtain ⟨x, -, rfl, hx⟩ := h.box (t := t) hb he (g := g) (u := 1024 + put b o u) (List.mem_map.2 ⟨u, hu, Prod.ext hg rfl⟩)
      rw [hx, Nat.add_sub_cancel_left]
    rw [Front.mapM_some this, List.map_filterMap, List.map_filterMap]
    congr 1; refine congrArg (fun f => List.filterMap f _) (funext fun u => ?_)
    simp only [Function.comp]
    cases b.at k.rows cs u <;> simp
  · rw [List.filter_map]
    rw [Front.mapM_some (g := fun p => sm k t.1 (p.2 - 1024)), List.map_map]
    · simp only [Function.comp_def, Nat.add_sub_cancel_left]
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      have hu := List.mem_range.1 (List.mem_filter.1 hu).1
      obtain ⟨v, h1, h2⟩ := put_near (b := b) (o := o) (u := u)
      have hm : b.box % 128 = 0 := by cases b <;> rfl
      simp only [Nat.add_sub_cancel_left]
      exact h.shared t hw (by omega) (Nat.mod_one _) (Nat.mod_one _)

omit h in
theorem coords {e : Env Nat Loc} {bs : List (Src Nat)} {cs : List Nat} (hc : bs.mapM (s.val e) = some cs) (h31 : ∀ c ∈ cs, c < 2 ^ 31) : (bs.map fun x => toInt 32 (s.num e x)) = cs.map (Nat.cast : Nat → Int) ∧ ∀ x ∈ bs, (s.val e x).isSome := by
  induction bs generalizing cs with
  | nil => cases hc; simp
  | cons b bs ih =>
    cases cs with
    | nil => exact absurd (vals_length hc) (by simp)
    | cons c cs =>
      obtain ⟨h1, h2⟩ := vals_cons.1 hc
      obtain ⟨h3, h4⟩ := ih h2 fun c hc => h31 c (by simp [hc])
      rw [List.map_cons, h3, TState.num_of_val h1, toInt_small (h31 c (by simp))]
      exact ⟨rfl, by simpa [h1] using h4⟩

/-- **The load of a box**: it reads the bytes that the buffer has and copies them to shared memory, puts zeros where it has none, and signals the whole box. -/
theorem At.load {i : Nat} {b : Buf} (hb : tiled[i]? = some b) {o q : Nat} {cs : List Nat} {d a m : Src Nat} {bs : List (Src Nat)}
    (A : At (env k t) s (.cpBulk .cluster (.sp .global) d a (.tile [bs]) (some m) none false) ((1024 + o) :: (paramGeneric + (i + 1) * slotSize) :: (cs ++ [1024 + q])) r s')
    (ho : o + b.box ≤ smBytes) (h128 : o % 128 = 0) (hq : q + 8 ≤ smBytes) (hq8 : q % 8 = 0) (hl : cs.length = (axesOf k.rows b).length) (h0 : cs.headD 0 % 8 = 0) (h31 : ∀ c ∈ cs, c < 2 ^ 31) :
    ∃ v w, r = tileRec (((List.range b.box).filterMap (b.at k.rows cs)).map (gl k b)) (((List.range b.box).filter fun u => (b.at k.rows cs u).isSome).map fun u => sm k t.1 (put b o u)) (mb k t.1 q)
      (((List.range b.box).filter fun u => (b.at k.rows cs u).isNone).map fun u => sm k t.1 (put b o u)) b.box v w := by
  obtain ⟨hd, hx⟩ := vals_cons.1 A.args
  obtain ⟨ha, hx⟩ := vals_cons.1 hx
  obtain ⟨hc, hm⟩ : bs.mapM (s.val (env k t)) = some cs ∧ s.val (env k t) m = some (1024 + q) := by
    replace hx : (bs ++ [m]).mapM (s.val (env k t)) = some (cs ++ [1024 + q]) := by simpa using hx
    rw [List.mapM_append] at hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨x, h1, y, h2, h3⟩ := hx
    obtain ⟨rfl, rfl⟩ := List.append_inj' h3 (by simpa using vals_length h2)
    exact ⟨h1, (vals_cons.1 h2).1⟩
  obtain ⟨hcs, hsome⟩ := coords hc h31
  obtain ⟨h1, -, h3⟩ := h.tensor (t := t) hb
  obtain ⟨ps, e1, e2, e3, e4⟩ := h.box_names (t := t) (w := .cluster) (.inr rfl) (List.mem_of_getElem? hb) ho h128 hl h0
  have hsm : ∀ {x}, x < 2 ^ 24 → (env k t).rank x = some 0 := fun hx => by simp [Env.rank, List.range_succ_eq_map, h.mapa t hx]
  have hb0 : 0 < b.box := by cases b <;> simp [Buf.box]
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => step_cpTile_some told pick (by rw [TState.num_of_val ha]; exact h1) h3 rfl
    (by rw [TState.num_of_val hd, h.shared t (.inr rfl) (by omega) h128 (by norm_num)]; rfl) (by rw [hcs, TState.num_of_val hd]; exact e1) e3 (e4 Option.isSome) (e4 Option.isNone)
    (by rw [TState.num_of_val hm]; exact h.shared_bytes t (.inr rfl) hq (by omega) hq8 rfl) (by rw [TState.num_of_val hm, TState.num_of_val hd, hsm (by simp only [smBytes] at *; omega), hsm (by simp only [smBytes] at *; omega)])
    (by simpa [hd, ha, hm] using hsome))
  exact ⟨_, _, by simp only [e2, Option.isSome_map, Option.isNone_map]; rfl⟩

/-- **The store of a box** reads in shared memory what the buffer has bytes for, and copies it there. -/
theorem At.store {i : Nat} {b : Buf} (hb : tiled[i]? = some b) {o : Nat} {cs : List Nat} {d a : Src Nat} {bs : List (Src Nat)}
    (A : At (env k t) s (.cpBulk (.sp .global) (.sp .shared) d a (.tile [bs]) none none false) ((paramGeneric + (i + 1) * slotSize) :: (1024 + o) :: cs) r s')
    (ho : o + b.box ≤ smBytes) (h128 : o % 128 = 0) (hl : cs.length = (axesOf k.rows b).length) (h0 : cs.headD 0 % 8 = 0) (h31 : ∀ c ∈ cs, c < 2 ^ 31) :
    ∃ v, r = storeRec (((List.range b.box).filter fun u => (b.at k.rows cs u).isSome).map fun u => sm k t.1 (put b o u)) (((List.range b.box).filterMap (b.at k.rows cs)).map (gl k b)) v := by
  obtain ⟨hd, hx⟩ := vals_cons.1 A.args
  obtain ⟨ha, hx⟩ := vals_cons.1 hx
  have hc : bs.mapM (s.val (env k t)) = some cs := by simpa using hx
  obtain ⟨hcs, hsome⟩ := coords hc h31
  obtain ⟨h1, -, h3⟩ := h.tensor (t := t) hb
  have hm := List.mem_of_getElem? hb
  obtain ⟨ps, e1, e2, e3, e4⟩ := h.box_names (t := t) (w := .sp .shared) (.inl rfl) hm ho h128 hl h0
  have hb0 : 0 < b.box := by cases b <;> simp [Buf.box]
  have hf : ∀ l : List (Option Nat × Nat), (l.filterMap fun p => p.1.map fun _ => p.2) = (l.filter (·.1.isSome)).map (·.2) := fun l => by
    induction l with
    | nil => rfl
    | cons p l ih => rcases p with ⟨_ | x, y⟩ <;> simp [ih]
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => step_cpTileStore_some told pick (by rw [TState.num_of_val hd]; exact h1) h3 rfl
    (by rw [TState.num_of_val ha, h.shared t (.inl rfl) (by omega) h128 (by norm_num)]; rfl) rfl
    (fun x hx => by
      have := List.mem_map_of_mem (f := fun x => toInt 32 (s.num (env k t) x)) hx
      rw [hcs] at this; obtain ⟨c, -, hc⟩ := List.mem_map.1 this; have : ((c : Nat) : Int) = toInt 32 (s.num (env k t) x) := hc; omega)
    (by
      rw [hcs]
      have hh : (cs.map (Nat.cast : Nat → Int)).headD 0 = ((cs.headD 0 : Nat) : Int) := by cases cs <;> rfl
      rw [hh]
      generalize cs.headD 0 = c at h0
      simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Tmap.endsWhole, MegaMhc.tensor, axesOf, List.head?_cons, Option.any_some, decide_eq_true_eq, Nat.cast_one, Int.ediv_one, Int.toNat_natCast] <;> omega)
    (by rw [hcs, TState.num_of_val ha]; exact e1) (by rw [hf, List.mapM_map]; exact e4 Option.isSome) e3
    (by simpa [hd, ha] using hsome))
  exact ⟨_, by simp only [Option.isSome_map]; rfl⟩
end

end Lachesis.MegaMhc
