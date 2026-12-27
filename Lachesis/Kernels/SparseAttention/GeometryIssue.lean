import Kernels.SparseAttention.Geometry

/-! # Complete records of the two products, including the accumulating reads -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s i u n : Nat} {acc : Bool}
    {st : TState Nat} {rd ra rb ri en : Src Nat}

section
variable (x : Mma)
    (f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat)

/-- Pick a word only where the measured arithmetic has no value. -/
def words (vs : List Val) (v : Pick) :=
  (x.outs f vs).zipIdx.map fun (e,j) => e.getD (v.num (Nat.pair 0 j)) % 2^32

/-- Packed value of the unit's write, in the order of dst. -/
def written (vs : List Val) (v : Pick) :=
  (words x f vs v).foldr (fun y a => y + 2^32*a) 0

def record (as bs ds : List Loc) (w : Told) (v : Pick) : Rec :=
  let reads := inputFP x.aTmem x.accumulate as bs ds
  let loads := reads.zipIdx.map fun ((fp,op),j) =>
    (⟨fp,.read .weak (.feed op) (w.unit 0 j)⟩ : Access Loc Nat .unit)
  let vs := (List.range reads.length).map (w.unit 0)
  ⟨[[.issue x.issue]], [loads ++ [⟨ds,.write .weak (written x f vs v)⟩]]⟩

private theorem step (H : Setup k d) {as bs ds : List Loc} {ta : Option Nat}
    (hx : (env k d t).mmaOf st .wsF16 rd 0 ra ta rb ri [] none en = some x)
    (hok : x.ok = true) (hf : x.arith Env.b300 = some f)
    (hr : (env k d t).mmaReads x = some (inputFP x.aTmem x.accumulate as bs ds))
    (hd : (env k d t).mmaCells x = some ds) (hn : ds ≠ []) (w : Told) (v : Pick) :
    Instr.step (env k d t) st w v (.mma .wsF16 rd 0 ra ta rb ri [] none en) =
      some (record x f as bs ds w v, st.adv) := by
  have hp : (env k d t).pair = none := by rw [H.program]; rfl
  have ha : (env k d t).arch = Env.b300 := H.host.arch
  have he := mmaStep_some hp hx hok (ha.symm ▸ hf) hr hd w v
  rw [he, ite_eq_right (by simpa using hn : ¬ds.isEmpty = true)]
  rfl

end

theorem qk_step (H : Setup k d) (hs : s < 3) (hi : i < 18)
    (hd : st.val (env k d t) rd = some 400)
    (ha : st.val (env k d t) ra = some (qCol i))
    (hb : st.val (env k d t) rb = some (kWord s i))
    (hid : st.val (env k d t) ri = some 69207184)
    (hen : st.val (env k d t) en = some n) (he : (n != 0) = (i != 0))
    (w : Told) (v : Pick) :
    Instr.step (env k d t) st w v (.mma .wsF16 rd 0 ra (some 0) rb ri [] none en) =
      some (record (qk s i) (Numerics.dot Layout.wsKey Numerics.blackwell)
        (rectangle t.1 (qCol i) 128 8) (keys t.1 s i) (dst t.1 400 128) w v, st.adv) := by
  refine step _ _ H ?_ (qk_ok hi) qk_arith (qk_reads H hs hi) qk_cells (dst_ne (by decide)) w v
  have ht : tmemAt (qCol i) 0 0 = qCol i := by have := q_range hi; unfold tmemAt; omega
  simp only [Env.mmaOf,ha,hid,hd,hb,hen,qk_id (s := s) (i := i),Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,List.mapM_nil,ht,he]
  rfl

theorem pv_step (H : Setup k d) (hs : s < 3) (hu : u < 2) (hi : i < 4)
    (hd : st.val (env k d t) rd = some (128*u))
    (ha : st.val (env k d t) ra = some (pWord i))
    (hb : st.val (env k d t) rb = some (vWord s u i))
    (hid : st.val (env k d t) ri = some 71369872)
    (hen : st.val (env k d t) en = some n) (he : (n != 0) = acc)
    (w : Told) (v : Pick) :
    Instr.step (env k d t) st w v (.mma .wsF16 rd 0 ra none rb ri [] none en) =
      some (record (pv s u i acc) (Numerics.dot Layout.wsKey Numerics.blackwell)
        (probs t.1 i) (vals t.1 s u i) (dst t.1 (128*u) 256) w v, st.adv) := by
  refine step _ _ H ?_ (pv_ok hu) pv_arith (pv_reads H hs hu hi) (pv_cells hu) (dst_ne (by decide)) w v
  have ht : tmemAt (128*u) 0 0 = 128*u := by unfold tmemAt; omega
  simp only [Env.mmaOf,ha,hid,hd,hb,hen,pv_id (s := s) (i := i) (u := u) (acc := acc),
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.mapM_nil,ht,he]
  rfl

end Lachesis.SparseAttention.Layout
