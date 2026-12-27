import Kernels.SparseAttention.ShieldAccess
import Kernels.SparseAttention.Box

/-! # The three input maps miss the scheduler on every coordinate

An arbitrary coordinate can change the set of bytes filled with zeros.
It changes neither the shared offsets nor the span of the swizzle. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

private def samples (a : Axis) : Nat := (a.box + a.step - 1) / a.step

private theorem count (axes : List Axis) :
    (axes.foldr (fun a qs => qs.flatMap fun q =>
      (List.range (samples a)).map (· :: q)) [[]]).length =
      (axes.map samples).prod := by
  induction axes with
  | nil => rfl
  | cons a axes ih =>
    simp only [List.foldr_cons, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate_nat, ih, List.map_cons, List.prod_cons, Nat.mul_comm]

private def Small (m : Tmap) :=
  ∃ a, m.axes.head? = some a ∧ a.stride = 2 ∧ (samples a = 64 ∨ samples a = 32) ∧
    m.atom = 16 ∧ m.pad = 0 ∧ (m.span = 128 ∨ m.span = 64) ∧
    m.pitch ≤ 128 ∧ (m.axes.map samples).prod ≤ 4096

private theorem choose (h : Setup k d) {y : Nat} (hy : tileMap y = true) :
    ∃ m, (env k d t).tmap y = some m ∧ Small m := by
  simp only [tileMap,Bool.or_eq_true,nbeq] at hy
  rcases hy with (rfl | rfl) | rfl
  · refine ⟨_,Box.lookup h t 0,_,rfl,rfl,.inl rfl,rfl,rfl,.inl rfl,le_rfl,?_⟩
    simp [Box.entry,descriptors,samples]
  · refine ⟨_,Box.lookup h t 1,_,rfl,rfl,.inr rfl,rfl,rfl,.inr rfl,
      show 64 ≤ 128 by decide,?_⟩
    simp [Box.entry,descriptors,samples]
  · refine ⟨_,Box.lookup h t 3,_,rfl,rfl,.inl rfl,rfl,rfl,.inl rfl,le_rfl,?_⟩
    simp [Box.entry,descriptors,samples]

private theorem small_bytes {m : Tmap} (hm : Small m) {sh : Nat}
    (hsh : 1024 ≤ sh ∧ sh ≤ 202112) {cs : List Int} {ps : List (Option Nat × Nat)}
    (hp : m.bytes cs sh = some ps) : ∀ p ∈ ps, 1024 ≤ p.2 ∧ p.2 < 230648 := by
  obtain ⟨a,ha,hw,hb,hat,hpad,hspan,hpitch,hn⟩ := hm
  simp only [Tmap.bytes,ha,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  cases hp
  intro p hm
  obtain ⟨⟨_,i⟩,hi,hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hp
  have hi := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)).1
  have hi : i < 4096 := (hi.trans_le (le_of_eq (count m.axes))).trans_le hn
  rw [List.mem_range,hw] at hb'
  have hline (x : Nat) (h1 : 1024 ≤ x) (h2 : x < 220000) :
      1024 ≤ Layout.sw m.span x ∧ Layout.sw m.span x < 230648 := by
    have := Layout.sw_line hspan x
    omega
  have hmul := Nat.mul_le_mul_left (i / samples a) hpitch
  dsimp only
  rw [hat,Nat.mul_comm _ 16]
  apply hline
  · omega
  · unfold samples at hb hmul
    rcases hb with e|e <;> rw [e] at hmul ⊢ <;> rw [hw,hpad] <;> omega

private theorem small_copies {m : Tmap} (hm : Small m) {dw : Win} {A y : Nat}
    {bs : List (List (Src Reg))} {ps : List (Option Nat × Nat)}
    (hA : 1024 ≤ A ∧ A ≤ 201728) (hb : bs.length ≤ 4)
    (hp : (env k d t).copies s dw (.sp .global) A y (some m) (.tile bs) = some ps) :
    ∀ p ∈ ps, 1024 ≤ p.2 ∧ p.2 < 230648 := by
  have hpitch : m.pitch ≤ 128 := by obtain ⟨_,_,_,_,_,_,_,ht,_⟩ := hm; exact ht
  simp only [Env.copies,Option.bind_eq_bind,Option.bind_some, ↓reduceIte] at hp
  obtain ⟨cs,hcs,hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hp
  intro p hp
  obtain ⟨xs,hxs,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨⟨_,j⟩,hj,he⟩ := mapM_mem hy xs hxs
  have hj := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hj)).1
  have hn := (mapM_getElem? hcs).1
  have hmul := Nat.mul_le_mul_left j hpitch
  exact small_bytes hm (sh := A+j*m.pitch) (by omega) he _ hp

theorem tile_safe (h : Setup k d) {dw : Win} {dst src mb : Src Reg}
    {bs : List (List (Src Reg))} {A B y : Nat}
    (hw : dw = .sp .shared ∨ dw = .cluster) (hn : bs.length ≤ 4)
    (vd : s.val (env k d t) dst = some A) (vs : s.val (env k d t) src = some y)
    (vb : s.val (env k d t) mb = some B)
    (hd : 1024 ≤ A ∧ A ≤ 201728) (hy : tileMap y = true) (hb : off 8 B = true)
    {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick
      (.cpBulk dw (.sp .global) dst src (.tile bs) (some mb) none false) = some (r,z)) :
    Clear r := by
  obtain ⟨m,hm,hsmall⟩ := choose (t := t) h hy
  obtain ⟨b,ps,ls,ld,lf,sg,_,_,hmb,hps,hls,hld,hlf,hsg,rfl,_⟩ :=
    bulk_one hs (.inr (by simp [TState.num_of_val vs,hm]))
  simp only [TState.num_of_val vd,TState.num_of_val vs,↓reduceIte,hm] at hps
  have hlim := small_copies hsmall hd hn hps
  simp only [Option.mapM_some,Option.map_eq_map,vb,Option.map_some,Option.some.injEq] at hmb
  subst b
  simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hsg
  obtain ⟨_,⟨lm,hlm,rfl⟩,rfl⟩ := hsg
  have sh {qs : List (Option Nat × Nat)} {fp : List Loc} (hq : ∀ p ∈ qs, p ∈ ps)
      (hf : qs.mapM (fun p => (env k d t).locate dw 1 p.2) = some fp) :
      ∀ l ∈ fp, MildU l true := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := mapM_mem hf l hl
    have h0 := hlim p (hq p hp)
    have ho : off 1 p.2 = true := by simp only [off,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]; omega
    exact (off_at h hw ho (j := 0) (by decide) hl true).2
  refine ⟨by simp,fun us hu a ha l hl => ?_⟩
  obtain rfl := List.mem_singleton.mp hu
  rcases List.mem_append.mp ha with ha|ha
  · simp only [Option.toList_some,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · obtain ⟨_,_,hl⟩ := mapM_mem hls l hl
      exact (heap_else h hl).mildU
    · exact sh (fun p hp => (List.mem_filter.mp hp).1) hld l hl
    · obtain ⟨_,hj,hl⟩ := bytes_at hlm l hl
      exact (off_at h hw hb hj hl true).2
  · split at ha
    · cases ha
    · obtain rfl := List.mem_singleton.mp ha
      exact sh (fun p hp => (List.mem_filter.mp hp).1) hlf l hl

end Lachesis.SparseAttention.Shield
