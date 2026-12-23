import Proofs.Exist.Cluster.Placement
import Proofs.Kit.Realizable.Front.LayoutTile

/-!
# A multicast stays in one shared window

The beginning of each window has no named bytes. Consecutive
destinations are too close to jump over it, even allowing for the
padding between rows of a tile and the swizzle within a block.
The offsets carried to a recipient therefore distinguish the bytes.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Layout

private theorem near {a b : Nat} (ha : sharedBase ≤ a % PTX.ctaSharedWindow)
    (hb : sharedBase ≤ b % PTX.ctaSharedWindow) (ab : a ≤ b + 512) (ba : b ≤ a + 512) :
    a / PTX.ctaSharedWindow = b / PTX.ctaSharedWindow := by
  unfold sharedBase PTX.ctaSharedWindow at *
  omega

private theorem walk {n : Nat} {f : Nat → Nat}
    (ok : ∀ i < n, sharedBase ≤ f i % PTX.ctaSharedWindow)
    (step : ∀ i, i + 1 < n → f (i+1) ≤ f i + 512 ∧ f i ≤ f (i+1) + 512) :
    ∀ i < n, f i / PTX.ctaSharedWindow = f 0 / PTX.ctaSharedWindow := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have hi' := Nat.lt_of_succ_lt hi
    exact (near (ok _ hi) (ok _ hi') (step i hi).1 (step i hi).2).trans (ih hi')

private theorem small {m : Tmap} (ok : m.Ok) (z : Nat) :
    m.span ≤ 128 ∧ z / 128 % (m.span / m.atom) * m.atom < 128 := by
  have hm := List.contains_iff_mem.mp ok.1
  generalize m.span = span, m.atom = atom at hm ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;> omega

private theorem neighboring {n w span sh : Nat} (hn : 0 < n)
    (hw : w ≤ 16) (hs : span ≤ 128) (i : Nat) :
    let row := max (n*w) span
    let addr := fun j => sh + j / n * row + j % n * w
    addr (i+1) ≤ addr i + 144 ∧ addr i ≤ addr (i+1) := by
  let pad := max (n*w) span - n*w
  have bound : pad ≤ 128 := by unfold pad; omega
  have step (j : Nat) : sh + j / n * max (n*w) span + j % n * w = sh + j*w + j/n * pad := by
    have row : max (n*w) span = n*w + pad := by unfold pad; omega
    have e := congrArg (· * w) (Nat.div_add_mod j n)
    rw [Nat.add_mul,Nat.mul_comm n _,Nat.mul_assoc] at e
    rw [row,Nat.mul_add]
    omega
  dsimp only
  rw [step,step,Nat.succ_mul]
  have hi : (i+1)/n ≤ i/n + 1 :=
    (Nat.div_le_div_right (Nat.add_le_add_left hn i)).trans_eq (Nat.add_div_right i hn)
  have up := Nat.mul_le_mul_right pad hi
  have lo := Nat.mul_le_mul_right pad (show i/n ≤ (i+1)/n from Nat.div_le_div_right (Nat.le_succ i))
  rw [Nat.succ_mul] at up
  omega

private theorem elements {n k w sh count : Nat} {m : Tmap} (ok : m.Ok)
    (hn : 0 < n) (hk : k ≤ w) (bound : w ≤ 16) :
    let addr := fun i b => sh + i / n * max (n*w) m.span + i % n * w + b
    let sw := fun z => z ^^^ z / 128 % (m.span / m.atom) * m.atom
    (∀ i < count, ∀ b < k, sharedBase ≤ sw (addr i b) % PTX.ctaSharedWindow) →
      ∀ i < count, ∀ b < k,
        sw (addr i b) / PTX.ctaSharedWindow = sw (addr 0 0) / PTX.ctaSharedWindow := by
  rcases Nat.eq_zero_or_pos k with rfl | hw
  · intro _ _ _ _ _ _ hb
    exact absurd hb (Nat.not_lt_zero _)
  intro addr sw valid
  have block (z : Nat) : sw z ≤ z + 127 ∧ z ≤ sw z + 127 := by
    have high : sw z >>> 7 = z / 128 := by
      unfold sw
      rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (small ok z).2,Nat.xor_zero]
    rw [Nat.shiftRight_eq_div_pow] at high
    omega
  have first : ∀ i < count,
      sw (addr i 0) / PTX.ctaSharedWindow = sw (addr 0 0) / PTX.ctaSharedWindow := by
    apply walk (f := fun i => sw (addr i 0)) (fun i hi => valid i hi _ hw)
    intro i _
    have step : addr (i+1) 0 ≤ addr i 0 + 144 ∧ addr i 0 ≤ addr (i+1) 0 :=
      neighboring hn bound (small ok 0).1 i
    have := block (addr i 0)
    have := block (addr (i+1) 0)
    omega
  intro i hi b hb
  have e : addr i b = addr i 0 + b := rfl
  have := block (addr i b)
  have := block (addr i 0)
  exact (near (valid i hi b hb) (valid i hi _ hw) (by omega) (by omega)).trans (first i hi)

private theorem tile_window {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (hm : ∀ a, m.axes.head? = some a → a.stride ≤ 16)
    (h : m.bytes cs sh = some ps) (low : ∀ p ∈ ps, sharedBase ≤ p.2 % PTX.ctaSharedWindow) :
    ∃ q, ∀ p ∈ ps, p.2 / PTX.ctaSharedWindow = q := by
  simp only [Tmap.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨a,ha,-,-,u,hg,rfl⟩ := h
  simp only [Tmap.pitch_head ha] at low ⊢
  have ⟨ok,_,_⟩ := (Option.guard_eq_some' u).mp hg
  let n (b : Axis) := (b.box + b.step - 1) / b.step
  let qs := m.axes.foldr (fun b qs => qs.flatMap fun q => (List.range (n b)).map (· :: q)) [[]]
  have pos : 0 < a.box := (of_decide_eq_true (List.all_eq_true.mp ok.2.1 a (List.mem_of_head? ha))).2
  have hn : 0 < n a := by
    have hs := ok.2.2.2.2
    rw [ha] at hs
    simp only [Option.any_some,decide_eq_true_eq] at hs
    simpa [n,hs.1] using pos
  have same := elements (count := qs.length) (sh := sh) ok hn
    (Nat.le_add_right a.stride m.pad) (by have := hm a ha; have := ok.padding ha; omega)
  dsimp only at same
  have all := same (by
    intro i hi b hb
    refine low _ (List.mem_flatMap.mpr ⟨(qs[i],i),
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),
      List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩))
  refine ⟨?_,?_⟩
  swap
  intro p hp
  obtain ⟨⟨q,i⟩,hi,he⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact all i (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)).1
    b (List.mem_range.mp hb)

private theorem rows_window {m : Tmap} {ps : List (List Int)} {sh : Nat} {out : List (Option Nat × Nat)}
    (hm : ∀ a, m.axes.head? = some a → a.stride ≤ 16) (h1 : ∀ b ∈ m.axes.tail, b.box = 1)
    (h : m.rows ps sh = some out) (low : ∀ p ∈ out, sharedBase ≤ p.2 % PTX.ctaSharedWindow) :
    ∃ q, ∀ p ∈ out, p.2 / PTX.ctaSharedWindow = q := by
  rcases rows_shared h1 h with rfl | ⟨a,ha,ok,he⟩
  · exact ⟨0, by simp⟩
  have pos : 0 < a.box := (of_decide_eq_true (List.all_eq_true.mp ok.2.1 a (List.mem_of_head? ha))).2
  have hn : 0 < (a.box + a.step - 1) / a.step := by
    have hs := ok.2.2.2.2
    rw [ha] at hs
    simp only [Option.any_some,decide_eq_true_eq] at hs
    simpa [hs.1] using pos
  have mem (p) (hp : p ∈ out) : p.2 ∈ out.map Prod.snd := List.mem_map_of_mem hp
  have back (z) (hz : z ∈ out.map Prod.snd) := List.mem_map.mp hz
  rw [he] at mem back
  have same := elements (count := ps.length * ((a.box + a.step - 1) / a.step)) (sh := sh) ok hn
    (Nat.le_add_right a.stride m.pad) (by have := hm a ha; have := ok.padding ha; omega)
  dsimp only at same
  have all := same (by
    intro i hi b hb
    obtain ⟨p,hp,e⟩ := back _
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩)
    have := low p hp
    rw [e] at this
    exact this)
  refine ⟨?_,fun p hp => ?_⟩
  swap
  obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp (mem p hp)
  obtain ⟨b,hb,e⟩ := List.mem_map.mp hz
  rw [← e]
  exact all i (List.mem_range.mp hi) b (List.mem_range.mp hb)

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {dst src a : Nat}
  {sz : Span Reg} {ps : List (Option Nat × Nat)}

private theorem window (geo : Frame ℓ d)
    (hc : (ℓ.env d c t).copies s .cluster (.sp .global) dst src ((ℓ.env d c t).tmap a) sz = some ps)
    (low : ∀ p ∈ ps, sharedBase ≤ p.2 % PTX.ctaSharedWindow) :
    ∃ q, ∀ p ∈ ps, p.2 / PTX.ctaSharedWindow = q := by
  cases sz with
  | bytes k =>
    simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hc
    obtain ⟨n,_,_,_,rfl⟩ := hc
    have ok (i) (hi : i < n % 2^32) : sharedBase ≤ (dst+i) % PTX.ctaSharedWindow :=
      low _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    refine ⟨(dst+0) / PTX.ctaSharedWindow,?_⟩
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact walk (f := fun i => dst+i) ok (by intros; omega) i (List.mem_range.mp hi)
  | tile bs =>
    simp only [Env.copies,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
    obtain ⟨bs',_,m,hmap,u,hg,_,_,h⟩ := hc
    change ℓ.maps.lookup a = some m at hmap
    rcases ((Option.guard_eq_some' u).mp hg).2.2 with l | ⟨_,l⟩
    · obtain ⟨cs,rfl⟩ := List.length_eq_one_iff.mp l
      have one : m.rows [cs] dst = m.bytes cs dst := by cases hb : m.bytes cs dst <;> simp [Tmap.rows,hb]
      rw [one] at h
      exact tile_window (geo.elements _ (lookup_mem hmap)) h low
    exact rows_window (geo.elements _ (lookup_mem hmap)) (by simpa using l) h low
  | im2col cs os =>
    simp only [Env.copies,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
    obtain ⟨_,_,_,_,m,hmap,_,_,v,hg,_,_,h⟩ := hc
    change ℓ.maps.lookup a = some m at hmap
    have hi := ((Option.guard_eq_some' v).mp hg).2.1
    exact rows_window (geo.elements _ (lookup_mem hmap)) (by simp only [Im2col.Ok] at hi; simpa using hi.2.2.2.2.2) h low

private theorem mapped_at {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) {x} (hx : x ∈ xs) : ∃ y, f x = some y := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  have ⟨len,atIdx⟩ := mapM_getElem? ok
  have hy : i < ys.length := len.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
  have e := (atIdx i).trans (List.getElem?_eq_getElem hy)
  rw [hi] at e
  exact ⟨_,e⟩

/-- Success at one recipient of a copy through a map the launch places locates every original byte, including
the bytes filled with zeros. They all come from the same shared window. -/
theorem Frame.offsets (geo : Frame ℓ d) {m : Nat} {w ad ld lf}
    (hc : (ℓ.env d c t).copies s .cluster (.sp .global) dst src ((ℓ.env d c t).tmap a) sz = some ps)
    (hd : (w, ad) ∈ (ℓ.env d c t).dests .cluster (some m))
    (hw : ((ps.partition (·.1.isSome)).1.mapM fun p => do
      (ℓ.env d c t).locate w 1 (← ad p.2)) = some ld)
    (hf : ((ps.partition (·.1.isSome)).2.mapM fun p => do
      (ℓ.env d c t).locate w 1 (← ad p.2)) = some lf) :
    (ps.map fun x => x.2 % PTX.ctaSharedWindow).Nodup := by
  have low (p) (hp : p ∈ ps) : sharedBase ≤ p.2 % PTX.ctaSharedWindow := by
    rw [List.partition_eq_filter_filter] at hw hf
    have ha : ∃ l, (do (ℓ.env d c t).locate w 1 (← ad p.2)) = some l := by
      by_cases h : p.1.isSome
      · exact mapped_at hw (List.mem_filter.mpr ⟨hp,h⟩)
      · exact mapped_at hf (List.mem_filter.mpr ⟨hp,by simp [h]⟩)
    obtain ⟨r,_,he⟩ := List.mem_map.mp hd
    obtain ⟨_,rfl⟩ := Prod.mk.inj he
    obtain ⟨_,ha⟩ := ha
    obtain ⟨_,hb,_⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨u,hg,_⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((Option.guard_eq_some' u).mp hg)
    exact geo.lower hl
  obtain ⟨q,hq⟩ := window geo hc low
  have nd := (copies geo.elements hc).map_on (f := fun n => n % PTX.ctaSharedWindow) (by
    intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rw [← Nat.mod_add_div x.2 PTX.ctaSharedWindow,← Nat.mod_add_div y.2 PTX.ctaSharedWindow,
      he,hq x hx,hq y hy])
  simpa only [List.map_map,Function.comp_def] using nd

end Lachesis.Exist.Cluster
