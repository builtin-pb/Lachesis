import Kernels.FA4Causal.Turn

/-! # Global memory

The inputs are read only; the output's and the log-sum-exp's bytes are written by one tile each. -/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The block of each tile is one of the grid. -/
theorem World.Lawful.block_lt {W : World} {c c' : Nat} (hW : W.Lawful k q c') (hc : c < q.nblocks) {t : Nat} (ht : t < W.T) : W.block k c t < q.nblocks := by
  cases t with
  | zero => exact hc
  | succ t =>
    obtain ⟨c', h1, h2⟩ := hW.yes t ht
    change ((clcAnswer k.clusters (W.resp t)).bind id).getD 0 < _; rw [h2]; exact h1

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' m n p p' c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

theorem lawful (h : (runs t)[i]? = some r) : (wld runs t).Lawful k q t.1 := world_lawful W.set W.V.sched t (fun h0 => by rw [h0] at h; cases h)
theorem blk (h : (runs t)[i]? = some r) {t0 : Nat} (ht : t0 < (wld runs t).T) : (wld runs t).block k t.1 t0 < q.nblocks := (W.lawful h).block_lt (W.set.cta t) ht
theorem data (h : Came P ts F' t i x) (hd : isData x.act = true) : Data_ k q t.1 (wld runs t) (wp t) (ln t) x.place x.act := ((data_all (W.wp_lt t)).all _ (W.ent h)).all hd

/-- A byte of the output, of the log-sum-exp. -/
def OutByte (k : KLaunch) (q : Call) (l : Loc) : Prop := ∃ a, k.allocLoc 1 a = some l ∧ (q.out ≤ a ∧ a < q.out + q.outSize ∨ q.lse ≤ a ∧ a < q.lse + q.lseSize)
/-- A byte of an input that the kernel reads. -/
def InByte (k : KLaunch) (q : Call) (l : Loc) : Prop := ∃ (y : Input) (r h b o : Nat), r < q.rows y ∧ h < q.heads ∧ b < q.batches ∧ o < 2 * q.cols y ∧ k.allocLoc 1 (q.rowAt y r h b + o) = some l

omit W in
theorem in_out (hs : Setup k d q) (h : InByte k q l) : ¬OutByte k q l := by
  obtain ⟨y, r, h, b, o, h1, h2, h3, h4, h5⟩ := h
  rintro ⟨a, h6, h7⟩
  obtain rfl := allocLoc_inj h5 h6
  obtain ⟨a1, a2⟩ := hs.host.outputs.2.2.2.2 y r h1 h h2 b h3
  unfold Apart at a1 a2; omega
omit W in
theorem in_num (hs : Setup k d q) (h : InByte k q l) : ∃ n, k.init d l = .num n := by
  obtain ⟨y, r, h, b, o, h1, h2, h3, h4, h5⟩ := h
  have hw := hs.host.inputs y r h1 h h2 b h3
  have h6 := hw.init hs.admits (x := q.rowAt y r h b + o) ⟨by omega, by omega⟩ h5
  obtain ⟨a, A, hA, -, -, rfl⟩ := allocLoc_byte h5
  revert h6
  simp only [KLaunch.init, Loc.init]
  split
  · exact fun _ => ⟨_, rfl⟩
  · exact fun h => (h rfl).elim

omit W in
theorem nest {a A b B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

/-- What writes global memory writes the output or the log-sum-exp. -/
theorem out_of (hw : H.Writes e) (hi : ¬H.IsInit e) (hl : H.In e l) {n o : Nat} (hh : l = .heap n o) : OutByte k q l := by
  have nb {c' o' n' : Nat} (h : l ∈ by_ c' o' n') : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [hh, sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr j y =>
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.Writes, Exec.acc?, hev] at hw ⊢
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
    rcases W.evo hev with ⟨x, i, rfl, D, hA⟩ | ⟨⟨v, h⟩, -, -⟩ | h | h
    · obtain ⟨⟨r, hs⟩, -⟩ := D
      have hD := W.data hs.came
      generalize hx : x.act = a at hA hD
      cases hA with
      | stl hg =>
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl'
        have hj4 : j' < 4 := by have h1 := (List.getElem?_eq_some_iff.1 hj').1; have h2 := hg.1; change j' < List.length _ at h1; exact h2 ▸ h1
        have ha := hg.2 j' l hj'
        have hD := hD rfl
        generalize x.place = pl at hD
        cases hD with
        | @lse t0 u hw0 ht hu hr =>
          have hL := W.blk hs.rec_ ht
          refine ⟨_, ha, .inr ⟨by omega, ?_⟩⟩
          have h1 := nest (tileB_lt W.set hL) (tileH_lt (L := (wld runs t).block k t.1 t0) W.set)
          have h2 := nest h1 hr
          unfold Call.lseSize
          calc _ < q.lse + 4 * (q.batches * q.heads * q.queries) := by omega
            _ = _ := by ring
      | meetA | meetW | barA | barW | wg | room | relinq | free => rw [hh] at hl'; simp at hl'
      | grant | freeCells => obtain ⟨_, _, h⟩ := mem_cells hl'; rw [hh] at h; cases h
      | _ => exact (nb hl').elim
    · rw [h] at hw'; cases hw'
    · rw [h] at hl'; cases hl'
    · obtain ⟨_, _, _, h⟩ := h l hl'; rw [hh] at h; cases h
  | unit i0 b' =>
    have hl' : l ∈ b'.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have hw' : b'.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
    rcases W.evu hev with ⟨t, x, i, j, op, b, hK⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h l hl'; rw [hh] at h; cases h
    have hlb : l ∈ b.fp := hK.fp ▸ hl'
    have hwb : b.op.writes = true := hK.writes ▸ hw'
    obtain ⟨⟨r, hs⟩, -⟩ := hK.issue
    have hD := W.data hs.came
    have hA := hK.acc
    generalize hx : x.act = a at hA hD
    cases hA with
    | loadR | storeR | tcld => cases hwb
    | loadW hm => exact (nb ((hm.whole l).1 (.inl hlb))).elim
    | loadZ hm => exact (nb ((hm.whole l).1 (.inr hlb))).elim
    | loadS | commit | askW | askS => exact (nb hlb).elim
    | tcst => have := List.mem_singleton.1 hlb; rw [hh] at this; cases this
    | scores hU ha | sums hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩ <;> first | (cases hwb; done) | skip
      obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [hh] at h; cases h
    | storeW hm =>
      obtain ⟨r0, e0, y0, h1, h2, h3, h4, h5, h6, h7⟩ := (hm.place l).1 hlb
      have hD := hD rfl
      generalize x.place = pl at hD
      cases hD with
      | @store t0 u v hw0 ht hu hv =>
        have hL := W.blk hs.rec_ ht
        refine ⟨_, h7, .inl ⟨by unfold outB; omega, ?_⟩⟩
        have h8 := nest (nest (nest (tileB_lt W.set hL) h4) (tileH_lt (L := (wld runs t).block k t.1 t0) W.set)) h5
        unfold outB Call.outSize
        calc _ < q.out + 2 * (q.batches * q.queries * q.heads * q.dimV) := by omega
          _ = _ := by ring

/-- **An input's byte is what the host wrote**, whoever reads it. -/
theorem in_reads (hl : InByte k q l) (hrf : H.rf w l e) : ∃ n, H.wv w = .num n ∧ k.init d l = .num n ∧ H.fp w = [l] := by
  obtain ⟨hw, -, h1, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hh : ∃ n o, l = .heap n o := by
    obtain ⟨y, r, h, b, o, -, -, -, -, h5⟩ := hl
    obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h5; exact ⟨_, _, h⟩
  obtain ⟨n, o, hh⟩ := hh
  have hi : H.IsInit w := by
    by_contra hi
    exact in_out W.set hl (W.out_of hw hi h1 hh)
  obtain ⟨l', v, hv⟩ := hi
  obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, hv] using h1
  obtain ⟨n, hn⟩ := in_num W.set hl
  have : v = k.init d l := W.he.initial_value hv
  exact ⟨n, by simp [Exec.wv, hv, this, hn], hn, by simp [Exec.fp, hv]⟩
end Play
end Lachesis.FA4Causal
