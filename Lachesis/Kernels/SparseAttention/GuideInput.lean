import Kernels.SparseAttention.Global
import Kernels.SparseAttention.GuideWord

/-! # The guide can follow every length or index read

At a noncoherent read, the bytes belong to a written input buffer
and cannot have been written by any instruction in the launch. -/

namespace Lachesis.SparseAttention.History
open Front CLC

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m p n w a i j r : Nat} {cs : List Call} {q : Tree} {b : Arr}

private theorem returned (A : CLC.Started H H.start) {v : Val} {e : H.E}
    (kind : b ∈ [Arr.ids,.len,.q,.kv])
    (given : k.Written (b.addr k) (b.size k))
    (lo : b.addr k ≤ a) (hi : a+w ≤ b.addr k+b.size k)
    (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨(List.range w).map (fun y => Box.hostAt k (a+y)),.nc v⟩))
    (x : Nat) : ∃ y, k.Holds a w y ∧ v.loaded w x = y % 256^w := by
  obtain ⟨y,hy⟩ := KLaunch.Written.holds given lo hi
  obtain ⟨z,hz,eq⟩ := nc_holds H.graph H.ok H.setup.admits he (q := a) (a := y)
    (by
      intro j l hl
      simp only [List.getElem?_map,Option.map_eq_some_iff,List.getElem?_eq_some_iff,
        List.length_range,List.getElem_range] at hl
      obtain ⟨_,⟨_,rfl⟩,rfl⟩ := hl
      exact Box.buffer H.setup (KLaunch.Written.buffer given) (by omega))
    (by rwa [List.length_map,List.length_range]) (by
      intro z l hrf
      obtain ⟨hw,_,hl,hr⟩ := H.ok.wf.rf_wf z l e hrf
      simp only [Exec.In,Exec.fp,he,Ev.fp,List.mem_map,List.mem_range] at hr
      obtain ⟨y,hy,rfl⟩ := hr
      exact inputs A b kind _ (by omega) _ hw hl)
  refine ⟨y,hy,?_⟩
  rw [List.length_map,List.length_range] at eq
  rw [hz,Val.loaded,show 2 ^ (8*w) = 256^w by rw [pow_mul]; rfl]
  exact eq

private theorem Ready.nc (A : CLC.Started H H.start) {xs : Nat → Nat}
    (kind : b ∈ [Arr.ids,.len,.q,.kv]) (given : k.Written (b.addr k) (b.size k))
    (lo : b.addr k ≤ a) (hi : a+w*n ≤ b.addr k+b.size k)
    (value : ∀ j < n, ∀ y, k.Holds (a+j*w) w y → y % 256^w = xs j)
    (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.nc w (wordsAt k a w n) xs q) := by
  refine solo rfl ?_ ?_ (fun _ _ => more)
  · intro x hx
    have e : x.recd = ⟨[(wordsAt k a w n).zipIdx.map fun (l,j) =>
        .acc ⟨l,.nc (x.told.own j)⟩],[]⟩ := hx.2.2.2
    rw [e]
    exact plain_nc _ _
  · intro low i x h here j hj
    have e : x.recd = ⟨[(wordsAt k a w n).zipIdx.map fun (l,j) =>
        .acc ⟨l,.nc (x.told.own j)⟩],[]⟩ := h.node.2.2.2
    have lt : j < n := by simpa [wordsAt] using hj
    have bound := Nat.mul_le_mul_right w (show j+1 ≤ n from lt)
    rw [Nat.add_one_mul,Nat.mul_comm n] at bound
    obtain ⟨u,hu⟩ := here i le_rfl (p := 0) (q := j)
      (z := .acc ⟨(List.range w).map (fun y => Box.hostAt k (a+j*w+y)),.nc (x.told.own j)⟩)
      (by
        rw [own_at h.hr,e]
        simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,
          List.getElem?_zipIdx,wordsAt,List.getElem?_range lt,Option.map_some,Nat.zero_add])
    obtain ⟨y,hy,eq⟩ := returned A kind given (by omega) (by omega) hu (x.pick.num j)
    exact eq.trans (value j lt y hy)

theorem Ready.length (A : CLC.Started H H.start) (hr : r < rows k)
    (more : H.Ready t m p cs q) : H.Ready t m p cs (Tree.length k r q) := by
  refine nc A (b := .len) (by decide) H.setup.host.counts (by omega) ?_ ?_ more
  · simp only [Arr.size]; omega
  intro j hj y hy
  obtain rfl : j = 0 := by omega
  exact one_word H.setup hy

theorem Ready.slots (A : CLC.Started H H.start) (hr : r < rows k) (hi : i+n ≤ 2048)
    (more : H.Ready t m p cs q) : H.Ready t m p cs (Tree.slots k r i n q) := by
  refine nc A (b := .ids) (by decide) H.setup.host.indices (by omega) ?_ ?_ more
  · simp only [Arr.size]; omega
  intro j _ y hy
  rw [one_word H.setup hy]
  unfold slot
  congr 1; omega

theorem Ready.pairs (A : CLC.Started H H.start) (hr : r < rows k) (hi : i+8 ≤ 2048)
    (more : H.Ready t m p cs q) : H.Ready t m p cs (Tree.pairs k r i q) := by
  refine nc A (b := .ids) (by decide) H.setup.host.indices (by omega) ?_ ?_ more
  · simp only [Arr.size]; omega
  intro j _ y hy
  rw [two_words H.setup hy]
  unfold slot
  rw [show Arr.ids.addr k+4*(2048*r+i)+j*8 = Arr.ids.addr k+4*(2048*r+(i+2*j)) by omega,
    show Arr.ids.addr k+4*(2048*r+(i+2*j))+4 =
      Arr.ids.addr k+4*(2048*r+(i+2*j+1)) by omega]

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Ready.pairs
