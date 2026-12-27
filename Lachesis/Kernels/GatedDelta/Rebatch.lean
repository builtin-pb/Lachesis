import Kernels.GatedDelta.Spec

/-! # Moving a prompt between two launches

The row functions in the recurrence need only agree on 128 columns. Past that point they may name bytes of the next head or of another prompt. Keep the same witnesses for every rounding choice.
-/

namespace Lachesis.GatedDelta
open Front

/-- The eight 16-term products read exactly the specified row. -/
private theorem Product.row {a b a' b' : Nat → Nat} {z w : Nat}
    (p : Product .tc 16 8 a b z w) (ha : ∀ j < 128, a j = a' j) (hb : ∀ j < 128, b j = b' j) :
    Product .tc 16 8 a' b' z w := by
  obtain ⟨r, h0, h8, hr⟩ := p
  refine ⟨r, h0, h8, fun t ht => ⟨(hr t ht).1, fun v hv => (hr t ht).2 v ?_⟩⟩
  rw [← hv]
  congr 1
  · refine Subtype.ext ?_
    change List.map _ _ = List.map _ _
    exact List.map_congr_left fun e he => ha _ (by have := List.mem_range.1 he; omega)
  · refine Subtype.ext ?_
    change List.map _ _ = List.map _ _
    exact List.map_congr_left fun e he => hb _ (by have := List.mem_range.1 he; omega)

private theorem Chunk.rows {s : Nat} {Q K V Q' K' V' S O S' : Mat} {g β : Nat → Nat}
    (p : Chunk s Q K V g β S O S')
    (hq : ∀ i, ∀ d < 128, Q i d = Q' i d) (hk : ∀ i, ∀ d < 128, K i d = K' i d)
    (hv : ∀ i, ∀ d < 128, V i d = V' i d) : Chunk s Q' K' V' g β S O S' := by
  obtain ⟨L, G, A, W, H, R, X, D, decay, scan, ⟨M, U, inv, wt⟩, init, dec, res, cor, out, st⟩ := p
  refine ⟨L, G, A, W, H, R, X, D, decay, scan, ⟨M, U, inv, ?_⟩, init, dec, ?_, cor, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨t, kk, qk, u, v, ht, hkk, hm, hqk, rest⟩ := wt i hi j hj
    exact ⟨t, kk, qk, u, v, ht, hkk.row (hk i) (hk j), hm, hqk.row (hq i) (hk j), rest⟩
  · intro i hi e he
    rw [← hv i e he]
    obtain ⟨k, a, b, hp, rest⟩ := res i hi e he
    exact ⟨k, a, b, hp.row (fun _ _ => rfl) (hk i), rest⟩
  · intro i hi e he
    obtain ⟨q, a, b, c, hp, rest⟩ := out i hi e he
    exact ⟨q, a, b, c, hp.row (fun _ _ => rfl) (hq i), rest⟩
  · intro e he d hd
    have eK : (fun j => K' j d) = (fun j => K j d) := funext fun j => (hk j d hd).symm
    rw [eK]
    exact st e he d hd

/-- Equal prompt rows and input state allow the same sequence of chunk transitions. -/
theorem SamePrompt.transfer {k k' : KLaunch} {b b' h : Nat} {O S : Mat}
    (hp : SamePrompt k b k' b') (hh : h < 32) (hr : Recurrence k b h O S) :
    Recurrence k' b' h O S := by
  dsimp only [SamePrompt] at hp
  obtain ⟨hlen, hs, hq, hk, hv, hg, hb, hi⟩ := hp
  dsimp only [Recurrence] at hr ⊢
  rw [← hlen, ← hs]
  obtain ⟨st, init, step, last⟩ := hr
  refine ⟨st, fun e he d hd => (init e he d hd).trans (hi h hh e he d hd), ?_, last⟩
  intro c hc
  let n := start k (b + 1) - start k b
  have scalar (x : Arr) (pad : Nat)
      (ha : ∀ i < n, ∀ j < 32, k.word (x.addr k + 4 * ((start k b + i) * 32 + j)) =
        k'.word (x.addr k' + 4 * ((start k' b' + i) * 32 + j))) :
      (fun i => if 64 * c + i < n then k'.word (x.addr k' + 4 * (32 * (start k' b' + (64 * c + i)) + h)) else pad) =
      (fun i => if 64 * c + i < n then k.word (x.addr k + 4 * (32 * (start k b + (64 * c + i)) + h)) else pad) := by
    funext i
    split
    · next hit => simpa only [Nat.mul_comm 32] using (ha _ hit h hh).symm
    · rfl
  rw [scalar .gate 0x3f800000 hg, scalar .beta 0 hb]
  have row (x : Arr) (m j : Nat) (hj : j < m)
      (ha : ∀ i < n, ∀ l < m * 64, k.word (x.addr k + 4 * ((start k b + i) * (m * 64) + l)) =
        k'.word (x.addr k' + 4 * ((start k' b' + i) * (m * 64) + l))) (i d : Nat) (hd : d < 128) :
      (if i < n then (k.word (x.addr k + 256 * (m * (start k b + i) + j) + 4 * (d / 2))).field (2 * (d % 2)) 2 else 0) =
      (if i < n then (k'.word (x.addr k' + 256 * (m * (start k' b' + i) + j) + 4 * (d / 2))).field (2 * (d % 2)) 2 else 0) := by
    split
    · next hit =>
      have eq := ha i hit (j * 64 + d / 2) (by omega)
      have off (u a : Nat) : u + 256 * (m * a + j) + 4 * (d / 2) =
          u + 4 * (a * (m * 64) + (j * 64 + d / 2)) := by
        rw [← Nat.mul_assoc a m 64, Nat.mul_comm a m]
        omega
      rw [off, off, eq]
    · rfl
  exact (step c hc).rows (fun i => row .q 16 _ (by omega) hq (64 * c + i))
    (fun i => row .key 16 _ (by omega) hk (64 * c + i)) (fun i => row .v 32 h hh hv (64 * c + i))

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.SamePrompt.transfer
