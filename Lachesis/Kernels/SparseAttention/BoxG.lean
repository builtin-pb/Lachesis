import Kernels.SparseAttention.BoxRows
import Kernels.SparseAttention.BoxMove
import Kernels.SparseAttention.Sync

/-! # A gather step in an elected issuer's walk -/

namespace Lachesis.SparseAttention
open Front Flow Box

def Tree.gather (k : KLaunch) (c r t s u g i phase : Nat) : Tree → Tree :=
  let yes := (indices 4 64).filter (Box.live k r t u g)
  let no := (indices 4 64).filter fun j => !Box.live k r t u g j
  Tree.record (some (.arrive (target s i) phase (seat u g i))) fun w =>
    tileRec (yes.map fun j => hostAt k (fetched k r t u g i j))
      (yes.map fun j => sm c (landed s u g i j)) (mb c (target s i))
      (no.map fun j => sm c (landed s u g i j)) 512 (w.unit 0 1) (w.unit 0 2)

theorem Walk.gather {k : KLaunch} {d : KDecoded} {th : Thread k}
    {r t s u g i phase n pc m : Nat} {b : Regs} {q : Tree}
    {dst src x a b₁ c d₁ bar : Src Nat}
    (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.cpBulk (.sp .shared) (.sp .global) dst src
      (.tile [[x,a],[x,b₁],[x,c],[x,d₁]]) (some bar) none false))
    (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (hd : opd 0 b dst = some (adr (start s u g i))) (hm : opd 0 b src = some (place 1152))
    (hbar : opd 0 b bar = some (adr (target s i))) (hx : opd 0 b x = some (64*i))
    (h0 : opd 0 b a = some (source k r t u g 0))
    (h1 : opd 0 b b₁ = some (source k r t u g 1))
    (h2 : opd 0 b c = some (source k r t u g 2))
    (h3 : opd 0 b d₁ = some (source k r t u g 3))
    (cont : Walk (env k d th) n (pc+1) m b q) :
    Walk (env k d th) (n+1) pc m b (Tree.gather k th.1 r t s u g i phase q) := by
  refine record H (after := fun _ _ st => st.adv) hp hc ?_ (fun _ _ _ h => ⟨_,h.next,cont⟩)
  intro st h w v
  have T := H.ofText th
  have hd := h.kn.opd T hd
  have hm := h.kn.opd T hm
  have hbar := h.kn.opd T hbar
  have hx := h.kn.opd T hx
  have h0 := h.kn.opd T h0
  have h1 := h.kn.opd T h1
  have h2 := h.kn.opd T h2
  have h3 := h.kn.opd T h3
  have mx := lookup H th 3
  change (env k d th).tmap (place 1152) = some _ at mx
  have cs : toInt 32 (64*i) = ((64*i : Nat) : Int) := by
    unfold toInt; rw [Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  obtain ⟨ls,ld,lf⟩ := partition (P := Box.live k r t u g) (A := fetched k r t u g i)
    (B := landed s u g i) (js := indices 4 64) H (.inl rfl)
    (fun _ hq hv => gather_in H th hi hq hv) (fun _ hq => gather_bound hs hu hg hi hq)
  have step := Box.load (bs := [[x,a],[x,b₁],[x,c],[x,d₁]]) H (.inl rfl) hd hm hbar
    (by simp [hx,h0,h1,h2,h3]) (cs := coords k r t u g i)
    (by simp only [List.mapM_cons,List.mapM_nil,hx,h0,h1,h2,h3,Option.map_some,cs,
          Option.bind_eq_bind,Option.bind_some,Option.pure_def]; rfl)
    mx (valid H th 3).2 rfl (.inr rfl) (start_ok hs hu hg hi) (target_ok hs hi)
    (gather_rows H hi) ls ld lf w v
  rw [gather_credit] at step
  exact step

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.gather
