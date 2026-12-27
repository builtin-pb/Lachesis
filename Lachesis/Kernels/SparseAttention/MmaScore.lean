import Kernels.SparseAttention.MmaRegs

/-! # The two halves of a QK issue, PCs 2635–2742 -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


def Tree.keyBlock (c s e u : Nat) (q : Tree) : Tree :=
  let o := 229488 + 16*s + 8*u
  arrive c o e 0 32768 <| wait c o (e+1) <| fence .tcAfter <|
    (List.range 8).foldr (fun l => qk c s (2+8*u+l)) q

def Tree.keys (c s e : Nat) (q : Tree) : Tree :=
  keyBlock c s e 0 <| keyBlock c s e 1 <| commit c (229432+8*s) e q

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m s p i j N e : Nat} {q : Tree}

theorem keys (h : Setup k d) (hs : s < 3)
    (cont : Walk (env k d t) n 2743 m (turn k p i j N) q) :
    Walk (env k d t) (n+108) 2635 m ((2848,s)::(2846,e)::turn k p i j N)
      (Tree.keys t.1 s e q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl (a_low (k := 1) (y := 1) rfl (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (16*s)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229488+16*s+8*0)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl (by unfold smBytes; omega) fun _ => ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl (by unfold smBytes; omega) (response_phase e) ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 2) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.unpack T rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 3) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 4) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 5) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 6) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 7) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 8) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 9) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229488+16*s+8*1)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine arrive h rfl rfl (.inl rfl) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl (by unfold smBytes; omega) fun _ => ?_
  refine wait h rfl rfl (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl (by unfold smBytes; omega) (response_phase e) ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 10) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.unpack T rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 11) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 12) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 13) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 14) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 15) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 16) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 17) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl hs (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229432+8*s)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine commit h rfl rfl (by rcases stages hs with rfl|rfl|rfl <;> rfl) (by unfold smBytes; omega) ?_
  exact Go.sel (b' := turn k p i j N) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ cont

end Walk
end Lachesis.SparseAttention
