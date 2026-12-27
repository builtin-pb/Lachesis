import Kernels.SparseAttention.MmaProfileOrder

/-! # Reading the final packed write of each product chain -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t lane : Thread k} {r p I j b h e z off col : Nat}
    {w : Profile t (runs t) r p I} {M : Events X w} {F : Soft.Family k runs t.1 r I}
    {xs : List Tree.Item} {pos : Nat → Nat} {x : Tree.Item}

theorem Events.source (M : Events X w) (hj : j < tiles k r) (he : e < 512) :
    ∃ u N, X.ev (M.result j e) = .unit u ⟨dst t.1 (128*(e/256)) 256,.write .weak N⟩ ∧
      ∀ h, bits N (32*(256*h+e%256)) 32 = M.acc j h e := by
  have ev := (M.pv j hj (e/256) (by omega) 3 (by decide)).result
  have yes : (j != 0 || (3 : Nat) != 0) = true := by simp
  rw [Events.result,←yes]
  exact ⟨_,_,ev,fun _ => rfl⟩

theorem ToLoad.acc (h : ToLoad X (Seen X) (M.result j e) lane (pos off) col)
    (hj : j < tiles k r) (he : e < 512) (cta : lane.1 = t.1)
    (placed : Tree.Positions (runs lane) xs pos) (atX : xs[off]? = some x) (z : Nat) :
    Feed X runs lane x z (.cell lane.1 lane.2 col)
      (dst lane.1 (128*(e/256)) 256) (256*(lane.2.val%64)+e%256) (M.acc j (lane.2.val%64) e) := by
  refine ⟨pos off,placed.hit atX,fun rd u hu read => ?_⟩
  obtain ⟨a,N,ev,part⟩ := M.source hj he
  rw [←cta] at ev
  exact ⟨_,_,_,ev,part _,h rd u _ hu read⟩

theorem Paired.score_read (ord : Paired M F) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hj : j < tiles k r) (hb : b < 2) (hh : h < 64) :
    let a := ((F.lane b h).stage j).tile
    ∀ l < 64, (if l/32 = b then a.own (l%32) else a.sent (l%32)) = M.score j b h l := by
  let a := (F.lane b h).stage j
  have step := (F.valid _ hb _ hh).steps _ hj
  have block : (F.thread b h).1 = t.1 := F.block _ hb _ hh
  have who : (F.thread b h).2.val = 64*b+h := F.index _ hb _ hh
  have side : (F.thread b h).2.val/64 = b := by omega
  have head : (F.thread b h).2.val%64 = h := by omega
  have seen : ∀ l < 64, (if l/32 = (F.thread b h).2.val/64 then a.tile.own (l%32) else a.tile.sent (l%32)) =
      M.score j b h l := by
    refine step.sites.fetch.partialScores exe ha (by unfold wp; omega) ?_
    intro u hu x hx z hz
    refine ⟨a.body.pos (4+u),step.body.hit hx,fun rd issue hd read => ?_⟩
    have relation := ord.score j hj b hb h hh (32*u+z) (by omega)
    rw [show (32*u+z)/32 = u by omega] at relation
    have ev := (M.qk j hj 17 (by decide)).result
    rw [←block] at ev
    refine ⟨_,_,_,ev,?_,relation rd issue _ hd read⟩
    rw [head,side]
    rfl
  rw [side] at seen
  exact seen

theorem Paired.output_read (ord : Paired M F) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hb : b < 2) (hh : h < 64) :
    let a := (F.lane b h).last
    ∀ e < 512, e/128%2 = b → ∃ y,
      G .mul [if a.live then M.acc (tiles k r-1) h e else 0,Output.factor a.live a.recip] y ∧
        Half y (Output.result F.vectors h e) := by
  have block : (F.thread b h).1 = t.1 := F.block _ hb _ hh
  have who : (F.thread b h).2.val = 64*b+h := F.index _ hb _ hh
  have side : (F.thread b h).2.val/64 = b := by omega
  have head : (F.thread b h).2.val%64 = h := by omega
  have last : tiles k r-1 < tiles k r := by have := two_le_tiles k r; omega
  have facts := F.valid _ hb _ hh
  apply Output.normalize (acc := M.acc (tiles k r-1) h) (live := (F.lane b h).last.live)
  intro j hj
  have norm := (facts.outSites.batches _ hj).normalized exe ha (by omega) hj (M.acc (tiles k r-1) h)
  rw [side] at norm
  apply norm
  intro yes x hx z hz
  have fed := (ord.output _ hb _ hh yes j hj z hz).acc last (by have := Output.strip_lt hb hj; omega) block facts.output hx z
  rw [head] at fed
  dsimp only
  rw [head]
  exact fed

end Lachesis.SparseAttention.Mma
