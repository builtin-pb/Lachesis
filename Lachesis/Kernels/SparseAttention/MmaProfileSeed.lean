import Kernels.SparseAttention.MmaProfileReads

/-! # The seed of every PV chain

The vote and the store address determine the source cell for each
feature. Neighboring scaled words come from one recorded packed
multiplication; the choice of its witness is shared across the strip. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {r p I j b h e u z : Nat}
    {w : Profile t (runs t) r p I} {M : Events X w} {F : Soft.Family k runs t.1 r I}

structure Scaled {c : Fin k.nctas} (F : Soft.Family k runs c r I) where
  before : Nat → Nat → Nat → Nat → Nat → Nat
  pairs : Nat → Nat → Nat → Nat → Nat → Nat
  strip : ∀ j < tiles k r, 0 < j → ∀ b < 2, ∀ h < 64,
    let s := (F.lane b h).stage j
    s.tile.moves = true → ∀ u < 8,
      Scale.Strip (F.thread b h) s.tile.lane.factor u (s.m+7+4*u) (Soft.oldPV j+6+5*u)
        s.send.items (before j b h u) (pairs j b h u)

theorem scaled {c : Fin k.nctas} (F : Soft.Family k runs c r I) : Nonempty (Scaled F) := by
  choose! before pairs strip using fun j hj (nz : 0 < j) b hb h hh yes u hu =>
    ((F.valid b hb h hh).steps j hj).handoff.scale ⟨Nat.ne_of_gt nz,yes⟩ u hu
  exact ⟨before,pairs,strip⟩

def Events.seed (M : Events X w) (S : Scaled F) (j h e : Nat) :=
  let b := e/128%2
  if j = 0 then 0
  else if ((F.lane b h).stage j).tile.moves then Scale.word (S.pairs j b h (cellCol e/32)) (e%32)
  else M.acc (j-1) h e

namespace Paired

theorem scaled_input (ord : Paired M F) (S : Scaled F)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hj : j < tiles k r) (nz : 0 < j) (hb : b < 2) (hh : h < 64)
    (yes : ((F.lane b h).stage j).tile.moves = true) (hu : u < 8)
    (he : e < 512) (own : e/128%2 = b) (whereAt : cellCol e/32 = u) :
    S.before j b h u (e%32) = M.acc (j-1) h e ∧
      M.seed S j h e = Scale.word (S.pairs j b h u) (e%32) := by
  have who := F.index b hb h hh
  have st := S.strip j hj nz b hb h hh yes u hu
  constructor
  · refine st.input exe ha (by omega) whereAt ?_
    intro x hx
    have feed := (ord.scale _ hj nz _ hb _ hh yes e he own).1
    rw [whereAt] at feed
    have src := feed.acc (by omega) he (F.block b hb h hh) ((F.valid _ hb _ hh).steps _ hj).send hx (e%32)
    rw [show (F.thread b h).2.val%64 = h by omega] at src ⊢
    exact src
  · dsimp only [Events.seed]
    rw [own,ite_eq_right (Nat.ne_of_gt nz),ite_eq_left yes,whereAt]

theorem seed (ord : Paired M F) (S : Scaled F) (exe : (k.prog d).Executes runs X)
    (hj : j < tiles k r) (hu : u < 2) (nz : 0 < j) :
    Seed X ((M.values j u 0).event 2) t.1 u (M.seed S j) := by
  intro h hh z hz
  let e := 256*u+z
  let b := e/128%2
  have he : e < 512 := by unfold e; omega
  have hb : b < 2 := by unfold b; omega
  have col : cellCol e = 128*u+z%128 := by unfold cellCol e; omega
  have side : b = z/128 := by unfold b e; omega
  have bank : e/256 = u := by unfold e; omega
  have idx : e%256 = z := by unfold e; omega
  have who : (F.thread b h).2.val = h+64*b := by rw [F.index _ hb _ hh]; omega
  have cta := F.block _ hb _ hh
  change Supplied X _ _ _ _ (M.seed S j h e) ∨ Supplied X _ _ _ _ (M.seed S j h e)
  dsimp only [Events.seed]
  rw [ite_eq_right (Nat.ne_of_gt nz)]
  by_cases yes : ((F.lane b h).stage j).tile.moves = true
  · rw [ite_eq_left yes]
    have us : cellCol e/32 < 8 := by unfold cellCol; omega
    have store := (S.strip j hj nz b hb h hh yes _ us).seed (e := e) exe
      ((F.valid _ hb _ hh).steps _ hj).send rfl (rd := M.start j e) (by
        intro wr issue ev write
        obtain ⟨order,last⟩ := (ord.scale _ hj nz _ hb _ hh yes e he rfl).2 wr issue _ ev write
        refine ⟨order,fun y hw hn overlap ne => ?_⟩
        obtain ⟨l,hit,inW⟩ := overlap
        rw [Exec.In,Exec.fp,write,List.mem_singleton] at inW
        exact last y hw (inW ▸ hit) hn ne)
    change Supplied X ((M.values j (e/256) 0).event 2)
      (.cell (F.thread b h).1 (F.thread b h).2 (cellCol e))
      [.cell (F.thread b h).1 (F.thread b h).2 (cellCol e)] 0 _ at store
    have place : Loc.cell (F.thread b h).1 (F.thread b h).2 (cellCol e) =
        Loc.cell t.1 (h+64*(z/128)) (128*u+z%128) := by rw [cta,who,col,side]
    rw [place,bank] at store
    exact .inr store
  · rw [ite_eq_right yes]
    have seen := ord.keep j hj nz h hh e he (Bool.eq_false_iff.mpr yes)
    obtain ⟨issue,N,ev,parts⟩ := M.source (by omega : j-1 < tiles k r) he
    have source : Supplied X (M.start j e) (.cell t.1 (h+64*b) (cellCol e))
        (dst t.1 (128*(e/256)) 256) (256*h+e%256) (M.acc (j-1) h e) :=
      ⟨_,_,_,ev,parts h,seen⟩
    rw [Events.start,bank,col,idx,side] at source
    exact .inl source

end Paired
end Lachesis.SparseAttention.Mma
