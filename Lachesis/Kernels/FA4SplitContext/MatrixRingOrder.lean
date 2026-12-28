import Kernels.FA4SplitContext.MatrixRingReader
import Kernels.FA4SplitContext.Units

/-! # Which earlier K,V actions are present at a given execution cut? -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d l m n : Nat}
  {R : Reader H B t} {e z w : H.E}

theorem exchange (R : Reader H B t) (hk : k<2*Soft.size B) :
    (∃ pc, (working c p f t B.b)[base c p t B.b+takeKV (Soft.size B-1) k]?=
        some (observe pc (shared t.2.1.val (fullOff k) 8) (Phase.odd .parity (consumer k)))) ∧
    (∃ pc, (working c p f t B.b)[base c p t B.b+giveKV (Soft.size B-1) k]?=
        some (signal pc t.2.1.val (emptyOff k))) := by
  obtain ⟨⟨a,wa⟩,⟨b,wb⟩⟩ := Index.exchange_at (S.prog.env t) t.2.1.val
    (n:=Soft.size B-1) (k:=k) (by have := R.length; omega)
  exact ⟨⟨a,R.get wa⟩,⟨b,R.get wb⟩⟩

theorem Took.unique (a : R.Took k e) (b : R.Took k w) : e=w := by
  obtain ⟨_,_,aa⟩ := a
  obtain ⟨_,_,bb⟩ := b
  exact aa.same bb

theorem Gave.unique (a : R.Gave k e) (b : R.Gave k w) : e=w := by
  obtain ⟨_,_,_,aa⟩ := a
  obtain ⟨_,_,_,bb⟩ := b
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  exact inj ((aa.locate hn).trans (bb.locate hn).symm)

theorem Gave.same (a : R.Gave k e) (b : R.Gave j e) : k=j := by
  obtain ⟨_,_,_,aa⟩ := a
  obtain ⟨_,_,_,bb⟩ := b
  have key := (Event.unit.inj (aa.event.symm.trans bb.event)).1
  have left := aa.issuer
  rw [key] at left
  have num := left.symm.trans bb.issuer
  have num := (Prod.mk.inj (Event.own.inj num).2.1).2
  exact (Index.giveKV_mono _).injective (R.strict.injective num)

theorem prior_take (pt : Combine.Point R.path i (base c p t B.b+j))
    {y} (ev : H.X.ev z=.own t (t,i) l y)
    (hk : k<2*Soft.size B) (lt : takeKV (Soft.size B-1) k < j) :
    ∃ e, R.Took k e := by
  obtain ⟨pc,get⟩ := (R.exchange hk).1
  obtain ⟨before,_,hr,⟨v,w,rfl⟩,_⟩ := pt.prior (Nat.add_lt_add_left lt _) get
  obtain ⟨q,he⟩ := H.earlier ev (.inl before) (n:=1) (j:=0)
    (z:=.acc ⟨shared t.2.1.val (fullOff k) 8,
      .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity (consumer k)))) w⟩)
    (by rw [ownAt,hr] <;> rfl)
  exact ⟨q,by unfold Done;unfold Combine.Point at pt;omega,w,he,by rw [pos,hr] <;> rfl⟩

theorem Gave.took (a : R.Gave k e) (hk : k<2*Soft.size B) :
    ∃ q, R.Took k q := by
  obtain ⟨done,_,_,post⟩ := a
  exact prior_take (.inl ⟨done,rfl⟩) post.issuer hk (Index.take_give _ _)

theorem Took.previous (a : R.Took k e) (hk : k<2*Soft.size B) (lt : j<k) :
    ∃ q, R.Took j q := by
  obtain ⟨done,_,wait⟩ := a
  exact prior_take (.inl ⟨done,rfl⟩) wait.event (lt.trans hk) (Index.takeKV_mono _ lt)

theorem Gave.prior (a : R.Gave k e) (hk : k<2*Soft.size B) (lo : 4≤k) :
    ∃ q, R.Took (k-4) q := by
  obtain ⟨_,wait⟩ := a.took hk
  exact wait.previous hk (by omega)

theorem prior_give (pt : Combine.Point R.path i (base c p t B.b+j))
    {y} (ev : H.X.ev z=.own t (t,i) l y) (U : H.Units)
    (hk : k<2*Soft.size B) (lt : giveKV (Soft.size B-1) k < j) :
    ∃ e, R.Gave k e := by
  obtain ⟨pc,get⟩ := (R.exchange hk).2
  obtain ⟨before,_,hr,⟨v,rfl⟩,_⟩ := pt.prior (Nat.add_lt_add_left lt _) get
  obtain ⟨q,he⟩ := H.earlier ev (.inl before) (n:=0) (j:=0) (z:=.issue .commit)
    (by rw [ownAt,hr] <;> rfl)
  obtain ⟨ix,unit,_⟩ := U hr he
  have sig : H.X.ev (ix 0)=.unit q (.signal (shared t.2.1.val (emptyOff k) 8) (.mb 1 0) v) :=
    unit 0 _ rfl
  exact ⟨ix 0,by unfold Done;unfold Combine.Point at pt;omega,v,q,he,sig,hr⟩

theorem Gave.previous (a : R.Gave k e) (U : H.Units) (hk : k<2*Soft.size B) (lt : j<k) :
    ∃ q, R.Gave j q := by
  obtain ⟨done,_,_,post⟩ := a
  exact prior_give (.inl ⟨done,rfl⟩) post.issuer U (lt.trans hk) (Index.giveKV_mono _ lt)

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.Gave.previous
