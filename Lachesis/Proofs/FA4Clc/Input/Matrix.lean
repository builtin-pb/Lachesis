import Proofs.FA4Clc.Matrix.Table
import Proofs.FA4Clc.Input.Events
import Proofs.FA4.Matrix.Shared

/-!
# Identifying the shared operands of each multiply

The descriptors depend on the total key count up to this visit.
The existing bounds for those descriptors apply to every count.
Tensor Memory destinations, accumulator reads and lane transfers
have no shared bytes.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow
open FA4 (Thread Profile)
open FA4.Protocol (At)
open FA4.Matrix (Engine Lane productAccess mmaIssue reads_mem dest_mem inTile
  q_in_tile k_in_tile v_in_tile)
open FA4.Staging (InRange)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t : Thread ℓ}
  {b : Block w} {i e : E} {o : Bool} {n u j k : Nat} {l : Loc} {r : StepOut Loc}
  {x : Access Loc E .unit}

private theorem product_touch (eng : Engine f w.home.val t) (hj : j < 8)
    (hp : At f G t (b.mul o j) 0 i) (hq : G.asyncOp i = some (mmaIssue (b.product o j)))
    (ev : G.ev e = .unit i x) (ha : productAccess t.1 (b.product o j) x)
    (hl : G.In e l) (hs : ∀ c r k, l ≠ .cell c r k) : Touch d f G w e := by
  have hi : G.Issued e i (mmaIssue (b.product o j)) := ⟨by simp [Exec.issueOf,ev],hq⟩
  simp only [Exec.In,Exec.fp,ev] at hl
  rcases ha with ⟨fp,a,v,hfp,rfl⟩|⟨n,rfl⟩
  · have consume (p : Batch w) (used : p.used b o) (src : a = .src)
        (inside : ∀ y ∈ fp, ∃ m, p.base ≤ m ∧ m < p.base+32768 ∧ y = FA4.shared t.1 m) :
        Touch d f G w e :=
      .consume (b := p) (x := b) (o := o) (k := j) (j := i)
        ⟨Fin.ext eng.cta,eng.warp,eng.wins,hj,used,⟨hp,hi,.unit_read ev (by subst src; simp)⟩,
          by simpa only [InRange,Exec.In,Exec.fp,ev] using inside,fp,v,by subst src; exact ev⟩
    rcases reads_mem hfp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨-,rfl,rfl⟩
    · cases o
      · exact consume (.query b) (.inl ⟨rfl,rfl⟩) rfl fun _ hy => inTile.mem (q_in_tile b.hg hj) hy
      change l ∈ rectangle t.1 (64+128*b.g+8*j) 128 8 at hl
      obtain ⟨_,_,_,_,he⟩ := mem_rectangle.mp hl
      exact absurd he (hs _ _ _)
    · refine consume (.pair b o) (.inr rfl) rfl ?_
      have hv : (2*b.phase+o.toNat)%3 < 3 := Nat.mod_lt _ (by decide)
      cases o
      · exact fun _ hy => inTile.mem (k_in_tile hv hj) hy
      exact fun _ hy => inTile.mem (v_in_tile hv hj) hy
    obtain ⟨_,_,he⟩ := dest_mem hl
    exact absurd he (hs _ _ _)
  obtain ⟨_,_,he⟩ := dest_mem hl
  exact absurd he (hs _ _ _)

theorem Execution.matrix_touch (H : Execution w f tape G)
    {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {a : Access Loc Nat .unit}
    (ev : G.ev e = .unit i x) (atN : (runs t)[n]? = some r)
    (ha : (r.unit[u]?).bind (·[k]?) = some a) (tag : name i = .own t n 0 u)
    (eq : (⟨x.fp,x.op.mapR name⟩ : Access Loc _ .unit) = ⟨a.fp,a.op.mapR (.unit t n u)⟩)
    {mask : Guard Nat} {z : Instr Nat} (home : t.1 = w.home)
    (line : d.body[((tape t).st n).pc]? = some (mask,z))
    (active : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (kind : Matrix.Table.issued z)
    (hit : G.In e l) (hs : ∀ c r k, l ≠ .cell c r k) : Touch d f G w e := by
  obtain ⟨xs,hu,hk⟩ := Warp.bind_getElem_mem ha
  have lt := (List.getElem?_eq_some_iff.mp atN).1
  obtain ⟨b,⟨o,j,eng,hj,pos⟩|⟨op,j,hv,pos⟩⟩ := H.matrix.matrix.issue home lt line active kind
  · have record := H.matrix.matrix.mul_record H.matrix.unpaired H.matrix.space atN eng hj pos
    obtain ⟨rfl,h⟩ := record.at_unit hu hk
    have hi := Prog.ev_own hn tag (x := .issue (mmaIssue (b.product o j)))
      (by rw [ownAt,atN,Option.bind_some,record.1]; rfl)
    have point : At f G t (b.mul o j) 0 i := ⟨n,_,lt,pos,hi⟩
    refine product_touch eng hj point (by simp [Exec.asyncOp,hi]) ev ?_ hit hs
    rcases h with ⟨fp,a,v,hfp,rfl⟩|⟨-,v,rfl⟩
    · exact .inl ⟨fp,a,v,List.mem_of_getElem? hfp,Access.mapR_read eq⟩
    exact .inr ⟨v,Access.mapR_write eq⟩
  have hl : l ∈ a.fp := by
    rw [←(Access.mk.inj eq).1]
    exact (show l ∈ x.fp by simpa [Exec.In,Exec.fp,ev] using hit)
  obtain ⟨_,us,single,len,atK⟩ :=
    H.matrix.matrix.lane_record (H.matrix.next_live lt) atN home hv pos
  rw [single] at hu
  cases u with
  | succ u => simp at hu
  | zero =>
    obtain rfl : us = xs := Option.some.inj hu
    have lt' : k < (Lane.mk op b.g j).n := len ▸ (List.getElem?_eq_some_iff.mp hk).1
    specialize atK k lt'
    split at atK <;> obtain ⟨v,hv'⟩ := atK <;> rw [hk] at hv' <;> cases hv' <;>
      exact absurd (List.mem_singleton.mp hl) (hs _ _ _)

end Lachesis.FA4Clc.Proof.Input
