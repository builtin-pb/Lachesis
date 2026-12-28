import Kernels.FA4SplitContext.StreamConflict

/-! # Global stores from all launches have numerical payloads -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V
open Tile

theorem global_num {b : Loc} (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (none,b)) : ∃ n,H.X.wv w=.num n := by
  obtain ⟨t,who,_⟩ := H.by_thread ni
  have sp : H.X.space (none,b)=.global := by rw [H.graph.space];rfl
  rcases H.three t with ht|ht|ht
  · rcases (Prepare.sound V.F ht who).writes wr _ hit with ⟨ans,_⟩|⟨_,bad⟩
    · exact ans
    cases sp.symm.trans bad
  · rcases forwardWrite V.F (V.R t ht) ht who wr hit with
      ⟨tid,_⟩|⟨⟨j,hj,loc⟩,_⟩|⟨buf,hbuf,j,hj,loc⟩
    · rcases (V.scheduler_sound ht (by omega) who).writes wr _ hit with
        ⟨ans,_⟩|⟨_,bad|⟨_,at_⟩⟩
      · exact ans
      · cases sp.symm.trans bad
      obtain ⟨_,_,eq⟩ := W15.shared_byte at_
      cases eq
    · exact Input.maps_num V.F V.D V.G V.R ht who wr hit hj loc
    obtain ⟨_,_,_,_,_,_,v,ev⟩ := Corr.Fix.origin V.F hbuf hj loc wr ni hit
    exact ⟨v,by rw [wv,acc?,ev];rfl⟩
  rcases (Combine.sound V.F V.supply V.U ht (V.all t) who).writes wr _ hit with ⟨ans,_⟩|⟨_,bad⟩
  · exact ans
  cases sp.symm.trans bad

theorem parts (ht : t.1.val=1) (who : H.X.thOf r=some t) (hit : H.X.In r l)
    (buf : Buffer) (hx : buf ∈ [.part,.logs]) (j : Nat) (hj : j<c.bytes buf)
    (loc : AtByte f.ℓ (c.base buf+j) l) : H.X.Writes r ∧ ¬H.X.Reads r :=
  Input.parts V.F V.D V.G V.R V.C V.K ht V.all (Input.unit V.F V.D V.G V.R V.U) who hit buf hx j hj loc

theorem counts (ht : t.1.val=1) (who : H.X.thOf r=some t) (rd : H.X.Reads r) (hit : H.X.In r l)
    (j : Nat) (hj : j<c.bytes .counts) (loc : AtByte f.ℓ (c.base .counts+j) l) :
    ∃ w, H.X.rf w l r ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w=(0,0) :=
  Input.counts V.F V.D V.G V.R V.C V.K ht V.all (Input.unit V.F V.D V.G V.R V.U) who rd hit j hj loc

theorem access (fed : H.X.Fed) : Accesses c f.ℓ H.X c.count :=
  History.access V.F V.U V.all V.R V.K V.supply
    (fun {_} _ {_ _ _} _ rf plain => by obtain ⟨n,h⟩ := fed.source H.ok plain rf;rw [h];simp)
    (fun {_} ht {_ _} => V.parts ht) (fun {_} ht {_ _} => V.counts ht)

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.access
