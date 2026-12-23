import Proofs.FA4Clc.Output.History
import Proofs.FA4Clc.Input.FromPaths
import Proofs.FA4.Output.InputLayout

/-! # The five input copy arguments at the recorded PC -/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow Flow.Barriers Flow.Barriers.Walk Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {n u i h a : Nat} {b : Batch w}

open FA4 (mapAt)
open Paths (readings registers firstQuery)
open FA4.Staging (Source)

private def call (d : KDecoded) (pc : Nat) : Bool :=
  match d.body[pc]? with
  | some (none,.cpBulk (.sp .shared) (.sp .global) _ src (.tile [cs]) (some _) none false) =>
      decide (src::cs = registers pc)
  | _ => false

private theorem calls : (decodeKernelText text).toOption.map (fun d =>
    (List.range 700).all fun pc => !(Paths.source 0 pc).isSome || call d pc) = some true := by
  native_decide

def Batch.origin (b : Batch w) (i : Nat) : Int :=
  match b.src with
  | .q g => ↑(256*(i/256)+128*g)
  | .kv _ => 128*(keyBlocks ℓ (i/256)-1-(b.z:Int))

private def rowTerm (b : Batch w) : Term :=
  match b.src with
  | .q g => if g = 0 then firstQuery else add firstQuery (.lit 128)
  | .kv _ => .binary (.shl 32) (Work.index b.z) (.lit 7)

private theorem registers_at (b : Batch w) (u : Nat) (hu : u < 2) (j : Nat) :
    (b.load u).pc < 700 ∧ (Paths.source 0 (b.load u).pc).isSome ∧
    readings w j (b.load u) =
      [paramGeneric+262144*(b.src.idx+1),64*u,(rowTerm b).eval (w.view b.i (b.z-1)),
        Paths.headTerm.eval (w.view b.i (b.z-1)),Paths.batchTerm.eval (w.view b.i (b.z-1))] := by
  obtain ⟨i,z,s,hi,ok⟩ := b
  cases s with
  | q g =>
    obtain ⟨hg,rfl⟩ := ok
    rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> exact ⟨by norm_num [Batch.load],rfl,rfl⟩
  | kv v =>
    cases v <;> cases z <;> rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      exact ⟨by norm_num [Batch.load],rfl,rfl⟩

private theorem origin_eq (hc : Contract ℓ d) (hs : TileShape ℓ d) (R : AtRow w b.i i h a) :
    toInt 32 ((rowTerm b).eval (w.view b.i (b.z-1))) = b.origin i := by
  have hn := (hc.bounds R.inside).1
  have valid := b.valid
  cases he : b.src with
  | q g =>
    rw [he] at valid
    obtain ⟨hg,_⟩ := valid
    simp only [rowTerm,Batch.origin,he,R.row]
    split
    · rw [Work.first_query hc R.inside rfl,toInt_small (by omega)]
      omega
    change toInt 32 ((firstQuery.eval (w.view b.i (b.z-1))+128)%2^32) = _
    rw [Work.first_query hc R.inside rfl,Nat.mod_eq_of_lt (by omega),toInt_small (by omega)]
    omega
  | kv v =>
    rw [he] at valid
    simp only [rowTerm,Batch.origin,he,R.row]
    exact Work.row_key hc R.inside rfl hs (by rw [← R.row]; have := R.query; omega) valid

theorem load_operands (H : TileRun w f tape G) (R : AtRow w b.i i h a)
    (home : t.1 = w.home) (warp : t.2.val/32 = 14) (won : f.wins t)
    (hu : u < 2) (hit : n < (runs t).length) (hp : f.pos t n = b.load u) :
    let env := (ℓ.prog d).env t
    let s := (tape t).st n
    ∃ dst src cs mb, d.body[s.pc]? = some (none,
        .cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false) ∧
      s.num env dst = 1024+(b.base+16384*u) ∧
      mapAt ℓ d b.src.idx = env.tmap (s.num env src) ∧
      cs.map (fun x => toInt 32 (s.num env x)) = [↑(64*u),b.origin i,↑h,↑a] := by
  dsimp only
  obtain ⟨hpc,yes,args⟩ := registers_at b u hu t.2
  have ld := List.all_eq_true.mp (FA4.of_decode calls H.decode) _ (List.mem_range.mpr hpc)
  simp only [yes,Bool.not_true,Bool.false_or,call] at ld
  split at ld
  swap
  · contradiction
  rename_i dst src cs mb line
  have mem := Paths.listed_sync (b.loader home warp won hu).1.2.1
  have read := H.details home hit hp mem line (by rw [destination b hu]; rfl)
  rw [← of_decide_eq_true ld,args,mapM_head] at read
  obtain ⟨src',coords⟩ := read
  rw [← H.pc hit hp] at line
  obtain ⟨b',u',hu',_,_,hp',dest⟩ := H.stats.input.load home hit line rfl
  obtain ⟨rfl,rfl⟩ := Batch.load_inj hu hu' (hp.symm.trans hp')
  refine ⟨_,_,_,_,line,(TState.num_of_val dest).trans (Nat.add_assoc _ _ _),?_,?_⟩
  · have param : (paramLayout.map Prod.fst)[b.src.idx]? = some (262144*(b.src.idx+1)) := by
      cases b.src with
      | q => rfl
      | kv v => cases v <;> rfl
    rw [TState.num_of_val src',mapAt_eq H.decode,param]; rfl
  have hx := congrArg (List.map (toInt 32)) (TState.map_num_of_mapM coords)
  obtain ⟨_,_,_,hh,hb⟩ := H.contract.bounds R.inside
  rw [R.head] at hh
  rw [R.batch] at hb
  simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,origin_eq H.contract H.shape R,
    Work.head_at H.contract R.inside rfl,Work.batch_at H.contract R.inside rfl,
    toInt_small (show 64*u < 2^31 by omega),toInt_small hh,toInt_small hb,
    R.head,R.batch] at hx
  exact hx

#print axioms load_operands
end Lachesis.FA4Clc.Proof.Input
