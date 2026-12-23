import Proofs.Snapshot.Fp8Gemm.Output.Tile
import Proofs.Snapshot.Fp8Gemm.Traffic.Origins

/-! # The four copies that ship a tile

Each is found at one site, takes one strip and goes through the output's map. The record is its issue, the read of the
strip's bytes that have a place in the matrix and their write there. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Traffic

def shipPC : Nat → Nat
  | 0 => 1495
  | 1 => 1606
  | 2 => 1717
  | _ => 1834

/-- The first shared byte of a strip. -/
def strip (s : Nat) : Nat := 512 + 8192*s

/-- The register with a strip's first column. -/
def column : Nat → Nat
  | 0 => 1041
  | 1 => 1370
  | 2 => 1492
  | _ => 1618

def shipAt (p : Nat) (l : Flow.Line) (ts : List Term) : Bool :=
  match l.2 with
  | .cpBulk (.sp .global) (.sp .shared) _ _ (.tile [[.reg x,.reg 1040,.reg 235]]) none none false =>
    Slice.test cap (.var 0 :: ts) fun
      | [r,d,a] => d == descriptor 1664 && (List.range 4).any fun s => p == shipPC s && x == column s && a == base r (strip s)
      | _ => false
  | .cpBulk (.sp .global) .. => false
  | _ => true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem shipsAt : table.proves program.body inspect shipAt = true := by by_reduction

variable {ℓ : KLaunch} {a b c u k : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {g : Guard Nat} {out : StepOut Loc} {z : State} {sw : Win} {dst src : Src Nat} {sz : Span Nat}
  {mb cm : Option (Src Nat)} {f : Bool}
local notation "E" => ℓ.env program u t

/-- One copy's record: the bytes `ls` it reads, the bytes `ld` it writes and what it read. -/
theorem ship (h : Host ℓ program a b c) (x : Trace E rs) (start : x.st 0 = (E).start) (le : k ≤ rs.length)
    (site : program.body[(x.st k).pc]? = some (g,.cpBulk (.sp .global) sw dst src sz mb cm f))
    (run : Took E (x.st k) (.cpBulk (.sp .global) sw dst src sz mb cm f) out z) :
    ∃ s < 4, (x.st k).pc = shipPC s ∧ ∃ ps ls ld v, out = storeRec ls ld v ∧
      (output c (M ℓ) (N ℓ)).bytes ([.reg (column s),.reg 1040,.reg 235].map fun x' => toInt 32 ((x.st k).num E x'))
        (base (ℓ.clusters.rank u) (strip s)) = some ps ∧
      (ps.filterMap fun p => p.1.map fun _ => p.2).mapM ((E).locate (.sp .shared) 1) = some ls ∧
      (ps.filterMap (·.1)).mapM ((E).locate (.sp .global) 1) = some ld := by
  have good := Slice.Table.proves.holds shipsAt site
  obtain ⟨ρ,bd,hr,ht,hv⟩ := observed h x start le site
  unfold shipAt at good
  dsimp only at good
  split at good <;> try contradiction
  swap
  · rename_i other; exact (other _ _ _ _ _ _ _ rfl).elim
  rename_i dst src X eq
  cases eq
  have valid := Slice.test.holds good bd
  have find : inspect (x.st k).pc (g,.cpBulk (.sp .global) (.sp .shared) dst src
      (.tile [[.reg X,.reg 1040,.reg 235]]) none none false) = [dst,src] := by cases g <;> rfl
  rw [find] at valid hv
  simp only [List.map_cons,List.map_nil,Term.eval,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at valid
  obtain ⟨hd,s,hs,⟨hp,rfl⟩,ha⟩ := valid
  have vals := value hv
  have vd := (vals dst (by simp)).trans (congrArg some hd)
  have va := (vals src (by simp)).trans (congrArg some ha)
  have map : (E).tmap ((x.st k).num E dst) = some (output c (M ℓ) (N ℓ)) := by
    rw [TState.num_of_val vd]
    have hh := h.maps.2.2.2.2.2.2
    rw [block_eq] at hh
    exact hh
  obtain ⟨ch,step⟩ := run
  obtain ⟨m,ps,ls,ld,v,hm,bytes,hls,hld,rfl,-⟩ := step_cpTileStore (by rw [map]; rfl) step
  cases hm.symm.trans map
  rw [TState.num_of_val va,hr] at bytes
  exact ⟨s,hs,hp,ps,ls,ld,v,rfl,bytes,hls,hld⟩

variable {s j : Nat} {l : Loc} {ps : List (Option Nat × Nat)} {ls ld : List Loc} {q y y' : Int}

/-- What a copy reads lies in its strip. -/
theorem taken (h : Host ℓ program a b c) (hs : s < 4)
    (bytes : (output c (M ℓ) (N ℓ)).bytes [q,y,y'] (base (ℓ.clusters.rank u) (strip s)) = some ps)
    (hls : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM ((E).locate (.sp .shared) 1) = some ls) (mem : l ∈ ls) :
    ∃ j, l = octet u j ∧ strip s ≤ j ∧ j < strip s + 8192 := by
  obtain ⟨n,part,at_⟩ := mapM_mem hls _ mem
  obtain ⟨⟨g,n'⟩,inP,eq⟩ := List.mem_filterMap.mp part
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨lo,hi⟩ := (pair bytes (by unfold base strip PTX.ctaSharedWindow; omega) inP).1
  dsimp only at at_
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [base_add,h.located layout .here (by unfold strip; omega) (by decide) (Nat.mod_one _)] at at_
  exact ⟨_,(Option.some.inj at_).symm,by omega,by omega⟩

end Lachesis.Gemm.Output
