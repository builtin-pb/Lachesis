import Proofs.Snapshot.Fp8Gemm.Defined.Factors
import Proofs.Snapshot.Fp8Gemm.Grant.Hand
import Proofs.Snapshot.Shared.Project.MatrixInputs

/-! # The cells of a multiply

A multiply of the pair writes, in each of its two CTAs, the 128 lanes by 128 columns of the accumulator its address
names, whole, and reads them first when it accumulates. It reaches no other cell. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Grant

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {t : Thread ℓ}
local notation "Eₜ" => Prog.env (ℓ.prog program) t
local notation "U" => Fin.val (Prod.fst t)

local notation "mul" => Lachesis.Gemm.Defined.Mma.product

/-- The `q`-th CTA of the pair of CTA `u`. -/
def half (ℓ : KLaunch) (u q : Nat) : Nat := if ℓ.clusters.rank u % 2 = q then u else mate ℓ u

/-- The accumulator `m` of CTA `u`. -/
def slot (u m : Nat) : List Loc := rectangle u (128*m) 128 128

variable {m a' b' q : Nat} {acc : Bool}

theorem listed : (mul (128*m) a' b' acc).cells 2 q =
    (List.range 128).flatMap fun r => (List.range 128).map (r,·) := by
  have all (l : Nat) : (mul (128*m) a' b' acc).on q l = true := by
    simp only [Mma.on,Lachesis.Gemm.Defined.Mma.product]
    have : (List.replicate 8 0).getD (4*q+l/32) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
      split <;> rfl
    rw [this,Nat.zero_testBit]
    rfl
  simp only [Mma.cells,all]
  simp [Lachesis.Gemm.Defined.Mma.product]

/-- The side's map of its own accumulator onto the CTA it stands for. -/
theorem carried {tm : Loc → Option Loc} {u : Nat} (hm : m < 4) (map : ∀ r k, tm (.cell U r k) = some (.cell u r k)) :
    (Eₜ).mmaCells (mul (128*m) a' b' acc) tm 2 q = some (slot u m) := by
  unfold Env.mmaCells
  rw [listed]
  have eq : slot u m = ((List.range 128).flatMap fun r => (List.range 128).map (r,·)).map
      fun (r,n) => .cell u r (128*m+n) := by
    simp [slot,rectangle,List.map_flatMap,Function.comp_def]
  rw [eq]
  refine mapped _ fun p hp => ?_
  obtain ⟨r,hr,n,hn,rfl⟩ : ∃ r < 128, ∃ n < 128, p = (r,n) := by
    simp only [List.mem_flatMap,List.mem_map,List.mem_range] at hp
    obtain ⟨r,hr,n,hn,rfl⟩ := hp
    exact ⟨r,hr,n,hn,rfl⟩
  have place := locate_tmemAt ℓ program t.1 t.2 (off := 0) (a := 128*m) (row := r) (col := n) (by omega) (by omega)
  simp only [Nat.mul_zero,Nat.zero_add] at place
  change ((do tm (← (Eₜ).locate (.sp .tmem) 1 (tmemAt (128*m) r n))) : Option Loc) = _
  change (Eₜ).locate (.sp .tmem) 1 (tmemAt (128*m) r n) = _ at place
  rw [place]
  exact map r _

include h in
theorem sided {ss : List (Side Loc)} {x : Side Loc} (hs : (Eₜ).sides = some ss) (at_ : ss[q]? = some x) :
    ss.length = 2 ∧ q < 2 ∧ ∀ r k, x.tm (.cell U r k) = some (.cell (half ℓ U q) r k) := by
  obtain ⟨f,g,eq⟩ := Grant.sides h (t := t)
  cases hs.symm.trans eq
  have p := peer h (t := t)
  have other (r k : Nat) : (pairOf ℓ.clusters U).peer (.cell U r k) = some (.cell (mate ℓ U) r k) := by simp [pairOf,p]
  match q with
  | 0 =>
    cases at_
    refine ⟨rfl,by decide,fun r k => ?_⟩
    unfold half
    split <;> simp [other]
  | 1 =>
    cases at_
    refine ⟨rfl,by decide,fun r k => ?_⟩
    unfold half
    split <;> simp [other]
  | q+2 => cases at_

theorem remote {ss : List (Side Loc)} {x : Side Loc} (hs : (Eₜ).sides = some ss) (hx : x ∈ ss) {n n' : Nat} {w : Win}
    (eq : x.sh n = some (w,n')) : w = .cluster := by
  simp only [Env.sides,pair (t := t)] at hs
  obtain ⟨r,_,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain rfl := Option.some.inj hs
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;>
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp eq
      exact (Prod.mk.inj eq).1.symm

/-- What a multiply reads is shared memory, but for its accumulator. -/
theorem sources {ss : List (Side Loc)} {rd : List (List Loc × AsyncOperand)} (hs : (Eₜ).sides = some ss)
    (reads : (Eₜ).mmaReads (mul (128*m) a' b' acc) ss q = some rd) {fp : List Loc} {op : AsyncOperand} (mem : (fp,op) ∈ rd)
    {l : Loc} (hl : l ∈ fp) (held : Lachesis.Project.Tensor.held l) :
    acc = true ∧ op = .acc ∧ ∃ x, ss[q]? = some x ∧ (Eₜ).mmaCells (mul (128*m) a' b' acc) x.tm ss.length q = some fp := by
  obtain ⟨y,A,Bs,acs,fs,hy,rfl,hA,hB,hC,none',_⟩ := matrixReads reads
  have shared {c : Side Loc} (hc : c ∈ ss) {d m : Nat} {tr : Bool} {fp : List Loc} (rows : MatrixRows Eₜ .f8f6f4 c d tr m fp) : l ∉ fp :=
    fun at_ => by
      obtain ⟨_,_,_,go,loc⟩ := rows.reach at_
      obtain rfl := remote hs hc go
      exact Lachesis.Project.Tensor.unnamed held (ws := [.cluster]) (by decide) ⟨_,List.mem_singleton_self _,1,_,loc⟩
  obtain rfl := none' rfl
  simp only [List.append_nil,List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with rfl|⟨B,mem,eq⟩|mem
  · rcases hA with ⟨no,_⟩|⟨_,_,rows⟩
    · cases no
    exact (shared (List.mem_of_getElem? hy) rows hl).elim
  · cases eq
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
    have ⟨len,all⟩ := List.forall₂_iff_get.mp hB
    exact (shared (List.getElem_mem (by omega)) (all k (by omega) hk) hl).elim
  rcases hC with ⟨_,rfl⟩|⟨on,ds,eq,rfl⟩
  · cases mem
  split at mem
  · cases mem
  cases List.mem_singleton.mp mem
  exact ⟨on,rfl,y,hy,eq⟩

include h in
/-- **A multiply's unit in the pair's `q`-th CTA**: reads of shared memory, a read of the whole accumulator when it
adds, and a write of the whole accumulator. -/
theorem unit {ss : List (Side Loc)} {us : List (Access Loc Nat .unit)} (hm : m < 4) (hs : (Eₜ).sides = some ss)
    (act : MatrixUnit Eₜ (mul (128*m) a' b' acc) ss q us) :
    ∃ rs, ∃ w : Nat, us = rs ++ [⟨slot (half ℓ U q) m,.write .weak w⟩] ∧ ∀ x ∈ rs, x.op.writes = false ∧
      ((∃ l ∈ x.fp, Lachesis.Project.Tensor.held l) → acc = true ∧ ∃ v, x = ⟨slot (half ℓ U q) m,.read .weak (.feed .acc) v⟩) := by
  obtain ⟨c,rd,ds,vs,w,at_,reads,cells,len,rfl⟩ := act.data
  obtain ⟨two,_,map⟩ := sided h hs at_
  rw [two,carried hm map] at cells
  cases cells
  have some_ : (slot (half ℓ U q) m).isEmpty = false := by
    have := rectangle_nonempty (c := half ℓ U q) (a := 128*m) (m := 128) (n := 128) (by decide) (by decide)
    rw [Bool.eq_false_iff]; simpa [slot] using this
  refine ⟨_,w,by rw [some_]; rfl,fun x hx => ?_⟩
  obtain ⟨⟨⟨fp,op⟩,v⟩,mem,rfl⟩ := List.mem_map.mp hx
  refine ⟨rfl,fun ⟨l,hl,held⟩ => ?_⟩
  obtain ⟨on,op',y,hy,cells'⟩ := sources hs reads (List.of_mem_zip mem).1 hl held
  rw [two,carried hm (sided h hs hy).2.2] at cells'
  cases cells'
  exact ⟨on,v,by rw [op']⟩

end Lachesis.Gemm.Cells
