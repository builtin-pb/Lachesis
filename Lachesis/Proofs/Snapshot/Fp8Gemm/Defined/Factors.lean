import Proofs.Snapshot.Fp8Gemm.Defined.Product
import Proofs.Snapshot.Fp8Gemm.Defined.Resolve
import Proofs.Snapshot.Fp8Gemm.View
import Proofs.Snapshot.Fp8Gemm.Fitness
import Proofs.Snapshot.Fp8Gemm.Traffic.Observed
import Proofs.Snapshot.Shared.Project.Grant

/-! # The four multiplies of an iteration have a step

Each takes a 32-byte slice of the 128 bytes a row of either factor has in the stage at hand, from both CTAs of the
pair, and adds to one of the four accumulators. -/
namespace Lachesis.Gemm.Defined.Mma
open Front Project Project.Defined Flow

/-- A descriptor of rows of 128 swizzled bytes, 8 to a KiB, whose first `m` rows lie in the dynamic array. -/
def roomy (m a : Nat) : Bool := (Desc.of a).any fun d =>
  d.swizzle == 128 && d.base == 0 && d.stride == 1024 && decide (d.start%128 + 32 ≤ 128) &&
    decide (1024 ≤ d.start/128*128) && decide (d.start/128*128 + 128*m ≤ 1024+230400)

theorem roomy.address {m a r k : Nat} (h : roomy m a) (hr : r < m) (hk : k < 32) :
    ∃ d, Desc.of a = some d ∧ 1024 ≤ d.address false 1 r k ∧ d.address false 1 r k < 1024+230400 := by
  obtain ⟨d,hd,h⟩ := (Option.any_eq_true _ _).mp h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨w,b⟩,s⟩,fit⟩,lo⟩,hi⟩ := h
  refine ⟨d,hd,?_⟩
  have line : d.start + 1024*(r/8) + 128*(r%8) + k = d.start + 128*r + k := by omega
  have eq : d.address false 1 r k = (d.start + 128*r + k) ^^^ (16*(((d.start + 128*r + k)/128+8)%8)) := by
    unfold Desc.address
    simp [w,b,s,line]
  have same : d.address false 1 r k / 2^7 = (d.start + 128*r + k)/2^7 := by
    rw [eq,Nat.xor_div_two_pow,Nat.div_eq_of_lt (show 16*(((d.start + 128*r + k)/128+8)%8) < 2^7 by omega),Nat.xor_zero]
  omega

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {t : Thread ℓ} {s : State}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The multiply the kernel issues, from its accumulator and two descriptors. -/
def product (d a b : Nat) (acc : Bool) : Mma :=
  { dtype := 1, atype := 0, btype := 0, transA := false, transB := false, n := 128, m := 256, sat := false,
    kind := .f8f6f4, aTmem := false, d := d, a := a, b := b, accumulate := acc, masks := List.replicate 8 0 }

/-- The path is one the records measured. -/
theorem measured : ((product 0 0 0 false).arith Env.b300).isSome = true := by decide +kernel

include h in
/-- Both sides reach every byte of the dynamic array and name cells of their own CTA. -/
theorem sides : ∃ x y : Side Loc, (Eₜ).sides = some [x,y] ∧ ∀ s ∈ [x,y],
    (∀ off < 230400, ∃ w n, s.sh (base R off) = some (w,n) ∧ ((Eₜ).locate w 1 n).isSome) ∧
    ∀ r k, (s.tm (.cell t.1 r k)).isSome := by
  have geo := Exist.Cluster.frame (ℓ := ℓ) decoded h.admits.tiles h.admits.even h.elements
  have size : PTX.vol ℓ.cluster ≤ 32 := by rw [h.cluster]; decide
  obtain ⟨ss,found,cells⟩ := Project.sides (t := t) geo size
  have pr : (Eₜ).pair = some (pairOf ℓ.clusters t.1) := Exist.Cluster.paired_env layout.paired
  have rk : (Eₜ).rank (Eₜ).window = some R := windowRank h.admits.tiles size _ _
  have hr := h.rank_lt t.1
  simp only [Env.sides,pr,rk,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.map_cons,List.map_nil,
    Option.some.injEq] at found
  subst found
  refine ⟨_,_,by simp only [Env.sides,pr,rk]; rfl,fun s hs => ⟨fun off small => ?_,(cells s hs).2⟩⟩
  have reach (q : Nat) (hq : q < 4) : ∃ w n, ((Eₜ).mapa (base R off) q).map ((Win.cluster,·)) = some (w,n) ∧
      ((Eₜ).locate w 1 n).isSome := by
    refine ⟨.cluster,base q off,?_,?_⟩
    · have m : (Eₜ).mapa (base R off) q = some (base q off) := h.mapa hr hq small
      rw [m]; rfl
    have l : (Eₜ).locate .cluster 1 (base q off) = _ := h.located layout (.there q hq) small (by decide) (Nat.mod_one _)
    rw [l]
    rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> exact reach _ (by unfold route; simp; omega)

include h in
theorem can {d a' b' : Nat} {acc : Bool} (col : d + 128 ≤ 512) (al : d % 128 = 0) (ra : roomy 128 a') (rb : roomy 64 b')
    {D A B I N : Src Nat} {Ms : List (Src Nat)}
    (hx : (Eₜ).mmaOf s .f8f6f4 D 0 A none B I Ms none N = some (product d a' b' acc)) :
    Can Eₜ s (.mma .f8f6f4 D 0 A none B I Ms none N) := by
  obtain ⟨x,y,found,all⟩ := sides h (t := t)
  have window : (Eₜ).window = R * PTX.ctaSharedWindow := rfl
  have bytes {m z : Nat} (ok : roomy m z) {c : Side Loc} (hc : c ∈ [x,y]) :
      ((Desc.of z).bind fun dc => ((List.range m).flatMap fun r => (List.range 32).flatMap fun k => (List.range 1).map fun j =>
        (Eₜ).window + dc.address false 1 r k + j).mapM fun a => do let (w, a) ← c.sh a; (Eₜ).locate w 1 a).isSome := by
    obtain ⟨dc,hdc,_⟩ := (Option.any_eq_true _ _).mp ok
    rw [hdc,Option.bind_some]
    apply mapM_isSome
    intro n mem
    simp only [List.mem_flatMap,List.mem_map,List.mem_range] at mem
    obtain ⟨r,hr,k,hk,j,hj,rfl⟩ := mem
    obtain ⟨dc',hd',lo,hi⟩ := roomy.address ok hr hk
    cases hdc.symm.trans hd'
    obtain ⟨w,n,atN,ok⟩ := (all c hc).1 (dc.address false 1 r k - 1024) (by omega)
    rw [show (Eₜ).window + dc.address false 1 r k + j = base R (dc.address false 1 r k - 1024) by
      rw [window,base]; omega]
    simp only [atN,Option.bind_eq_bind,Option.bind_some,ok]
  have cells (q : Nat) {c : Side Loc} (hc : c ∈ [x,y]) : ((Eₜ).mmaCells (product d a' b' acc) c.tm 2 q).isSome := by
    apply mapM_isSome
    rintro ⟨r,n⟩ mem
    have range : r < 128 ∧ n < 128 := by
      simp only [Mma.cells,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_filter,Prod.mk.injEq] at mem
      obtain ⟨r',hr,n',⟨hn,_⟩,rfl,rfl⟩ := mem
      exact ⟨show r' < 256/2 from hr,hn⟩
    have place := locate_tmemAt ℓ program t.1 t.2 (off := 0) (a := d) (row := r) (col := n) (by omega) (by omega)
    simp only [Nat.mul_zero,Nat.zero_add] at place
    change ((do c.tm (← (Eₜ).locate (.sp .tmem) 1 (tmemAt d r n))) : Option Loc).isSome
    change (Eₜ).locate (.sp .tmem) 1 (tmemAt d r n) = _ at place
    rw [place]
    exact (all c hc).2 _ _
  refine multiplies found hx ?_ ?_ ?_ ?_
  · change (product d a' b' acc).ok 2 = true
    simp [Mma.ok,product,MmaKind.bits,MmaKind.block,tmemLane,tmemCol,tmemCols]
    omega
  · have : (Eₜ).arch = Env.b300 := h.arch
    rw [this]
    exact measured
  · intro q hq
    have side := List.getElem?_eq_getElem hq
    have mem := List.getElem_mem hq
    have first := bytes ra mem
    have second : ([x,y].mapM fun c => (((Desc.of b').bind fun dc => ((List.range 64).flatMap fun r => (List.range 32).flatMap fun k =>
        (List.range 1).map fun j => (Eₜ).window + dc.address false 1 r k + j).mapM fun a => do
          let (w, a) ← c.sh a; (Eₜ).locate w 1 a).map (·,AsyncOperand.src))).isSome :=
      mapM_isSome fun c hc => by rw [Option.isSome_map]; exact bytes rb hc
    obtain ⟨as,ha⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨bs,hb⟩ := Option.isSome_iff_exists.mp second
    obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp (cells q mem)
    have eq : (Eₜ).mmaReads (product d a' b' acc) [x,y] q = some ((as,.src) :: bs ++
        (if acc then (if ds.isEmpty then [] else [(ds,.acc)]) else []) ++ []) := by
      have hd' : (Eₜ).mmaCells (product d a' b' acc) ([x,y][q]).tm [x,y].length q = some ds := hd
      simp only [Env.mmaReads,side,Option.bind_eq_bind,Option.bind_some,hd']
      rw [ite_eq_right (show ¬(product d a' b' acc).aTmem = true from nofun)]
      have shape : (product d a' b' acc).m / [x,y].length = 128 ∧ (product d a' b' acc).n / [x,y].length = 64 ∧
        (product d a' b' acc).kind.k * (product d a' b' acc).kind.bits / 8 / (product d a' b' acc).kind.bytes = 32 ∧
        (product d a' b' acc).kind.bytes = 1 :=
          ⟨show 256/2 = 128 by decide,show 128/2 = 64 by decide,
            show MmaKind.k .f8f6f4 * MmaKind.bits .f8f6f4 / 8 / MmaKind.bytes .f8f6f4 = 32 by decide,
            show MmaKind.bytes .f8f6f4 = 1 by decide⟩
      obtain ⟨m,n,k,j⟩ := shape
      simp only [m,n,k]
      simp only [j,show (product d a' b' acc).a = a' from rfl,show (product d a' b' acc).b = b' from rfl,
        show (product d a' b' acc).transA = false from rfl,show (product d a' b' acc).transB = false from rfl]
      have go {α β : Type} {o : Option α} {a : α} {f : α → Option β} (eq : o = some a) : o.bind f = f a := by rw [eq]; rfl
      refine (go (a := (as,AsyncOperand.src)) ?_).trans ((go (a := bs) ?_).trans ?_)
      · exact congrArg (Option.map (·,AsyncOperand.src)) ha
      · exact hb
      cases acc <;> rfl
    rw [eq]
    rfl
  intro q c hc
  exact cells q (List.mem_of_getElem? hc)

end Lachesis.Gemm.Defined.Mma
