import Proofs.Snapshot.Fp8Gemm.Defined.Copies
import Proofs.Snapshot.Fp8Gemm.Traffic.Inbound
import Proofs.Kit.Barriers.Continue.Packed
import Proofs.Kit.TensorSeparation

/-! # Every tile load of the loader has a step

The box fills one stage of the ring; the elements it reads inside the operand are allocated, and each destination names
a stage and a completion word of the cluster. -/
namespace Lachesis.Gemm.Defined.Access
open Traffic Front Project Project.Defined Flow Barriers

variable {ℓ : KLaunch} {a b c u k : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}

/-- An element of an operand's box is one of its bytes. -/
theorem element {base rows K box sh n q : Nat} {cs : List Int} {ps : List (Option Nat × Nat)}
    (hb : (operand base rows K box).bytes cs sh = some ps) (hn : (some n,q) ∈ ps) : ∃ j < rows*K, n = base+j := by
  obtain ⟨_,ds,w,hw,bound,_,eq⟩ := Tmap.byte_digits (a0 := ⟨K,1,128,1⟩) rfl hb hn
  change Fin 3 → Nat at ds
  have b0 : ds 0 < K := bound (0 : Fin 3)
  have b1 : ds 1 < rows := bound (1 : Fin 3)
  have z : w = 0 := Nat.lt_one_iff.mp hw
  refine ⟨ds 1*K+ds 0,?_,?_⟩
  · calc ds 1*K+ds 0 < ds 1*K+K := by omega
      _ = (ds 1+1)*K := by ring
      _ ≤ rows*K := Nat.mul_le_mul_right _ b1
  rw [eq,z]
  change base + (ds 0*1+(ds 1*K+(ds 2*0+0)))+0 = _
  omega

theorem held (h : Host ℓ program a b c) (d : Input) {sh n q : Nat} {cs : List Int} {ps : List (Option Nat × Nat)}
    (hb : (d.tensor ℓ a b).bytes cs sh = some ps) (hn : (some n,q) ∈ ps) :
    (((ℓ.env program u t)).locate (.sp .global) 1 n).isSome := by
  refine Tiles.global ?_
  have some' {n : Nat} (held : Held ℓ program n) : (ℓ.allocLoc 1 n).isSome := by
    unfold Held at held
    cases eq : ℓ.allocLoc 1 n with
    | none => simp [eq] at held
    | some _ => rfl
  cases d with
  | A _ => obtain ⟨j,lt,rfl⟩ := element hb hn; exact some' (h.inputs.2.2.1 j lt)
  | B => obtain ⟨j,lt,rfl⟩ := element hb hn; exact some' (h.inputs.2.2.2.1 j (by rwa [Nat.mul_comm]))

theorem listed (h : Host ℓ program a b c) (d : Input) : ∃ addr, ℓ.maps.lookup addr = some (d.tensor ℓ a b) := by
  cases d
  · exact ⟨_,h.maps.2.1⟩
  exact ⟨_,h.maps.2.2.2.1⟩

theorem loaded (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
    (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
    {g dst src y z w cm mb} (site : program.body[(x.st k).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [[y,z,w]]) (some mb) cm true))
    {n : Nat} (hy : (x.st k).val (ℓ.env program u t) y = some n) (al : toInt 32 n % 16 = 0)
    (hz : ((x.st k).val (ℓ.env program u t) z).isSome) (hw : ((x.st k).val (ℓ.env program u t) w).isSome) :
    Can (ℓ.env program u t) (x.st k) (.cpBulk .cluster (.sp .global) dst src (.tile [[y,z,w]]) (some mb) cm true) := by
  obtain ⟨_,d,i,hi,_,hd,hs,hb,hm,map⟩ := Traffic.intent h x start le site
  obtain ⟨n1,hz⟩ := Option.isSome_iff_exists.mp hz
  obtain ⟨n2,hw⟩ := Option.isSome_iff_exists.mp hw
  have hr := h.rank_lt u
  have hm' := Input.mate_lt hr
  obtain ⟨_,look⟩ := listed h d
  obtain ⟨ok,base'⟩ := Tiles.admitted h.admits look
  have fits : d.offset i + 8192 ≤ 230400 ∧ d.offset i % 128 = 0 := by cases d <;> simp only [Input.offset] <;> omega
  obtain ⟨ps,box,perm⟩ := Tiles.bytes (layout := ⟨[],3,8192⟩) (p := n) (tail := [toInt 32 n1,toInt 32 n2])
    (sh := base (mate (ℓ.clusters.rank u)) (d.offset i)) ok base'
    (by cases d <;> simp [Tiles.Layout.Packed,Input.tensor,operand]) rfl al
    (by unfold base PTX.ctaSharedWindow; omega)
  have cell {p} (hp : p ∈ ps) : ∃ j < 8192, p.2 = base (mate (ℓ.clusters.rank u)) (d.offset i+j) := by
    have := perm.mem_iff.mp (List.mem_map_of_mem hp)
    obtain ⟨j,lt,eq⟩ := List.mem_map.mp this
    exact ⟨j,List.mem_range.mp lt,by rw [← eq,base_add]⟩
  refine loads hd hs hb hm (cv := [n,n1,n2]) (by simp [hy,hz,hw]) ?_ map (Tiles.global base') (by cases d <;> rfl) (by cases d <;> rfl)
    (by rw [h.located layout (.there _ hm') (by omega) (by decide) fits.2]; rfl) box ?_ ?_
  · rw [Input.rankOf h hm' (by omega),Input.rankOf h (by omega) (by omega)]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq]
    have two : (ℓ.clusters.rank u/2*2)%2 = 0 := Nat.mul_mod_left _ _
    simp only [route,ite_true,two,mate]
    omega
  · intro p hp n eq
    obtain ⟨p1,p2⟩ := p
    cases eq
    exact held h d box hp
  intro z hz
  rw [Input.destinations _ d hr] at hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  obtain ⟨lt,same⟩ := Input.rank hq hr
  refine ⟨fun p hp => ?_,?_⟩
  · obtain ⟨j,lt',eq⟩ := cell hp
    have goes : ∃ r' < 4, d.routeTo (ℓ.env program u t) q p.2 = some (base r' (d.offset i+j)) := by
      rw [eq,Input.redirected h hm' lt (by omega)]
      cases d
      · exact ⟨_,lt,rfl⟩
      exact ⟨_,hm',rfl⟩
    obtain ⟨r',hr',goes⟩ := goes
    dsimp only
    rw [goes,Option.bind_some,h.located layout (.there _ hr') (by omega) (by decide) (Nat.mod_one _)]
    rfl
  have done := Input.completionAt (d := d) (u := u) (t := t) (off := 8*i) h hr lt (fun e => by rw [same e]; unfold mate; omega) (by omega)
  simp only [ite_true]
  simp only [Option.bind_eq_bind] at done ⊢
  rw [done,Option.bind_some,h.barrier layout (.there _ (by omega)) (by omega) (by omega)]
  rfl

end Lachesis.Gemm.Defined.Access
