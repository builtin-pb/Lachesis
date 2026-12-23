import Proofs.Snapshot.Fp8Gemm.Defined.Inbound

/-! # Every tile store of the epilogue has a step

The box is read from one output stage; its elements inside the output are allocated. -/
namespace Lachesis.Gemm.Defined.Access
open Traffic Front Project Project.Defined Flow Barriers

variable {ℓ : KLaunch} {a b c u k : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}

theorem kept (l m : Nat) (lt : m < 128) : (l ^^^ m)/128 = l/128 := by
  have := Nat.shiftRight_xor_distrib (a := l) (b := m) (i := 7)
  simp only [Nat.shiftRight_eq_div_pow] at this
  change _/2^7 = _/2^7
  rw [this,Nat.div_eq_of_lt (show m < 2^7 from lt),Nat.xor_zero]

/-- The box of the output has a place for every coordinate, in 8 KiB of shared memory. -/
theorem boxed {base M N sh : Nat} {x y z : Int} (ok : (output base M N).Ok)
    (al : ((base : Int)+(x*2+(y*(2*N : Nat)+(z*0+0))))%16 = 0) (stage : sh%128 = 0) :
    ∃ ps, (output base M N).bytes [x,y,z] sh = some ps ∧ ∀ p ∈ ps, ∃ j < 8192, p.2 = sh+j := by
  refine ⟨_,by
    unfold Tmap.bytes
    simp only [show (output base M N).axes.head? = some ⟨N,2,32,1⟩ from rfl,Option.bind_eq_bind,Option.bind_some]
    simp only [show (output base M N).pack = 1 from rfl,List.modifyHead_cons,Nat.cast_one,Int.ediv_one]
    rw [show (guard _ : Option Unit) = some () from ite_eq_left ⟨Int.emod_one _,.inl rfl⟩,Option.bind_some]
    rw [show (guard _ : Option Unit) = some () from ite_eq_left ⟨ok,rfl,al⟩]
    rfl,?_⟩
  rintro ⟨g,q⟩ hp
  obtain ⟨⟨qv,i⟩,hi,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
  have hb : b < 2 := List.mem_range.mp hb
  have hi := (List.mem_zipIdx hi).2.1
  have size (w : Nat) (qs : List (List Nat)) : (qs.flatMap fun q => (List.range w).map (· :: q)).length = qs.length*w := by
    simp [List.length_flatMap]
  simp only [output,List.foldr_cons,List.foldr_nil,size] at hi
  replace hi : i < 4096 := by simpa using hi
  obtain ⟨-,rfl⟩ := Prod.mk.inj eq
  have pitch : (output base M N).pitch = 64 := by simp [Tmap.pitch,output]
  simp only [pitch,show (32+1-1)/1 = 32 from rfl,show (output base M N).span = 64 from rfl,show 64/16 = 4 from rfl,
    show (output base M N).atom = 16 from rfl]
  change ∃ j < 8192, (sh+i/32*64+i%32*2+b) ^^^ ((sh+i/32*64+i%32*2+b)/128%4*16) = sh+j
  have low : sh/128 ≤ (sh+i/32*64+i%32*2+b)/128 ∧ (sh+i/32*64+i%32*2+b)/128 ≤ sh/128+63 := by omega
  have := kept (sh+i/32*64+i%32*2+b) ((sh+i/32*64+i%32*2+b)/128%4*16) (by omega)
  generalize (sh+i/32*64+i%32*2+b) ^^^ _ = r at this ⊢
  exact ⟨r-sh,by omega,by omega⟩

theorem spread {base M N sh n q : Nat} {cs : List Int} {ps : List (Option Nat × Nat)}
    (hb : (output base M N).bytes cs sh = some ps) (hn : (some n,q) ∈ ps) : ∃ j < 2*M*N, n = base+j := by
  obtain ⟨_,ds,w,hw,bound,_,eq⟩ := Tmap.byte_digits (a0 := ⟨N,2,32,1⟩) rfl hb hn
  change Fin 3 → Nat at ds
  have b0 : ds 0 < N := bound (0 : Fin 3)
  have b1 : ds 1 < M := bound (1 : Fin 3)
  replace hw : w < 2 := hw
  refine ⟨ds 0*2+ds 1*(2*N)+w,?_,?_⟩
  · calc ds 0*2+ds 1*(2*N)+w < ds 1*(2*N)+2*N := by omega
      _ = (ds 1+1)*(2*N) := by ring
      _ ≤ M*(2*N) := Nat.mul_le_mul_right _ b1
      _ = 2*M*N := by ring
  rw [eq]
  change base + (ds 0*2+(ds 1*(2*N)+(ds 2*0+0)))+w = _
  omega

theorem stored (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
    (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
    {g dst src y z w} (site : program.body[(x.st k).pc]? = some (g,
      .cpBulk (.sp .global) (.sp .shared) dst src (.tile [[y,z,w]]) none none false))
    {n0 n1 n2 : Nat} (hy : (x.st k).val (ℓ.env program u t) y = some n0) (hz : (x.st k).val (ℓ.env program u t) z = some n1)
    (hw : (x.st k).val (ℓ.env program u t) w = some n2) (al : toInt 32 n0 % 8 = 0)
    (p0 : 0 ≤ toInt 32 n0) (p1 : 0 ≤ toInt 32 n1) (p2 : 0 ≤ toInt 32 n2) :
    Can (ℓ.env program u t) (x.st k) (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [[y,z,w]]) none none false) := by
  obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by simp [inspect])
  simp only [inspect,Option.toList,List.append_nil] at vals
  simp only [profile] at ok
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Option.bind_some] at vals
  obtain ⟨v,hd,_,⟨r,hs,rfl⟩,rfl⟩ := vals
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,slot⟩ := ok
  obtain ⟨i,hi,rfl⟩ := in_slots.mp slot
  have look := h.maps.2.2.2.2.2.2
  obtain ⟨good,base'⟩ := Tiles.admitted h.admits look
  have c16 : (c : Int)%16 = 0 := by have := h.output.1; omega
  have even : ∃ m : Int, ((2*N ℓ : Nat) : Int) = 16*m := ⟨(N ℓ/8 : Nat),by have := h.sizes.2.2.2.2.1; omega⟩
  obtain ⟨m,hm⟩ := even
  obtain ⟨ps,box,range⟩ := boxed (x := toInt 32 n0) (y := toInt 32 n1) (z := toInt 32 n2)
    (sh := base (ℓ.clusters.rank u) (512+8192*i)) good (by
      rw [hm,show toInt 32 n1*(16*m) = 16*(toInt 32 n1*m) by ring]
      omega) (by unfold base PTX.ctaSharedWindow; omega)
  refine stores hd hs (cv := [n0,n1,n2]) (by simp [hy,hz,hw]) (map := output c (M ℓ) (N ℓ)) ?_ (Tiles.global base') rfl rfl
    (by rw [h.located layout .here (by omega) (by decide) (by omega)]; rfl) (by simp [p0,p1,p2]) ?_ box ?_ ?_
  · have := look
    rw [block_eq] at this
    exact this
  · -- a row of the output ends on 32 bytes, and a strip starts on 16
    have whole := h.sizes.2.2.2.2.1
    simp only [Tmap.endsWhole,output,List.head?_cons,Option.any_some,decide_eq_true_eq,List.map_cons,List.headD_cons,Nat.cast_one,Int.ediv_one]
    omega
  · intro p hp
    obtain ⟨j,lt,eq⟩ := range p hp
    rw [eq,base_add,h.located layout .here (by omega) (by decide) (Nat.mod_one _)]
    rfl
  rintro ⟨g,q⟩ hp n eq
  cases eq
  obtain ⟨j,lt,rfl⟩ := spread box hp
  exact Tiles.global (h.output.2.1 j lt)

end Lachesis.Gemm.Defined.Access
