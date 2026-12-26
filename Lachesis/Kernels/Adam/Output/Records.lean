import Kernels.Adam.Output.Visits
import Proofs.Kit.Value.Final

/-!
# Tensor records at the element's address

A load record gives the origin scan its input word. A store record gives the output of its checked tree, reduced to the footprint's width.
-/

namespace Lachesis.Adam

open Front Flow

def elemAddr (ℓ : KLaunch) (b k j : Nat) : Nat :=
  ptr ℓ (slot ℓ b) j + 4*(first ℓ b+k)

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {rs : List (StepOut Loc)} {x : Tape (ℓ.env d t.1 t.2) rs} {c base i j : Nat}

theorem calls_mem {p : Path} {k : Nat} {a : Call} :
    (k,a) ∈ calls p ↔ ∃ pc, p.log[k]? = some (pc,some a) := by
  simp only [calls,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨pc,ca⟩,n⟩,hm,h⟩
    obtain ⟨_,rfl,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨_,List.mem_zipIdx_iff_getElem?.mp hm⟩
  · rintro ⟨pc,hp⟩
    exact ⟨((pc,some a),k),List.mem_zipIdx_iff_getElem?.mpr hp,rfl⟩

theorem log_at {p : Path} {pos : Nat} {a : Call}
    (h : ((calls p).map (some ∘ Prod.snd))[pos]? = some (some a)) :
    ∃ pc, p.log[((calls p)[pos]?.map Prod.fst).getD 0]? = some (pc,some a) := by
  rw [List.getElem?_map] at h
  obtain ⟨⟨k,b⟩,hk,hab⟩ := Option.map_eq_some_iff.mp h
  have : b = a := Option.some.inj hab
  subst b
  simpa only [hk,Option.map_some,Option.getD_some] using (calls_mem.mp (List.mem_of_getElem? hk))

theorem tensors_load_at {n i j : Nat} (hi : i < n) (hj : j < 4) :
    (tensors n)[4*i+j]? = some (.load (.sp .global) 4 (address i j) none) := by
  unfold tensors
  have hlen : ((List.range n).flatMap (fun i => (List.range 4).map fun j =>
      Transfer.load (.sp .global) 4 (address i j) none)).length = 4*n := by
    simp [List.length_flatMap,Nat.mul_comm]
  rw [List.getElem?_append_left (by rw [hlen]; omega),List.flatMap_def,
    flatten_getElem? (n := 4) (fun l hl => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl; simp) hj]
  simp [hi,hj]

theorem tensors_store_at {n i j : Nat} (hi : i < n) (hj : j < 3) :
    (tensors n)[4*n+3*i+j]? = some (.store (.sp .global) 4 (address i (j+1))) := by
  unfold tensors
  have hlen : ((List.range n).flatMap (fun i => (List.range 4).map fun j =>
      Transfer.load (.sp .global) 4 (address i j) none)).length = 4*n := by
    simp [List.length_flatMap,Nat.mul_comm]
  rw [List.getElem?_append_right (by rw [hlen]; omega),hlen,show 4*n+3*i+j-4*n = 3*i+j by omega,
    List.flatMap_def,flatten_getElem? (n := 3) (fun l hl => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl; simp) hj]
  simp [hi,hj]

theorem Visit.load_log (v : Visit ℓ d t x c base) (hi : i < active (count ℓ t.1) c t.2) (hj : j < 4) :
    ∃ pc, v.path.log[loadPos v.path i j]? = some (pc,some ⟨.load (.sp .global) 4 1,[address i j]⟩) := by
  apply log_at
  rw [v.transfers,List.getElem?_map,tensors_load_at hi hj]
  rfl

theorem Visit.store_log (v : Visit ℓ d t x c base) (hi : i < active (count ℓ t.1) c t.2) (hj : j < 3) :
    ∃ pc, v.path.log[storePos v.path (active (count ℓ t.1) c t.2) i j]? =
      some (pc,some ⟨.store .global 4 1,[address i (j+1)]⟩) := by
  apply log_at
  rw [v.transfers,List.getElem?_map,tensors_store_at hi hj]
  rfl

theorem Visit.live_at (v : Visit ℓ d t x c base) {k : Nat} (hk : k < v.path.log.length) :
    base+k < rs.length ∧ x.Live (base+k) := by
  have h : base+v.path.log.length ≤ rs.length := by simpa [pathCode] using v.segment.live.1
  have hn : base+k < rs.length := by omega
  exact ⟨hn,v.segment.live.earlier (by simp only [pathCode,List.length_map]; omega)⟩

theorem Visit.bytes (v : Visit ℓ d t x c base) (hc : Setup ℓ d) (hd : Parameters d)
    (hi : i < active (count ℓ t.1) c t.2) (hj : j < 4) :
    ∃ fp, (ℓ.env d t.1 t.2).bytes (.sp .global) 4 4 ((address i j).eval (values ℓ t c)) = some fp ∧
      bytesAt ℓ (elemAddr ℓ t.1 (c+t.2.val+512*i) j) 4 = some fp := by
  have hmod := v.aligned
  obtain ⟨fp,hfp,-⟩ := tensor_bytes hc hd v.inRange (by omega) hi hj
  refine ⟨fp,hfp,?_⟩
  rw [address_eval hc v.inRange (hi.trans_le (min_le_left _ _))
    ((active_iff (hi.trans_le (min_le_left _ _))).mp hi) hj] at hfp
  obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp hfp
  have he (a : Nat) : (ℓ.env d t.1 t.2).locate (.sp .global) 1 a = ℓ.allocLoc 1 a := by
    cases h : (d.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 (.sp .global) 1 a with
    | none => simp [KLaunch.env,Front.threadEnv,KLaunch.locate,h]
    | some l =>
      have hl : (ℓ.env d t.1 t.2).locate (.sp .global) 1 a = some l := by
        simp [KLaunch.env,Front.threadEnv,KLaunch.locate,h]
      exact hl.trans (KDecoded.global_alloc hd.2.2.2 (param_space d) hl).symm
  simpa only [bytesAt,elemAddr,he] using hm

theorem Visit.load_word (v : Visit ℓ d t x c base) (hc : Setup ℓ d) (hd : Parameters d)
    (hi : i < active (count ℓ t.1) c t.2) {a : Operand} (hj : a.index < 4) :
    let j := a.index
    let pos := loadPos v.path i j
    ∃ fp rv n, bytesAt ℓ (elemAddr ℓ t.1 (c+t.2.val+512*i) j) 4 = some fp ∧
      rs[base+pos]? = some ⟨[[.acc ⟨fp,.read .weak .ret rv⟩]],[]⟩ ∧ Loaded 4 rv n ∧
      ∀ w, Origin.Gives x base (leaf (ℓ.arg 10) (pathCode d.body v.path) v.path i a) w → w = n := by
  dsimp only
  obtain ⟨pc,hlog⟩ := v.load_log hi hj
  obtain ⟨hlt,hlive⟩ := v.live_at (List.getElem?_eq_some_iff.mp hlog).1
  obtain ⟨-,hs⟩ := v.follows.atPC hlog hlive
  obtain ⟨fp,hbytes,hfp⟩ := v.bytes hc hd hi hj
  obtain ⟨reg,rv,n,⟨g,addr,hcode⟩,hn,hr,hreg⟩ :=
    seen_load hs hbytes (x.step (List.getElem?_eq_getElem hlt))
  refine ⟨fp,rv,n,hfp,by rw [List.getElem?_eq_getElem hlt,hr],hn,?_⟩
  intro w hw
  have hget : (pathCode d.body v.path)[loadPos v.path i a.index]? = some (g,.ld .weak (.sp .global) 4 [reg] addr) := by
    have hp := (v.follows.atPC hlog hlive).1
    rw [hp,(ℓ.kenv d t.1 t.2).code] at hcode
    simp [pathCode,hlog,hcode]
  simp only [leaf,ite_eq_left hj,Origin.result,hget] at hw
  have he := Origin.gives_source.mp hw
  simpa [Instr.dsts,TState.val,← Nat.add_assoc,hreg,eq_comm] using he

theorem Visit.store_word (v : Visit ℓ d t x c base) (hc : Setup ℓ d) (hd : Parameters d)
    (hi : i < active (count ℓ t.1) c t.2) (hj : j < 3) :
    let code := pathCode d.body v.path
    let pos := storePos v.path (active (count ℓ t.1) c t.2) i j
    ∃ fp w, bytesAt ℓ (elemAddr ℓ t.1 (c+t.2.val+512*i) (j+1)) 4 = some fp ∧
      rs[base+pos]? = some ⟨[[.acc ⟨fp,.write .weak (w % 2^32)⟩]],[]⟩ ∧
      Origin.Gives x base ((outputExpr (ℓ.arg 10) j).origin (leaf (ℓ.arg 10) code v.path i)) w := by
  obtain ⟨pc,hlog⟩ := v.store_log hi hj
  obtain ⟨hlt,hlive⟩ := v.live_at (List.getElem?_eq_some_iff.mp hlog).1
  obtain ⟨-,hs⟩ := v.follows.atPC hlog hlive
  obtain ⟨fp,hbytes,hfp⟩ := v.bytes hc hd hi (by omega : j+1 < 4)
  obtain ⟨a,w,⟨g,addr,hcode⟩,hw,hr⟩ :=
    seen_store hs hbytes (x.step (List.getElem?_eq_getElem hlt))
  refine ⟨fp,w,hfp,by rw [List.getElem?_eq_getElem hlt,hr],?_⟩
  have hget : (pathCode d.body v.path)[storePos v.path (active (count ℓ t.1) c t.2) i j]? =
      some (g,.st .weak (.sp .global) 4 addr [a]) := by
    have hp := (v.follows.atPC hlog hlive).1
    rw [hp,(ℓ.kenv d t.1 t.2).code] at hcode
    simp [pathCode,hlog,hcode]
  have hk : storePos v.path (active (count ℓ t.1) c t.2) i j ≤ (pathCode d.body v.path).length :=
    (List.getElem?_eq_some_iff.mp hget).1.le
  obtain ⟨b,hb,ht⟩ := v.segment.inputs (fun _ => false) hk
  rw [Origin.tables_get] at hb
  obtain ⟨srcs,hsrcs,rfl⟩ := Option.map_eq_some_iff.mp hb
  have hm := v.arithmetic i hi j hj
  simp only [storeMatches,hget,hsrcs,decide_eq_true_eq] at hm
  rw [← hm, ← Origin.read_bank]
  have hu := ht.reads (as := [a]) (ns := [w]) (by simp [hw])
  exact (List.forall₂_cons.mp hu).1

private theorem calls_sorted (p : Path) : (calls p).Pairwise (fun a b => a.1 < b.1) := by
  unfold calls
  apply List.Pairwise.filterMap (R := fun a b => a.2 < b.2)
  · rintro ⟨⟨_,a⟩,i⟩ ⟨⟨_,b⟩,j⟩ hij u hu v hv
    obtain ⟨_,rfl,rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨_,rfl,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact hij
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt
    simpa only [List.getElem_zipIdx, Nat.zero_add] using hlt

theorem Visit.load_before_store (v : Visit ℓ d t x c base)
    (hi : i < active (count ℓ t.1) c t.2) {q : Nat} (hj : j < 4) (hq : q < 3) :
    loadPos v.path i j < storePos v.path (active (count ℓ t.1) c t.2) i q := by
  let n := active (count ℓ t.1) c t.2
  have h (a : Nat) (h : ((tensors n).map Transfer.call)[a]?.isSome) : a < (calls v.path).length := by
    rw [← v.transfers,List.getElem?_map,Option.isSome_map] at h
    obtain ⟨_,hr⟩ := Option.isSome_iff_exists.mp h
    exact (List.getElem?_eq_some_iff.mp hr).1
  have h1 := h (4*i+j) (by rw [List.getElem?_map,tensors_load_at hi hj]; rfl)
  have h2 := h (4*n+3*i+q) (by rw [List.getElem?_map,tensors_store_at hi hq]; rfl)
  unfold loadPos storePos
  change ((calls v.path)[4*i+j]?.map Prod.fst).getD 0 < ((calls v.path)[4*n+3*i+q]?.map Prod.fst).getD 0
  simpa only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,Option.map_some,Option.getD_some] using
    List.pairwise_iff_getElem.mp (calls_sorted v.path) _ _ h1 h2 (by omega)

theorem entry_no_write (hc : Setup ℓ d) (hd : Parameters d) {p : Path}
    (hlive : x.Live rs.length) (hf : x.Follows 0 (values ℓ t 0) p)
    (hcall : (calls p).map (some ∘ Prod.snd) = (params (ℓ.arg 10)).map Transfer.call)
    {pos st k w : Nat} {fp : List Loc} (hh : pos < p.log.length) :
    (pos,st,k,Ev.acc ⟨fp,.write .weak w⟩) ∉ positions rs := by
  intro h
  obtain ⟨r,stage,hr,hst,he,-⟩ := positions_pair h h
  have hlt := (List.getElem?_eq_some_iff.mp hr).1
  cases hp : p.log[pos] with
  | mk pc call =>
    have hlog : p.log[pos]? = some (pc,call) := by simp [List.getElem?_eq_getElem hh,hp]
    have hs := (hf.atPC hlog (by simpa only [Nat.zero_add] using hlive.earlier hlt.le)).2
    simp only [Nat.zero_add] at hs
    cases call with
    | none =>
      obtain rfl := hs.2 _ _ (x.step hr)
      simp at hst
    | some a =>
      obtain ⟨u,hu,huc⟩ := List.mem_map.mp
        (hcall ▸ List.mem_map_of_mem (f := some ∘ Prod.snd) (calls_mem.mpr ⟨pc,hlog⟩))
      cases u with
      | store =>
        simp [params,scalar,pointer] at hu
      | load sp width addr value =>
        cases huc
        obtain ⟨ls,hl,-⟩ := params_ok hc hd _ hu
        obtain ⟨_,_,_,_,_,rfl,_⟩ := seen_load hs hl (x.step hr)
        cases st <;> simp at hst
        subst stage
        cases k <;> simp at he

#print axioms Visit.load_before_store
#print axioms entry_no_write

#print axioms Visit.load_word
#print axioms Visit.store_word

end Lachesis.Adam
