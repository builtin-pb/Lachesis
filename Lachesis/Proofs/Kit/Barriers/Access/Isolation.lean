import Proofs.Kit.Copy
import Proofs.Kit.Matrix.Operands
import Proofs.Kit.Barriers.Access.Offsets
import Proofs.Kit.Barriers.Program.WatchProof

/-!
# A lower bound on all shared addresses of tensor operations

Both swizzles only change the low seven bits. A byte may land before
the start of the operand, but never in any earlier 128-byte row.
-/

namespace Lachesis

private theorem swizzled {n m : Nat} (lt : m < 128) : (n ^^^ m) / 128 = n / 128 := by
  change (n ^^^ m) / 2 ^ 7 = n / 2 ^ 7
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt lt, Nat.xor_zero]

theorem Tmap.row_le {m : Tmap} {cs : List Int} {a b : Nat} {g : Option Nat} {xs}
    (h : m.bytes cs a = some xs) (mem : (g,b) ∈ xs) : a / 128 ≤ b / 128 := by
  simp only [bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,⟨⟩,ok,rfl⟩ := h
  have valid := (Option.guard_eq_some' _).mp ok
  obtain ⟨⟨q,i⟩,_,belongs⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,pair⟩ := List.mem_map.mp belongs
  obtain ⟨_,rfl⟩ := Prod.mk.inj pair
  have bound (l : Nat) : l/128 % (m.span/m.atom) * m.atom < 128 := by
    have sizes := valid.1.1
    simp only [List.contains_iff_mem, List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at sizes
    rcases sizes with ⟨sp,at'⟩ | ⟨sp,at'⟩ | ⟨sp,at'⟩ | ⟨sp,at'⟩ | ⟨sp,at'⟩ | h
    all_goals first | contradiction | (rw [sp,at']; omega)
  rw [swizzled (bound _)]
  exact Nat.div_le_div_right (by omega)

theorem Desc.row_le {d : Desc} {x : Nat} {k : MmaKind} {tr : Bool} {m a : Nat}
    (h : Desc.of x = some d) (mem : a ∈ d.offsets k tr m) : d.start / 128 ≤ a / 128 := by
  obtain ⟨r,_,hs⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
  have widths : d.swizzle ∈ [0,32,64,128] := by
    simp only [Desc.of,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,hw⟩ := h
    split at hw <;> simp only [Option.bind_some,Option.some.injEq,Option.bind_none] at hw <;> first | contradiction | (subst d; simp)
  apply le_trans _ (Nat.div_le_div_right (Nat.le_add_right _ _))
  unfold Desc.address
  simp only
  have raw (n : Nat) (le : d.start ≤ n) :
      d.start / 128 ≤ (if d.swizzle = 0 then n else
        n ^^^ (16 * ((n / 128 + 8 - d.base) % (d.swizzle / 16)))) / 128 := by
    split
    · exact Nat.div_le_div_right le
    · rename_i nz
      have lt : 16 * ((n / 128 + 8 - d.base) % (d.swizzle / 16)) < 128 := by
        simp only [List.mem_cons,List.not_mem_nil] at widths
        rcases widths with hw | hw | hw | hw | h <;> first | contradiction | (rw [hw]; omega)
      rw [swizzled lt]
      exact Nat.div_le_div_right le
  apply raw
  split_ifs <;> omega

end Lachesis

/-! ## Both directions of a tensor copy, including the fill -/

namespace Lachesis.Flow.Barriers.Marked

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat}
  {dst src mb : Src Nat} {cs : List (Src Nat)}
  {batch : List (Option Nat × Nat)} {x y : Nat} {fp : List Loc} {m : Option Tmap}

local notation "e" => ℓ.env d c t

private theorem filled {z : (Option Nat × Nat) → Bool}
    (copy : (e).copies s (.sp .shared) (.sp .global) x y m (.tile [cs]) = some batch)
    (test : p.band.above x)
    (out : (batch.filter z).mapM (fun a => (e).locate (.sp .shared) 1 a.2) = some fp) :
    p.loc ∉ fp := by
  intro mem
  obtain ⟨⟨j,b⟩,part,atB⟩ := mapM_mem out _ mem
  simp only [Env.copies_tile,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at copy
  obtain ⟨_,_,_,_,_,_,_,_,hit⟩ := copy
  exact high test (Tmap.row_le hit (List.mem_filter.mp part).1) atB

private theorem collected {z : (Option Nat × Nat) → Bool}
    (copy : (e).copies s (.sp .global) (.sp .shared) x y m (.tile [cs]) = some batch)
    (test : p.band.above y)
    (input : ((batch.filter z).filterMap (·.1)).mapM ((e).locate (.sp .shared) 1) = some fp) :
    p.loc ∉ fp := by
  intro mem
  obtain ⟨b,part,atB⟩ := mapM_mem input _ mem
  obtain ⟨⟨j,a⟩,hc,rfl⟩ := List.mem_filterMap.mp part
  have selected := (List.mem_filter.mp hc).1
  simp only [Env.copies_tile,Win.sp.injEq,reduceCtorEq,ite_false,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,rfl⟩ := copy
  obtain ⟨⟨o,sh⟩,inTile,eq⟩ := List.mem_filterMap.mp selected
  obtain ⟨_,_,pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  exact high test (Tmap.row_le hit inTile) atB

private theorem global_dst {z : (Option Nat × Nat) → Bool}
    (out : (batch.filter z).mapM (fun a => (e).locate (.sp .global) 1 a.2) = some fp) :
    p.loc ∉ fp := by
  intro mem
  obtain ⟨_,_,loc⟩ := mapM_mem out _ mem
  exact nonshared (by decide) loc

/-- A tile copy's map, read in memory, lies in `.global`. -/
private theorem global_bytes {al k a} (h : (e).bytes (.sp .global) al k a = some fp) : p.loc ∉ fp := by
  intro mem
  obtain ⟨_,_,find⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,loc⟩ := mapM_mem find _ mem
  exact nonshared (by decide) loc

/-- A copy that has bytes moves its map's. -/
private theorem picked {o : Option (List (Option Nat × Nat))} {v : Option Val}
    (h : (o <|> v.map fun _ => []) = some batch) (ok : o.isSome) : o = some batch := by
  cases o <;> simp_all

theorem tileIn
    (h : p.Inspected g (.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false) s)
    (ht : Took e s (.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false) r s') :
    p.Fits (g,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,m,hx,hm,rfl⟩ := Warp.mapM_two v
  obtain ⟨above,permit⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨⟨vm,vs⟩,step⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    show (some mb).mapM (s.val e) = some (some m) by simp [hm],
    Option.mapM_none,Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,lm,hlm,_,_,batch,copy,ls,hs,⟨⟩,hw,us,hu,rfl,_⟩ := step
  obtain ⟨⟨v,y⟩,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff,Bool.false_eq_true,ite_false,
    List.partition_eq_filter_filter] at hu
  obtain ⟨_,⟨ld,hd,lf,hl,_,⟨_,⟨fp,hf,rfl⟩,rfl⟩,rfl⟩,_,rfl,rfl⟩ := hu
  refine ⟨by simp,?_⟩
  intro u part ac ha mem
  cases List.mem_singleton.mp part
  rcases List.mem_append.mp ha with rd | ha
  · simp only [Option.mem_toList,Option.bind_eq_some_iff,Option.map_eq_some_iff] at rd
    obtain ⟨l,rfl,_,_,rfl⟩ := rd
    simp at hlm
    split at hlm <;> simp at hlm
    exact (global_bytes hlm mem).elim
  obtain ⟨ok,ha⟩ := List.mem_ite_nil_right.mp ha
  have copy := picked copy ok
  rcases List.mem_append.mp ha with data | fill
  · simp at data
    rcases data with rfl | rfl | rfl
    · obtain ⟨_,_,loc⟩ := mapM_mem hs _ mem
      exact (nonshared (by decide) loc).elim
    · exact (filled copy above hd mem).elim
    · exact .inl ⟨(allowed (o := .counter) permit (.inl rfl) hf mem).1,_,_,_,rfl⟩
  split at fill <;> simp at fill
  subst ac
  exact (filled copy above hl mem).elim

theorem tileOut
    (h : p.Inspected g (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) s)
    (ht : Took e s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) r s') :
    p.Fits (g,.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨⟨vm,vs⟩,step⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.partition_eq_filter_filter,
    Option.mapM_none,Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,lm,hlm,_,_,batch,copy,ls,hs,⟨⟩,hw,us,hu,rfl,_⟩ := step
  obtain ⟨⟨v,y⟩,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
  obtain ⟨_,⟨ld,hd,lf,hl,rfl⟩,_,rfl,rfl⟩ := hu
  refine ⟨by simp,?_⟩
  intro u part ac ha mem
  cases List.mem_singleton.mp part
  rcases List.mem_append.mp ha with rd | ha
  · simp only [Option.mem_toList,Option.bind_eq_some_iff,Option.map_eq_some_iff] at rd
    obtain ⟨l,rfl,_,_,rfl⟩ := rd
    simp at hlm
    split at hlm <;> simp at hlm
    exact (global_bytes hlm mem).elim
  obtain ⟨ok,ha⟩ := List.mem_ite_nil_right.mp ha
  have copy := picked copy ok
  rcases List.mem_append.mp ha with data | fill
  · simp at data
    rcases data with rfl | rfl
    · exact (collected copy test hs mem).elim
    · exact (global_dst hd mem).elim
  split at fill <;> simp at fill
  subst ac
  exact (global_dst hl mem).elim

end Lachesis.Flow.Barriers.Marked

/-! ## Shared descriptors at any multiply -/

namespace Lachesis.Flow.Barriers.Marked

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat}
  {dst a b i en : Src Nat} {o : Nat} {atmem : Option Nat} {k : MmaKind}
  {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} {x : Mma} {fp : List Loc}

local notation "e" => ℓ.env d c t

private theorem output (h : (e).mmaCells x = some fp) : p.loc ∉ fp := by
  intro mem
  unfold Env.mmaCells at h
  obtain ⟨_,_,hit⟩ := mapM_mem h _ mem
  obtain ⟨_,atL,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  exact nonshared (by decide) atL

private theorem operand {tr n y} {xs : Desc → List Nat} (sub : ∀ dc, xs dc ⊆ dc.offsets k tr n)
    (high : p.band.descriptor y)
    (h : ((Desc.of y).bind fun dc =>
      (xs dc).mapM ((e).locate (.sp .shared) 1)) = some fp) : p.loc ∉ fp := by
  obtain ⟨dc,hd,hf⟩ := Option.bind_eq_some_iff.mp h
  simp only [Band.descriptor,hd,Option.any_some] at high
  intro mem
  obtain ⟨_,part,hit⟩ := mapM_mem hf _ mem
  exact Marked.high high (Desc.row_le hd (sub _ part)) hit

private theorem safeReads {rd : List (List Loc × AsyncOperand)} {op : AsyncOperand}
    (ha : x.aTmem = false → p.band.descriptor x.a) (hb : p.band.descriptor x.b)
    (hm : (e).mmaReads x = some rd) (part : (fp,op) ∈ rd) : p.loc ∉ fp := by
  have hw : (e).window = 0 := KLaunch.window_one p.shape _ _ _
  simp only [Env.mmaReads,List.getElem?_cons_zero,List.length_singleton,Nat.div_one,Side.own,hw,
    Nat.zero_add,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at hm
  split at hm
  all_goals
    obtain ⟨as,has,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨bs,hbs,hm⟩ := Option.bind_eq_some_iff.mp hm
    split at hm
    case' isTrue => obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp hm
  all_goals
    split at hm
    case' h_2 =>
      simp only [Option.bind_eq_some_iff,mapM_some_self,Option.some.injEq] at hm
      obtain ⟨_,⟨fa,hfa,rfl⟩,_,⟨fb,hfb,rfl⟩,rfl⟩ := hm
      rcases List.mem_append.mp part with part | scale
      swap
      · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at scale
        rcases scale with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> intro mem
        · obtain ⟨_,_,loc⟩ := mapM_mem hfa _ mem; exact nonshared (by decide) loc
        · obtain ⟨_,_,loc⟩ := mapM_mem hfb _ mem; exact nonshared (by decide) loc
    case' h_1 => cases hm; rw [List.append_nil] at part
  all_goals
    rcases List.mem_cons.mp part with ma | later
    · obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp has
      cases ma
      first
        | (obtain ⟨_,span,tm⟩ := Option.bind_eq_some_iff.mp hit
           rw [mapM_some_self] at tm
           cases tm
           exact cells span)
        | exact operand (k := x.kind) (tr := x.transA) (n := x.m) (fun _ => Desc.offsets_sub _) (ha (Bool.eq_false_iff.mpr ‹_›)) hit
    rcases List.mem_append.mp later with mb | mc
    · obtain ⟨side,mem,hit⟩ := mapM_mem hbs _ mb
      cases List.mem_singleton.mp mem
      obtain ⟨_,eq,pr⟩ := Option.map_eq_some_iff.mp hit
      cases pr
      exact operand (k := x.kind) (tr := x.transB) (n := x.n) (fun _ => Desc.offsets_sub _) hb eq
    first
      | exact (List.not_mem_nil mc).elim
      | (obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp hcs
         split at mc <;> simp at mc
         rw [mc.1]
         exact output hit)

private theorem descriptors
    (h : p.Inspected g (.mma k dst o a atmem b i ms sc en) s)
    (hx : (e).mmaOf s k dst o a atmem b i ms sc en = some x) :
    (x.aTmem = false → p.band.descriptor x.a) ∧ p.band.descriptor x.b := by
  obtain ⟨av,bv,ha,hb,tmem,hxa,rfl⟩ := mmaOf_ab hx
  cases atmem
  · obtain ⟨_,v,test⟩ := h rfl
    obtain ⟨_,_,h₁,h₂,rfl⟩ := Warp.mapM_two v
    cases h₁.symm.trans hb
    cases h₂.symm.trans ha
    obtain ⟨highB,highA⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨fun _ => hxa rfl ▸ highA,highB⟩
  · obtain ⟨_,v,test⟩ := h rfl
    obtain ⟨_,h₁,rfl⟩ := Warp.mapM_one v
    cases h₁.symm.trans hb
    exact ⟨(by intro eq; rw [tmem] at eq; cases eq),test⟩

theorem multiply
    (h : p.Inspected g (.mma k dst o a atmem b i ms sc en) s)
    (ht : Took e s (.mma k dst o a atmem b i ms sc en) r s') :
    p.Fits (g,.mma k dst o a atmem b i ms sc en) r := by
  obtain ⟨cs,step⟩ := ht
  obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨ha,hb⟩ := descriptors h hx
  obtain ⟨_,_,_,_,_,_,_,read,_,write,_,_,_,rfl,_⟩ := mmaStep_cases (by simp [KLaunch.env,threadEnv,p.unpaired]) hx step
  refine ⟨by simp,?_⟩
  intro u part ac here mem
  cases List.mem_singleton.mp part
  rcases List.mem_append.mp here with rd | wr
  · obtain ⟨⟨⟨_,_⟩,_⟩,inR,rfl⟩ := List.mem_map.mp rd
    exact (safeReads ha hb read (List.of_mem_zip inR).1 mem).elim
  split at wr <;> simp at wr
  subst ac
  exact (output write mem).elim

end Lachesis.Flow.Barriers.Marked

/-! ## The footprint audit covers every supported step, even a last fault -/

namespace Lachesis.Flow.Barriers.Marked

open Front Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat} {i : Instr Nat}
  {inp : Inputs} {place : LocalWord → List Loc}

local notation "e" => ℓ.env d c t

private theorem skip {w : Space} {k xs a}
    (h : p.Inspected g (.st .weak (.sp w) k a xs) s)
    (ht : Took e s (.st .weak (.sp w) k a xs) r s') : p.Fits (g,.st .weak (.sp w) k a xs) r := by
  cases w
  case shared => exact store h ht
  all_goals exact unchanged (fun _ => rfl) ht

private theorem read {w : Win} {k ds a}
    (h : p.Inspected g (.ld .weak w k ds a) s)
    (ht : Took e s (.ld .weak w k ds a) r s') : p.Fits (g,.ld .weak w k ds a) r := by
  cases w with
  | sp w =>
    cases w
    case shared => exact load h ht
    all_goals exact unchanged (fun _ => rfl) ht
  | _ =>
    obtain ⟨_,args,deny⟩ := h rfl
    obtain ⟨_,_,rfl⟩ := Warp.mapM_one args
    contradiction

set_option maxHeartbeats 500000 in
theorem inspected {u} (A : Addressed e inp place) (supports : uses i = some u)
    (h : p.Inspected g i s) (ht : Took e s i r s') : p.Fits (g,i) r := by
  unfold uses at supports
  split at supports
  case' h_10 =>
    obtain ⟨port_,he,_⟩ := Option.bind_eq_some_iff.mp supports
    fun_cases port i <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
    all_goals try contradiction
    · exact read h ht
    · exact skip h ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact init h ht
    · exact arrive (.inl rfl) h ht
    · exact parity h ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact tileIn h ht
    · exact tileOut h ht
    · exact commit h ht
    · exact grant h ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
    · exact multiply h ht
    · exact unchanged (fun _ => rfl) ht
    · exact unchanged (fun _ => rfl) ht
  case' h_3 =>
    obtain ⟨args,v,test⟩ := h rfl
    obtain ⟨_,_,rfl⟩ := Warp.mapM_one v
    contradiction
  case h_8 => exact cancel A h ht
  case h_9 => exact arrive (.inr rfl) h ht
  all_goals exact unchanged (fun _ => rfl) ht

end Lachesis.Flow.Barriers.Marked
