import Proofs.Kit.Copy
import Proofs.Kit.Barriers.Trace.Emission
import Proofs.Kit.Warp.Transfer
import Proofs.Kit.Warp.Count
import Front.Kernel
import Proofs.Kit.Launch

/-! # From the observed operands of direct barriers to the actual record -/

namespace Lachesis.Front.KLaunch

theorem window_one {ℓ : KLaunch} (shape : ℓ.cluster = (1,1,1)) (d : KDecoded) (c t : Nat) :
    (ℓ.env d c t).window = 0 := by
  change ℓ.clusters.rank c * _ = _
  simp [clusters,shape]

theorem mapa_one {ℓ : KLaunch} (shape : ℓ.cluster = (1,1,1)) (d : KDecoded) (c t : Nat) :
    (ℓ.env d c t).mapa = mapaOf 1 := by
  change mapaOf (PTX.vol ℓ.cluster) = _
  rw [shape]
  rfl

/-- In clusters of one CTA, a `try_cancel … ::all` reaches its own CTA alone. -/
theorem everyCta_one {ℓ : KLaunch} (shape : ℓ.cluster = (1,1,1)) (d : KDecoded) (c t : Nat) :
    (ℓ.env d c t).everyCta = 1 := by
  simp only [Env.everyCta, mapa_one shape, window_one shape]
  decide

end Lachesis.Front.KLaunch

namespace Lachesis.Flow.Barriers

open Exec.Protocol

/-- Assumptions of the single-block address interpretation, restricted
to successful address resolution. Modes do not enter this part. -/
structure Addressed {L : Type} (e : Env Nat L) (inp : Inputs) (place : LocalWord → List L) : Prop where
  bytes : ∀ {w a fp}, w = .sp .shared ∨ w = .cluster → inp.base ≤ a →
    e.bytes w 8 8 a = some fp → fp = place (.mb (a-inp.base))
  rank : ∀ {a b}, e.mapa a 0 = some b → b = a
  bar : ∀ id, place (.bar id.val) = [e.bar id]
  full : weight e = 1
  size : e.ctaSize = inp.blockSize
  every : e.everyCta = 1

variable {L : Type} {e : Env Nat L} {inp : Inputs} {place : LocalWord → List L} {s s' : State}
  {r : StepOut L} {ps : List Pulse} {i : Instr Nat}

def reports (e : Env Nat L) (inp : Inputs) (s : State) (i : Instr Nat) :=
  (uses i).bind fun u => u.observe inp (s.val e)

namespace Addressed

variable (A : Addressed e inp place)

include A

theorem arrive {sp d a k tx} (hw : sp = .sp .shared ∨ sp = .cluster)
    (ho : (arrival [a,k,tx]).observe inp (s.val e) = some ps)
    (ht : Took e s (.arrive (.strong (.relaxed,.release) .cta) sp d a k tx) r s') :
    ∃ z v, Emits r place ps z v := by
  obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨x,y,t,hx,hy,htx,rfl⟩ := Warp.mapM_three hns
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨⟨⟩,hb,rfl⟩ := h
  obtain ⟨⟨v,m⟩,hm⟩ := ht
  simp only [Instr.step,hx,hy,htx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨fp,hf,c,hc,rfl,_⟩ := hm
  have val : c.val = y % 2^32 := by
    unfold mbCount at hc
    split at hc <;> first | cases hc; rfl | contradiction
  rw [A.bytes hw ((Option.guard_eq_some' _).mp hb) hf,val]
  exact Emits.arrival _ _ _

theorem parity {d a q hint}
    (ho : reports e inp s (.waitLoop .acquire .cta d a .parity q [] d false hint) = some ps)
    (ht : Took e s (.waitLoop .acquire .cta d a .parity q [] d false hint) r s') :
    ∃ z v, Emits r place ps z v := by
  simp only [reports,uses,port,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Uses.observe,onAddress] at ho
  obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨x,b,hx,hb,rfl⟩ := Warp.mapM_two hns
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨⟨⟩,hle,⟨⟩,hbit,rfl⟩ := h
  obtain ⟨⟨v,w⟩,hm⟩ := ht
  simp only [Instr.step,hx,hb,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨fp,hf,_,_,_,_,_,_,rfl,_⟩ := hm
  rw [A.bytes (.inl rfl) ((Option.guard_eq_some' _).mp hle) hf,Phase.odd,
    Nat.mod_eq_of_lt ((Option.guard_eq_some' _).mp hbit)]
  exact Emits.parity _ _ _ _

theorem sync {b n wait} (ho : reports e inp s (.bar b n wait) = some ps)
    (ht : Took e s (.bar b n wait) r s') (ok : s'.fault = false) :
    ∃ z v, Emits r place ps z v := by
  cases wait
  case red => simp [reports,uses,port] at ho
  all_goals
    simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe] at ho
    obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨x,y,hx,hy,rfl⟩ := Warp.mapM_two hns
    cases h
    obtain ⟨⟨mt,u,v⟩,hm⟩ := ht
    simp only [Instr.step,hy,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def] at hm
    obtain ⟨id,hid,c,hc,hm⟩ := hm
    have hval : id.val = x % 2^32 := by
      simp only [TState.barId,hx,Option.bind_eq_bind,Option.bind_some] at hid
      split at hid <;> first | cases hid; rfl | contradiction
    have hsize : c = if y % 2^32 = 0 then inp.blockSize else y % 2^32 := by
      rw [Env.barCount,A.size] at hc
      split_ifs at hc ⊢ <;> exact (Option.some.inj hc).symm
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨_,_,_,_,_,_,hm⟩ := hm
    split at hm <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
    case isFalse => contradiction
    rw [← hval,A.full,hsize]
    have ans := Emits.bar (A.bar id)
      (first := [meetEv e s id.val mt.1, .acc ⟨[e.meet s.meets],.rmw .weak .rendezvousArrive none mt.2.1⟩])
      (next := [.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached e.peers)) mt.2.2⟩])
      (by simp [meetEv,separate,other,contribution]) (by simp [separate,phaseTest])
      (y % 2^32) (if y % 2^32 = 0 then inp.blockSize else y % 2^32) 1
    first | exact ans true u v | exact ans false u v

end Addressed

end Lachesis.Flow.Barriers

/-!
## One shared array in a single-CTA cluster

A successful barrier operand names eight aligned bytes of that array.
Whole warps contribute one arrival per lane. Each named barrier is a
separate location. These facts require no bound on the dynamic offset.
-/

namespace Lachesis

open Front Exec.Protocol

def Exec.Protocol.LocalWord.fp (v : String) (c : Nat) : LocalWord → List Loc
  | .bar b => if h : b < 16 then [.bar c ⟨b,h⟩] else []
  | .mb b => if b % 8 = 0 then (List.range 8).map fun i => .byte v (some (c,none)) (b+i) else []

theorem Exec.Protocol.LocalWord.apart {v c c' w w' l}
    (h : l ∈ LocalWord.fp v c w) (h' : l ∈ LocalWord.fp v c' w') : c = c' ∧ w = w' := by
  cases w <;> cases w' <;> simp only [LocalWord.fp] at h h' <;> split at h <;> split at h' <;>
    simp only [List.mem_map,List.mem_range,List.mem_singleton,List.not_mem_nil] at h h'
  · obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨i,hi,he⟩ := h'
    simp only [Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at he
    exact ⟨he.2.1.1.symm,congrArg _ (by omega)⟩
  · obtain ⟨_,_,rfl⟩ := h
    contradiction
  · obtain ⟨_,_,rfl⟩ := h'
    contradiction
  · subst l
    simp only [Loc.bar.injEq,Fin.mk.injEq] at h'
    exact ⟨h'.1,congrArg _ h'.2⟩

namespace Flow.Barriers

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {w : Win} {al a : Nat} {l : Loc}
  {v : String} {base bytes align : Nat} {init : List (Fin 256)}

/-- Invert resolution. Failure points are handled in the separate
proof of continuation, never by the protocol proof. -/
theorem resolved (shape : ℓ.cluster = (1,1,1))
    (single : ((d.vars ℓ.dyn).vars.filter (·.space == .shared)) =
        [⟨v,.shared,base,bytes,align,init⟩])
    (hw : w = .sp .shared ∨ w = .cluster)
    (hit : (ℓ.env d c t).locate w al a = some l) :
    base ≤ a ∧ (a-base) % al = 0 ∧ l = .byte v (some (c,none)) (a-base) := by
  change ℓ.locate d c t w al a = _ at hit
  have hwnd : a < PTX.ctaSharedWindow := by
    rcases hw with rfl | rfl <;>
      simp only [KLaunch.locate,Vars.locateIn,KLaunch.clusters,shape,Clusters.rank_one,PTX.vol] at hit <;>
      split at hit <;> try contradiction
    all_goals unfold PTX.ctaSharedWindow at *; omega
  rcases hw with rfl | rfl <;>
    simp [KLaunch.locate,Vars.locateIn,Vars.locate,single,KLaunch.clusters,shape,PTX.vol,Nat.div_eq_of_lt hwnd,Nat.mod_eq_of_lt hwnd] at hit
  all_goals exact ⟨by omega,hit.1.2,hit.2.symm⟩

variable (shape : ℓ.cluster = (1,1,1)) (single : ((d.vars ℓ.dyn).vars.filter (·.space == .shared)) =
    [⟨v,.shared,base,bytes,align,init⟩]) (hw : w = .sp .shared ∨ w = .cluster)
  {k n : Nat} {fp : List Loc} {ls : List (List Loc)}

include shape single hw

private theorem run_bytes (ge : base ≤ a)
    (found : (List.range k).mapM (fun j => (ℓ.env d c t).locate w 1 (a+j)) = some fp) :
    fp = (List.range k).map (fun i => .byte v (some (c,none)) (a-base+i)) := by
  obtain ⟨len,entries⟩ := mapM_getElem? found
  apply List.ext_getElem (by simp [len])
  intro j hj hj'
  have h : j < (List.range k).length := len ▸ hj
  have he := entries j
  rw [List.getElem?_eq_getElem h,Option.bind_some,List.getElem?_eq_getElem hj] at he
  rw [(resolved shape single hw he).2.2,List.getElem_map]
  congr 1
  omega

theorem shared_bytes (ge : base ≤ a)
    (found : (ℓ.env d c t).bytes w al k a = some fp) :
    (a-base) % al = 0 ∧ fp = (List.range k).map (fun i => .byte v (some (c,none)) (a-base+i)) := by
  unfold Env.bytes at found
  obtain ⟨⟨⟩,ha,hf⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((Option.guard_eq_some' _).mp ha)
  exact ⟨(resolved shape single hw hl).2.1,run_bytes shape single hw ge hf⟩

theorem shared_elems (ge : base ≤ a)
    (found : (ℓ.env d c t).elems w k n a = some ls) :
    ls = (List.range n).map fun i =>
      (List.range k).map fun j => .byte v (some (c,none)) (a-base+i*k+j) := by
  obtain ⟨_,_,hf⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨len,entries⟩ := mapM_getElem? hf
  apply List.ext_getElem (by simp [len])
  intro i hi hi'
  have h : i < (List.range n).length := len ▸ hi
  have he := entries i
  rw [List.getElem?_eq_getElem h,Option.bind_some,List.getElem?_eq_getElem hi] at he
  rw [run_bytes shape single hw (by omega) he,List.getElem_map]
  simp only [show ∀ j : Nat, a+j-base = a-base+j from fun _ => by omega]

omit single hw in
theorem single_array {inp : Inputs}
    (single : ((d.vars ℓ.dyn).vars.filter (·.space == .shared)) =
        [⟨v,.shared,inp.base,bytes,align,init⟩])
    (block : ℓ.nthreads = inp.blockSize) (whole : ℓ.nthreads % 32 = 0)
    (u : Fin ℓ.nctas × Fin ℓ.nthreads) :
    Addressed ((ℓ.prog d).env u) inp (LocalWord.fp v u.1) := by
  constructor
  · intro w a fp hw base found
    obtain ⟨aligned,eq⟩ := shared_bytes (c := u.1) (t := u.2) shape single hw base found
    rw [LocalWord.fp,ite_eq_left aligned]
    exact eq
  · intro a b hit
    change (ℓ.env d u.1 u.2).mapa a 0 = some b at hit
    rw [KLaunch.mapa_one shape] at hit
    unfold mapaOf at hit
    split at hit
    · have h : a < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow at *; omega
      simpa [Nat.mod_eq_of_lt h,eq_comm] using hit
    contradiction
  · exact fun id => by simp only [LocalWord.fp,dite_eq_left id.isLt]; rfl
  · simp [weight,Warp.peers whole]
  · change 32 * ((ℓ.nthreads + 31)/32) = _
    omega
  · exact KLaunch.everyCta_one shape d u.1 u.2

end Flow.Barriers

end Lachesis

/-!
## Transfer credit for every tile load

Each sample supplies exactly one element's bytes, including zero fill
outside the tensor. Only the map looked up by the step matters.
-/

namespace Lachesis

theorem Tmap.load_credit {m : Tmap} {cs : List Int} {sh : Nat} {batch : List (Option Nat × Nat)}
    (copy : m.bytes cs sh = some batch) :
    ∃ a ∈ m.axes.head?, batch.length =
      (m.axes.map (fun x => (x.box + x.step - 1) / x.step)).prod * a.stride := by
  let samples (x : Axis) := (x.box + x.step - 1) / x.step
  have count (axes : List Axis) :
      (axes.foldr (fun a qs => qs.flatMap fun q =>
        (List.range (samples a)).map (· :: q)) [[]]).length = (axes.map samples).prod := by
    induction axes with
    | nil => rfl
    | cons a axes ih =>
      simp only [List.foldr_cons,List.length_flatMap,List.length_map,List.length_range,
        List.map_const',List.sum_replicate_nat,ih,List.map_cons,List.prod_cons,Nat.mul_comm]
  unfold Tmap.bytes at copy
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at copy
  obtain ⟨a,ha,_,_,_,_,rfl⟩ := copy
  refine ⟨a,ha,?_⟩
  simp only [List.length_flatMap,List.length_map,List.length_range,List.map_const',
    List.sum_replicate_nat,List.length_zipIdx]
  exact congrArg (· * a.stride) (count m.axes)

namespace Flow.Barriers

/-- A returned credit only has to agree with the map at that address, which the launch places (the copy reads no map
in memory). No assumption on the rest of the maps in the launch. -/
def Credits {L : Type} (e : Env Nat L) (inp : Inputs) : Prop :=
  ∀ {src n}, inp.transferBytes src = some n → ∃ m, e.tmap src = some m ∧
    ∀ x ∈ m.axes.head?, (m.axes.map (fun y => (y.box + y.step - 1) / y.step)).prod * x.stride = n

theorem Credits.load {L : Type} {e : Env Nat L} {s : State} {inp : Inputs}
    (h : Credits e inp) {src dst n cs batch} (size : inp.transferBytes src = some n)
    (hit : e.copies s (.sp .shared) (.sp .global) dst src (e.tmap src) (.tile [cs]) = some batch) :
    batch.length = n := by
  obtain ⟨m,hm,hn⟩ := h size
  simp only [Env.copies_tile,hm,ite_true,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,_,h'⟩ := hit
  obtain ⟨x,hx,eq⟩ := Tmap.load_credit h'
  exact eq.trans (hn x hx)

end Flow.Barriers

end Lachesis

/-!
## Actual unit completions

The descriptor address determines the credit of a tile load.
The issue, destination and access number are read from the step. A
cancellation here has a single destination, the local CTA.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {L : Type} {e : Env Nat L} {inp : Inputs} {place : LocalWord → List L} {s s' : State}
  {r : StepOut L} {ps : List Pulse}

namespace Addressed

variable (A : Addressed e inp place)

include A

theorem commit {a}
    (ho : reports e inp s (.commit a none) = some ps)
    (ht : Took e s (.commit a none) r s') :
    ∃ z v, Emits r place ps z v := by
  simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe,onAddress] at ho
  obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one hns
  obtain ⟨⟨⟩,hle,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨ws,hm⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.mapM_none,Option.bind_some,Option.pure_def,
    Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨⟨⟩,hw,us,hu,rfl,_⟩ := hm
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
  obtain ⟨_,⟨fp,hf,rfl⟩,_,rfl,rfl⟩ := hu
  rw [A.bytes (.inr rfl) ((Option.guard_eq_some' _).mp hle) hf]
  exact Emits.signal (pre := []) (post := []) _ v .commit (by simp) (by simp)

/-- In the one-destination case the response and signal share one issue.
Expose the actual destination and bytes to the consumer of the reply. -/
theorem cancellation {a mb x} (hx : s.val e mb = some x)
    (ht : Took e s (.tryCancel a mb true) r s') :
    ∃ d out fp response v, s.val e a = some d ∧ e.bytes .cluster 16 16 d = some out ∧
      e.bytes .cluster 8 8 x = some fp ∧ r = ⟨[[.issue (.tryCancel response)]],
        [[⟨out,.write .weak response⟩, .signal fp (.mb 0 (-16)) v]]⟩ := by
  have hd : e.dests (.sp .shared) (some e.everyCta) =
      [(.cluster,fun m => do guard (e.locate (.sp .shared) 1 m).isSome; e.mapa m 0)] := by rw [A.every]; rfl
  obtain ⟨⟨response,ws⟩,hm⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.pure_def,ite_true,hd,
    Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨d,hval,⟨⟩,hw,us,hu,rfl,_⟩ := hm
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
  obtain ⟨_,⟨w,⟨_,_,hw⟩,out,hout,y,⟨_,_,hy⟩,fp,hf,rfl⟩,_,rfl,rfl⟩ := hu
  obtain rfl := A.rank hy
  obtain rfl := A.rank hw
  exact ⟨_,_,_,response,v,hval,hout,hf,rfl⟩

theorem cancel {a mb}
    (ho : reports e inp s (.tryCancel a mb true) = some ps)
    (ht : Took e s (.tryCancel a mb true) r s') :
    ∃ z v, Emits r place ps z v := by
  simp only [reports,uses,Option.bind_some,Uses.observe,onAddress] at ho
  obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one hns
  obtain ⟨⟨⟩,hle,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,out,_,response,v,_,_,hf,rfl⟩ := A.cancellation hx ht
  rw [A.bytes (.inr rfl) ((Option.guard_eq_some' _).mp hle) hf]
  exact Emits.signal (pre := [⟨out,.write .weak response⟩]) (post := []) _ v (.tryCancel response)
    (by simp [other]) (by simp)

theorem load {d a cs mb}
    (ho : reports e inp s (.cpBulk (.sp .shared) (.sp .global) d a (.tile [cs]) (some mb) none false) = some ps)
    (sz : Credits e inp)
    (ht : Took e s (.cpBulk (.sp .shared) (.sp .global) d a (.tile [cs]) (some mb) none false) r s') :
    ∃ z v, Emits r place ps z v := by
  simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe,onAddress,
    List.getElem?_cons_succ,List.getElem?_cons_zero] at ho
  obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨x,addr,hx,readAt,rfl⟩ := Warp.mapM_two hns
  obtain ⟨⟨⟩,hle,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bytes,credit,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨⟨vm,vs⟩,hm⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    show (some mb).mapM (s.val e) = some (some x) by simp [hx],
    Option.mapM_none,Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨dst,hd,src,hs,_,_,_,_,_,_,lm,hlm,_,hg,batch,hb,ls,_,⟨⟩,hw,us,hu,rfl,_⟩ := hm
  obtain rfl := Option.some.inj (hs.symm.trans readAt)
  obtain ⟨m,hmap,-⟩ := sz credit
  simp only [ite_true,hmap,Option.isNone_some,Bool.and_false,Bool.false_eq_true,ite_false,Option.some.injEq] at hlm
  subst hlm
  cases vm
  swap
  · simp at hg
  simp only [ite_true,hmap,Option.bind_none,Option.map_none,Option.orElse_eq_orElse,Option.orElse_eq_or,
    Option.or_none,Option.some_or] at hb ⊢
  obtain ⟨⟨v,y⟩,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff,Bool.false_eq_true,ite_false] at hu
  obtain ⟨_,⟨ld,_,lf,_,_,⟨_,⟨fp,hf,rfl⟩,rfl⟩,rfl⟩,_,rfl,rfl⟩ := hu
  rw [A.bytes (.inl rfl) ((Option.guard_eq_some' _).mp hle) hf,sz.load credit (by rwa [hmap])]
  simp only [hmap,Option.bind_none,Option.orElse_eq_orElse,Option.orElse_eq_or,Option.or_none,Option.some_or,hb,
    Option.isSome_some,↓reduceIte,Option.toList_none,List.nil_append,List.length_nil]
  exact Emits.signal (pre := [⟨ls,.read .weak (.feed .src) v⟩,⟨ld,.copy 0⟩])
    (post := if lf.isEmpty then [] else [⟨lf,.write .weak 0⟩]) _ y .bulkMb
    (by simp [other]) (by split <;> simp [other])

end Addressed

end Lachesis.Flow.Barriers
