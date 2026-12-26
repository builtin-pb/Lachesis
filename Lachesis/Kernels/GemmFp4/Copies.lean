import Kernels.GemmFp4.Direct
import Proofs.Kit.Copy

/-! # A tile load or store with a parameter map can issue where all its bytes are allocated. -/
namespace Lachesis.GemmFp4
open Front Flow
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private theorem available {α β : Type} {x : Option α} {f : Unit → Option β} {P : Prop} [Decidable P]
    (some' : P) (h : x.isSome) (done : (f ()).isSome) :
    ((if (x.isSome = true ∨ False) ∧ P then some () else failure).bind f).isSome := by
  rw [ite_eq_left ⟨Or.inl h,some'⟩]; exact done

variable {L : Type} {e : Env Nat L} {s : State} {dst src mb : Src Nat} {cs : List (Src Nat)} {cm : Option (Src Nat)}
  {g : Bool} {dw : Win} {x y m : Nat} {mask : Option Nat} {cv : List Nat} {map : Tmap} {ps : List (Option Nat × Nat)}

theorem coordinates {vs : List Nat} (h : cs.mapM (s.val e) = some vs) :
    cs.mapM (fun c => (s.val e c).map (toInt 32)) = some (vs.map (toInt 32)) := by
  induction cs generalizing vs with
  | nil => cases h; rfl
  | cons c cs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨v,hv,us,hu,rfl⟩ := h
    simp [List.mapM_cons,hv,ih hu]

private theorem go {α β : Type} {o : Option α} {a : α} {f : α → Option β} (eq : o = some a) (rest : (f a).isSome) :
    (o.bind f).isSome := by rw [eq]; exact rest

private theorem fin {α β : Type} {o : Option α} {f : α → β} (some' : o.isSome) : (o.bind fun a => some (f a)).isSome := by
  obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp some'; rfl

/-- A multicast load: each destination holds the box and its completion word. -/
theorem loads (hd : s.val e dst = some x) (hs : s.val e src = some y) (hb : s.val e mb = some m)
    (hm : cm.mapM (s.val e) = some mask) (hc : cs.mapM (s.val e) = some cv)
    (home : (do pure (route g (← e.rank x) (← e.rank m)) : Option Nat) = e.rank m)
    (placed : e.tmap y = some map) (origin : (e.locate (.sp .global) 16 map.base).isSome) (tiled : map.im2col = none) (flat : map.pad = 0)
    (space : (e.locate dw 128 x).isSome) (box : map.bytes (cv.map (toInt 32)) x = some ps)
    (source : ∀ p ∈ ps, ∀ n, p.1 = some n → (e.locate (.sp .global) 1 n).isSome)
    (some' : e.dests dw mask ≠ []) (land : ∀ d ∈ e.dests dw mask, (∀ p ∈ ps, ((d.2 p.2).bind (e.locate d.1 1)).isSome) ∧
      ((do let b ← d.2 m
           if g then e.mapa b (route g (← e.rank b) (← e.rank m)) else pure b).bind (e.mbar d.1)).isSome) :
    Can e s (.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) cm g) := by
  replace origin : (e.locate (.sp .global) map.align map.base).isSome := by rwa [Tmap.align,ite_eq_left flat]
  have batch : e.copies s dw (.sp .global) x y (some map) (.tile [cs]) = some ps := by
    simp [Env.copies_tile,coordinates hc,origin,tiled,space,box,guard]
  apply GemmFp4.issued
  have signal : (some mb).mapM (s.val e) = some (some m) := by simp [hb]
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp (mapM_isSome (f := e.locate (.sp .global) 1)
    (l := (ps.partition (·.1.isSome)).1.filterMap (·.1)) fun n hn => by
      obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp hn
      rw [List.partition_eq_filter_filter] at hp
      exact source p (List.mem_filter.mp hp).1 n eq)
  have home' : ∀ n ∈ some m, ((e.rank x).bind fun u => (e.rank n).bind fun w => some (route g u w)) = e.rank n := by
    rintro n ⟨⟩; exact home
  simp only [Instr.step,hd,hs,signal,List.flatten_cons,List.flatten_nil,List.append_nil,hc,hm,placed,Option.bind_eq_bind,Option.bind_some,Option.pure_def,guard,
    show (Win.sp Space.global = Win.sp Space.shared) = False by simp,false_and,false_implies,ite_true,
    Option.isNone_some,Bool.and_false,Bool.false_eq_true,ite_false,Option.isSome_none]
  refine go (a := ()) (ite_eq_left fun _ => home') (available some' (go batch (go hls ?_)) rfl)
  refine mapM_isSome fun z hz => ?_
  obtain ⟨boxed,signalled⟩ := land z.1 (List.fst_mem_of_mem_zipIdx hz)
  have part (q : (Option Nat × Nat) → Bool) :
      ((ps.filter q).mapM fun p => (z.1.2 p.2).bind fun a => e.locate z.1.1 1 a).isSome :=
    mapM_isSome fun p hp => boxed p (List.mem_filter.mp hp).1
  simp only [List.partition_eq_filter_filter]
  obtain ⟨ld,hld⟩ := Option.isSome_iff_exists.mp (part (·.1.isSome))
  obtain ⟨lf,hlf⟩ := Option.isSome_iff_exists.mp (part (not ∘ (·.1.isSome)))
  refine go hld (go hlf (fin ?_))
  cases g
  · simpa [Option.bind_assoc,Option.isSome_bind] using signalled
  simpa [Option.bind_assoc,Option.isSome_bind] using signalled

/-- A store of a box of shared memory whose rows end on 16 bytes. -/
theorem stores (hd : s.val e dst = some y) (hs : s.val e src = some x) (hc : cs.mapM (s.val e) = some cv)
    (placed : e.tmap y = some map) (origin : (e.locate (.sp .global) 16 map.base).isSome) (tiled : map.im2col = none) (flat : map.pad = 0)
    (space : (e.locate (.sp .shared) 128 x).isSome) (sign : ∀ c ∈ cv.map (toInt 32), 0 ≤ c)
    (ends : map.endsWhole ((cv.map (toInt 32)).headD 0))
    (box : map.bytes (cv.map (toInt 32)) x = some ps) (source : ∀ p ∈ ps, (e.locate (.sp .shared) 1 p.2).isSome)
    (land : ∀ p ∈ ps, ∀ n, p.1 = some n → (e.locate (.sp .global) 1 n).isSome) :
    Can e s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) := by
  let qs := ps.filterMap fun (g,a) => g.map (some a,·)
  replace origin : (e.locate (.sp .global) map.align map.base).isSome := by rwa [Tmap.align,ite_eq_left flat]
  have batch : e.copies s (.sp .global) (.sp .shared) y x (some map) (.tile [cs]) = some qs := by
    rw [List.headD_eq_head?_getD,List.head?_map] at ends
    have pos : ∀ a ∈ cv, 0 ≤ toInt 32 a := fun c hc => sign _ (List.mem_map_of_mem hc)
    simp +contextual [Env.copies_tile,coordinates hc,origin,tiled,flat,space,box,guard,qs,ends,pos]
  have from' : ∀ q ∈ qs, (∀ n, q.1 = some n → (e.locate (.sp .shared) 1 n).isSome) ∧ (e.locate (.sp .global) 1 q.2).isSome := by
    intro q hq
    obtain ⟨⟨g,a⟩,hp,eq⟩ := List.mem_filterMap.mp hq
    obtain ⟨n,rfl,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨fun _ e' => by cases e'; exact source _ hp,land _ hp n rfl⟩
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp (mapM_isSome (f := e.locate (.sp .shared) 1)
    (l := (qs.partition (·.1.isSome)).1.filterMap (·.1)) fun n hn => by
      obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp hn
      rw [List.partition_eq_filter_filter] at hp
      exact (from' p (List.mem_filter.mp hp).1).1 n eq)
  apply GemmFp4.issued
  simp only [Instr.step,hd,hs,List.flatten_cons,List.flatten_nil,List.append_nil,hc,placed,Option.bind_eq_bind,Option.bind_some,Option.pure_def,guard,Option.mapM_none,
    show (Win.sp Space.shared = Win.sp Space.global) = False by simp,
    show (Win.sp Space.global = Win.cluster) = False by simp,and_false,false_implies,ite_true,ite_false,
    Option.isNone_some,Bool.and_false,Bool.false_eq_true,Option.isSome_none,Env.dests]
  refine go (a := ()) (ite_eq_left fun _ => nofun) (available (List.cons_ne_nil _ _) (go batch (go hls ?_)) rfl)
  refine mapM_isSome fun z hz => ?_
  obtain ⟨⟨w,ad⟩,vw⟩ := z
  have here := (List.fst_mem_of_mem_zipIdx hz)
  simp only [List.mem_singleton,Prod.mk.injEq] at here
  obtain ⟨rfl,rfl⟩ := here
  have part (r : (Option Nat × Nat) → Bool) :
      ((qs.filter r).mapM fun p => (some p.2).bind fun a => e.locate (.sp .global) 1 a).isSome :=
    mapM_isSome fun p hp => (from' p (List.mem_filter.mp hp).1).2
  simp only [List.partition_eq_filter_filter]
  obtain ⟨ld,hld⟩ := Option.isSome_iff_exists.mp (part (·.1.isSome))
  obtain ⟨lf,hlf⟩ := Option.isSome_iff_exists.mp (part (not ∘ (·.1.isSome)))
  exact go hld (go hlf rfl)

#print axioms stores
end Lachesis.GemmFp4
