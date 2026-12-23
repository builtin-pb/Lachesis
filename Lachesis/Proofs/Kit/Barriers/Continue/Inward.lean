import Proofs.Kit.Copy
import Proofs.Kit.Barriers.Continue.Packed
import Proofs.Kit.Barriers.Dispatch.Mailbox
import Proofs.Kit.Matrix.Port

/-!
# A legal tensor load, even when the box is completely clipped

Use one computation both for continuing and for classifying all
records. The copy and zero fill partition the shared destinations.
-/

namespace Lachesis.Flow.Barriers.Footprints

open Front

theorem atBytes {ℓ : KLaunch} {d : KDecoded} {x : Var} {a n c t : Nat} {w : Win}
    (f : Holds x d ℓ) (hw : w = .sp .shared ∨ w = .cluster) (ok : fits x a n) :
    (ℓ.env d c t).bytes w n n a = some (Mailbox.span x.name c (a-x.base) n) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pos,lo⟩,hi⟩,top⟩,mem⟩,mod⟩ := ok
  have start := locate (c := c) (t := t) f hw lo (by omega) (by omega) mem mod
  simp only [Env.bytes,start,Option.isSome_some,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Mailbox.span]
  apply mapM_some
  intro j hj
  rw [List.mem_range] at hj
  rw [locate f hw (by omega) (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _),
    show a+j-x.base = a-x.base+j by omega]

end Lachesis.Flow.Barriers.Footprints

namespace Lachesis.Flow.Barriers.Tiles
open Front Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {layout : Layout} {x : Var} {s : State}
  {p sh addr word c t n : Nat} {tail : List Int} {src dst mb head : Src Nat}
  {cs : List (Src Nat)} {args ns : List Nat}

def Filled (ℓ : KLaunch) (d : KDecoded) (x : Var) (c t sh word count : Nat)
    (ps : List (Option Nat × Nat)) (r : StepOut Loc) : Prop :=
  ∃ ls ld fl v w, r = ⟨[[.issue .bulkMb]],[[⟨ls,.read .weak (.feed .src) v⟩,⟨ld,.copy 0⟩,
    .signal (Mailbox.span x.name c (word-x.base) 8) (.mb 0 (-count : Int)) w] ++
      (if (fl : List Loc).isEmpty then [] else [⟨fl,.write .weak 0⟩])]⟩ ∧
    (ld ++ fl).Perm (Mailbox.span x.name c (sh-x.base) count) ∧
    ∀ l ∈ ls, ∃ a b, (some a,b) ∈ ps ∧ (ℓ.env d c t).locate (.sp .global) 1 a = some l

def Received (ℓ : KLaunch) (d : KDecoded) (x : Var) (c t : Nat) (layout : Layout)
    (sh addr word : Nat) (r : StepOut Loc) :=
  addr ∈ layout.descriptors ∧ ∃ m, ℓ.maps.lookup addr = some m ∧
    ∃ parts ps, m.bytes parts sh = some ps ∧ Filled ℓ d x c t sh word layout.bytes ps r

private theorem issue {m : Tmap} {ps : List (Option Nat × Nat)}
    (dstVal : s.val (ℓ.env d c t) dst = some sh) (srcVal : s.val (ℓ.env d c t) src = some addr)
    (signal : s.val (ℓ.env d c t) mb = some word) (lookup : (ℓ.env d c t).tmap addr = some m)
    (list : (ℓ.env d c t).copies s (.sp .shared) (.sp .global) sh addr (some m) (.tile [cs]) = some ps)
    (source : ∀ p ∈ ps, ∀ n, p.1 = some n → ((ℓ.env d c t).locate (.sp .global) 1 n).isSome)
    (enough : Footprints.Holds x d ℓ) (shmem : fits x sh n) (mbOk : Footprints.fits x word 8)
    (foot : (ps.map Prod.snd).Perm ((List.range n).map (sh+·))) :
    let op := Instr.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false
    Can (ℓ.env d c t) s op ∧ ∀ r u, Took (ℓ.env d c t) s op r u → Filled ℓ d x c t sh word n ps r := by
  let e := ℓ.env d c t
  obtain ⟨_,hcs⟩ : ∃ vs, cs.mapM (s.val (ℓ.env d c t)) = some vs := by
    cases h : cs.mapM fun a => (s.val (ℓ.env d c t) a).map (toInt 32)
    · simp [Env.copies,h] at list
    · exact Option.isSome_iff_exists.mp (mapM_isSome_of_map h)
  obtain ⟨cp,fl,div⟩ : ∃ cp fl, ps.partition (·.1.isSome) = (cp,fl) := ⟨_,_,rfl⟩
  have perm : (cp ++ fl).Perm ps := by
    rw [List.partition_eq_filter_filter,Prod.mk.injEq] at div
    rw [← div.1, ← div.2]
    exact List.filter_append_perm _ _
  have input : ((cp.filterMap (·.1)).mapM (e.locate (.sp .global) 1)).isSome := by
    apply mapM_isSome
    intro n hn
    obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp hn
    exact source q (perm.mem_iff.mp (List.mem_append_left _ hq)) n eq
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp input
  have cell := Footprints.atBytes (c := c) (t := t) enough (.inl rfl) mbOk
  simp only [fits,Footprints.fits,Bool.and_eq_true,decide_eq_true_eq] at shmem mbOk
  let loc := fun (q : Option Nat × Nat) => Loc.byte x.name (some (c,none)) (q.2-x.base)
  have atLoc (q : Option Nat × Nat) (hq : q ∈ ps) :
      e.locate (.sp .shared) 1 q.2 = some (loc q) := by
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp (foot.mem_iff.mp (List.mem_map_of_mem hq))
    rw [List.mem_range] at hj
    exact Footprints.locate enough (.inl rfl) (by omega) (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)
  have data : cp.mapM (fun p => e.locate (.sp .shared) 1 p.2) = some (cp.map loc) :=
    mapM_some fun p hp => atLoc p (perm.mem_iff.mp (List.mem_append_left _ hp))
  have zero : fl.mapM (fun p => e.locate (.sp .shared) 1 p.2) = some (fl.map loc) :=
    mapM_some fun p hp => atLoc p (perm.mem_iff.mp (List.mem_append_right _ hp))
  have hd : e.rank sh = some 0 := local_rank enough.1 (by omega)
  have hb : e.rank word = some 0 := local_rank enough.1 (by omega)
  have len : ps.length = n := by simpa using foot.length_eq
  dsimp only [e] at hd hb hls data zero
  intro op
  let record (v w : Val) : StepOut Loc :=
    ⟨[[.issue .bulkMb]],[[⟨ls,.read .weak (.feed .src) v⟩,⟨cp.map loc,.copy 0⟩,
      .signal (Mailbox.span x.name c (word-x.base) 8) (.mb 0 (-n : Int)) w] ++
        (if (fl.map loc).isEmpty then [] else [⟨fl.map loc,.write .weak 0⟩])]⟩
  have step (v w) : Instr.step (ℓ.env d c t) s op (none,[(v,w)]) = some (record v w,s.adv) := by
    simp [-List.partition_eq_filter_filter,op,Instr.step,dstVal,srcVal,signal,hd,hb,route,lookup,hcs,list,div,
      hls,Env.dests,guard,data,zero,cell,len,record,Option.pure_def]
  refine ⟨⟨(none,[(.num 0,.num 0)]),_,_,step _ _⟩,?_⟩
  rintro r u ⟨⟨vm,vs⟩,exec⟩
  obtain rfl : vm = none := by
    cases vm
    · rfl
    simp [op,Instr.step,dstVal,srcVal,signal,lookup,guard] at exec
  have one : vs.length = 1 := by
    by_contra bad
    simp [op,Instr.step,Env.dests,dstVal,srcVal,signal,guard,bad] at exec
  obtain ⟨⟨v,w⟩,rfl⟩ := List.length_eq_one_iff.mp one
  rw [step] at exec
  refine ⟨ls,cp.map loc,fl.map loc,v,w,(Prod.mk.inj (Option.some.inj exec)).1.symm,?_,?_⟩
  · rw [←List.map_append]
    refine (perm.map loc).trans ?_
    have eq (j : Nat) : sh+j-x.base = sh-x.base+j := by omega
    simpa only [loc,Mailbox.span,List.map_map,Function.comp_def,eq] using
      foot.map (fun j => Loc.byte x.name (some (c,none)) (j-x.base))
  intro l hl
  obtain ⟨a,ha,eq⟩ := mapM_mem hls l hl
  obtain ⟨⟨b,j⟩,mem,pair⟩ := List.mem_filterMap.mp ha
  obtain rfl : b = some a := pair
  exact ⟨a,j,perm.mem_iff.mp (List.mem_append_left _ mem),eq⟩

theorem load (host : ℓ.Admits d) (maps : layout.Supplied ℓ)
    (enough : Footprints.Holds x d ℓ)
    (dstVal : s.val (ℓ.env d c t) dst = some sh) (srcVal : s.val (ℓ.env d c t) src = some addr)
    (signal : s.val (ℓ.env d c t) mb = some word)
    (coords : cs.mapM (fun a => (s.val (ℓ.env d c t) a).map (toInt 32)) = some (toInt 32 p::tail))
    (dim : tail.length+1 = layout.dimensions) (member : addr ∈ layout.descriptors)
    (shmem : fits x sh layout.bytes) (mbOk : Footprints.fits x word 8)
    (row : toInt 32 p % 16 = 0) :
    let op := Instr.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false
    Can (ℓ.env d c t) s op ∧ ∀ r u, Took (ℓ.env d c t) s op r u → Received ℓ d x c t layout sh addr word r := by
  obtain ⟨m,found,shape,covered⟩ := maps _ member
  have lookup : (ℓ.env d c t).tmap addr = some m := found
  obtain ⟨valid,baseOk⟩ := admitted host found
  have hg := global (d := d) (c := c) (t := t) baseOk
  have hd := base (c := c) (t := t) enough shmem
  have pos : sh % 128 = 0 := by
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at shmem
    exact shmem.1.1.2
  obtain ⟨ps,hps,perm⟩ := bytes valid baseOk shape dim row pos
  have copy : (ℓ.env d c t).copies s (.sp .shared) (.sp .global) sh addr (some m) (.tile [cs]) = some ps := by
    simp [Env.copies_tile,coords,hg,Tmap.align,shape.unpadded valid,shape.2.2.2.2,hd,hps,guard]
  obtain ⟨can,steps⟩ := issue dstVal srcVal signal lookup copy
    (fun a ha n eq => global (covered _ _ _ hps a ha n eq)) enough shmem mbOk perm
  exact ⟨can,fun r u step => ⟨member,m,found,_,ps,hps,steps r u step⟩⟩

theorem active (host : ℓ.Admits d) (maps : layout.Supplied ℓ) (enough : Footprints.Holds x d ℓ)
    (inputs : (dst::src::mb::head::cs).mapM (s.val (ℓ.env d c t)) = some ns)
    (values : [dst,src,mb,head].mapM (s.val (ℓ.env d c t)) = some args)
    (test : allow x layout (.cpBulk (.sp .shared) (.sp .global) dst src (.tile [head::cs])
      (some mb) none false) args) :
    let op := Instr.cpBulk (.sp .shared) (.sp .global) dst src (.tile [head::cs]) (some mb) none false
    Can (ℓ.env d c t) s op ∧ ∀ r u, Took (ℓ.env d c t) s op r u →
      ∃ sh addr word p, args = [sh,addr,word,p] ∧ Received ℓ d x c t layout sh addr word r := by
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at values
  obtain ⟨sh,hd,_,⟨addr,ha,_,⟨b,hb,_,⟨p,hp,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := values
  simp only [List.mapM_cons,hd,ha,hb,hp,Option.bind_eq_bind,Option.bind_some] at inputs
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at inputs
  obtain ⟨_,⟨_,⟨_,⟨rest,vs,_⟩,_⟩,_⟩,_⟩ := inputs
  have coords := mapM_post (mapM_head.mpr (And.intro hp vs)) (toInt 32)
  simp only [allow,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨dims,found⟩,space⟩,word⟩,row⟩ := test
  obtain ⟨can,step⟩ := load host maps enough hd ha hb coords (by rw [List.length_map,(mapM_getElem? vs).1]; exact dims)
    found space word row
  exact ⟨can,fun r u now => ⟨_,_,_,_,rfl,step r u now⟩⟩

variable {Q : Type} [DecidableEq Q] {desc : Description Q}
  {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {thread : Fin ℓ.nctas × Fin ℓ.nthreads} {fuel levels capacity : Nat}

theorem progress {remaining : Instr Nat → Bool} {shape : KDecoded → Layout}
    (test : audit desc fuel levels capacity shape d) (host : ℓ.Admits d)
    (maps : (shape d).Supplied ℓ) (enough : capacity ≤ ℓ.dyn)
    (block : Blocks desc d ℓ v finish) (ready : desc.Evidence d g)
    (hr : (ℓ.prog d).Runs runs) (run : Run ((ℓ.prog d).env thread) ((ℓ.prog d).env thread).start (runs thread) s)
    (live : s.fault = false)
    (other : Operands.Needed (fun j => remaining j && (sources j).isNone) d ℓ thread s) :
    Operands.Needed remaining d ℓ thread s := by
  simp only [audit,Option.any_eq_true] at test
  obtain ⟨y,arr,covered⟩ := test
  intro guard z here on need ns read
  cases hv : sources z with
  | none => exact other here on (by simp [hv,need]) ns read
  | some _ =>
    unfold sources at hv
    split at hv
    · rename_i dst src head cs mb
      obtain ⟨_,values,h⟩ := (Watch.certified covered).atEnd block ready hr run live here on rfl
      simp only [Operands.reads,port,Option.map_some,Option.getD_some,List.append_nil] at read
      exact (active (c := thread.1) (t := thread.2) host maps (Footprints.array_holds block.single arr enough)
        read values h).1
    contradiction

end Lachesis.Flow.Barriers.Tiles
