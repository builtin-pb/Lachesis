import Kernels.FA4Backward.Post.Dest
import Kernels.FA4Backward.Post.Bytes
import Kernels.FA4Backward.Post.Program
import Kernels.FA4Backward.Indexed

/-! # One writer for each returned pair

Recover the store index from the output address and the record index
from the script. A short last CTA skips some branches. Counting the
position of the one store in its actual action list works in a prefix,
including a prefix ending at a disputed warp operation.
-/

namespace Lachesis.Backward.Post
open Front Setup Script Exec Warp
open AllReduce (writeVec)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad} {t u : S.Thread}
  {n j k i m p p' b d v : Nat} {s w : H.E} {a : Act} {q : Record}
  {y : Ev Place} {name : H.E → Name S.Thread Place}

/-! ## Which action can write a heap byte? -/

private theorem role (hs : Shape D x t a m q) (mem : y ∈ q.own.flatten)
    (he : H.X.ev s = .own t (t,n) k y) (wr : H.X.Writes s)
    {o : Option Nat} (hit : (o,Loc.heap b d) ∈ y.fp) : ∃ j, a = .store j := by
  cases a <;> simp only [Shape] at hs
  case store => exact ⟨_,rfl⟩
  case start | exit | fence =>
    subst q
    simp [Entry.start,exitRecord,fence] at mem
    subst y
    cases hit
  case sync =>
    have off : ∀ y ∈ q.own.flatten, (o,Loc.heap b d) ∉ y.fp := by
      unfold meeting at hs
      split at hs
      · obtain ⟨_,rfl⟩ := hs
        unfold shuffleRecord
        dsimp only
        split
        · split <;> simp [StepOut.fail,syncEvs,meetEv,Ev.fp,shuffle_slot]
        simp [StepOut.fail,meetEv,Ev.fp,shuffle_slot]
      obtain ⟨_,_,rfl⟩ := hs
      unfold barRecord
      dsimp only
      split <;> simp [barEvs,syncEvs,meetEv,Ev.fp,shuffle_slot,bar_slot]
    exact (off y mem hit).elim
  case load | reload =>
    obtain ⟨_,_,rfl⟩ := hs
    obtain ⟨st,hst,hmem⟩ := List.mem_flatten.mp mem
    obtain rfl := List.mem_singleton.mp hst
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hmem
    simp [Writes,acc?,he,Op.writes] at wr
  case spill j =>
    obtain ⟨_,_,rfl⟩ := hs
    obtain ⟨st,hst,hmem⟩ := List.mem_flatten.mp mem
    obtain rfl := List.mem_singleton.mp hst
    obtain ⟨⟨fp,_⟩,hl,rfl⟩ := List.mem_map.mp hmem
    have hf : fp ∈ sharedVec t (scatter x t j) := (List.of_mem_zip hl).1
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,_,eq⟩ := shared_mem.mp hit
    cases (Prod.mk.inj eq).2

/-- Split at the branch for packet `j`, even when other guards suppress
their stores. Only branch zero can contain a reload before its store. -/
private theorem store_index (hj : j < 16) (live : row t j < left D x t)
    (hp : (program D x t)[p]? = some (.store j))
    (hp' : (program D x t)[p']? = some (.store j)) : p = p' := by
  let front := Act.start :: .sync :: ((List.range 32).map Act.load ++
    ((List.range 16).map Act.spill ++ (barriers x ++ (List.range 15).map fun z => Act.reload (z+1))))
  have first : program D x t = front ++ outputs D x t := by
    simp only [program,front,List.cons_append,List.append_assoc]
  obtain ⟨L,R,cut⟩ := List.append_of_mem (List.mem_range.mpr hj)
  have nd : (List.range 16).Nodup := List.nodup_range
  rw [cut] at nd
  obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
  have absent (ns : List Nat) (hn : j ∉ ns) : Act.store j ∉ ns.flatMap (branch D x t) := by
    intro seen
    obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp seen
    have eq : j = z := by
      unfold branch at hb
      split_ifs at hb <;> simp at hb <;> exact hb
    exact hn (by rw [eq]; exact hz)
  have vl := absent L (fun hl => apart j hl j (.head _) rfl)
  have vr := absent R (List.nodup_cons.mp tail).1
  let hd := front ++ (L.flatMap (branch D x t) ++ (if j = 0 then [Act.reload j] else []))
  let tl := R.flatMap (branch D x t) ++ [Act.exit]
  have step : branch D x t j = (if j = 0 then [Act.reload j] else []) ++ [Act.store j] := by
    rw [branch,ite_eq_left live]
    split <;> rfl
  have seq : program D x t = hd ++ Act.store j :: tl := by
    rw [first,outputs,cut,List.flatMap_append,List.flatMap_cons,step]
    simp only [hd,tl,List.append_assoc,List.cons_append,List.nil_append]
  have off : Act.store j ∉ front := by cases x <;> simp [front,barriers]
  have pre : Act.store j ∉ hd := by unfold hd; split <;> simp [off,vl]
  have post : Act.store j ∉ tl := by simp [tl,vr]
  have index {i : Nat} (hi : (program D x t)[i]? = some (.store j)) : i = hd.length := by
    rw [seq] at hi
    rcases lt_trichotomy i hd.length with lt|eq|gt
    · rw [List.getElem?_append_left lt] at hi
      exact (pre (List.mem_of_getElem? hi)).elim
    · exact eq
    rw [List.getElem?_append_right gt.le,show i-hd.length = (i-hd.length-1)+1 by omega,
      List.getElem?_cons_succ] at hi
    exact (post (List.mem_of_getElem? hi)).elim
  exact (index hp).trans (index hp').symm

/-! ## Recovering the graph name

Use the name's element index, even when two vector elements hold the same
value. No premise on register values or the length of a value list is
needed to identify an element that has reached the graph.
-/

private theorem element {vs : List Nat} (hr : (H.runs t)[n]? = some (stored D x t j vs))
    (atI : ownAt H.runs t n k i = some y) :
    k = 0 ∧ i < 4 ∧ ∃ v, y = .acc ⟨D.localBytes t (dest D x t j+i*4) 4,.write .weak v⟩ := by
  have small := atI
  cases k with
  | succ k => simp [ownAt,hr,stored,writeVec] at small
  | zero =>
    simp only [ownAt,hr,stored,writeVec,Option.bind_some,List.getElem?_cons_zero] at small
    have lt : i < 4 ∧ i < vs.length := by
      simpa [Setup.vector] using (List.getElem?_eq_some_iff.mp small).1
    unfold stored at hr
    have written := History.store hr lt.1 (List.getElem?_eq_getElem lt.2)
    exact ⟨rfl,lt.1,_,Option.some.inj (atI.symm.trans written)⟩

private theorem store_name (h : Active D x t) (ok : H.Sound)
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    ∃ pos : Nat → Nat, ∀ (s : H.E) (n k : Nat) (y : Ev Place) (b d : Nat),
      H.X.ev s = .own t (t,n) k y → H.X.Writes s → H.X.In s (none,.heap b d) →
      ∃ j i p, j < 16 ∧ row t j < left D x t ∧ i < 4 ∧
        (program D x t)[p]? = some (.store j) ∧ name s = .own t (pos p) 0 i ∧
        ∃ z < 4, D.A.ℓ.allocLoc 1 (dest D x t j+i*4+z) = some (.heap b d) := by
  obtain ⟨pos,seen⟩ := (control D x ok).logged D (simulate h) h.launch
  refine ⟨pos,?_⟩
  intro s n k y b d he wr hit
  obtain ⟨n',i,eq,named,atI⟩ := Prog.own_name hn he
  obtain rfl : n = n' := congrArg Prod.snd eq
  have loc := atI
  obtain ⟨q,hr,hk⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  rcases seen hr ⟨_,_,_,he⟩ with (rfl|⟨_,_,head,fetch⟩)|⟨a,m,shape,path⟩
  · cases hs
  · rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch y mem
    simp [Writes,acc?,he,Fields.read,Op.writes] at wr
  have raw : ∃ o b' d', (o,Loc.heap b' d') ∈ y.fp := by
    rw [In,fp_own he] at hit
    obtain ⟨⟨o,l⟩,hl,byte⟩ := List.mem_map.mp hit
    by_cases isHeap : ∃ a z, l = .heap a z
    · obtain ⟨a,z,rfl⟩ := isHeap
      exact ⟨o,a,z,hl⟩
    push Not at isHeap
    rw [Launches.byte_own isHeap] at byte
    exact (isHeap b d (Prod.mk.inj byte).2).elim
  obtain ⟨_,_,_,rawHit⟩ := raw
  obtain ⟨j,rfl⟩ := role (D:=D) (x:=x) shape mem he wr rawHit
  obtain ⟨_,_,_,_,_,p,_,seq,_,line,atN⟩ := path trivial
  have idx : (program D x t)[p]? = some (.store j) := by
    rw [seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp line).1,line]
  obtain ⟨hj,live,vs,rfl⟩ := shape
  obtain ⟨rfl,hi,v,rfl⟩ := element hr atI
  refine ⟨j,i,p,hj,live,hi,idx,by rw [atN,named],?_⟩
  obtain ⟨ls,hb,_,_⟩ := ((h.dest_access live).part (w:=4) (n:=4) hi).bytes t
    (win:=.sp .global) (.inl rfl)
  rw [In,Bytes.footprint hb he] at hit
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨z,hz,atZ⟩ := mapM_mem hb _ hl
  exact ⟨z,List.mem_range.mp hz,atZ⟩

/-- Two thread writes by this converter to any one heap byte are the
same event. The log map must be shared after the thread is identified. -/
theorem Active.output_unique (h : Active D x t) (hu : Active D x u) (ok : H.Sound)
    {n' k' : Nat} {y' : Ev Place}
    (he : H.X.ev s = .own t (t,n) k y) (he' : H.X.ev w = .own u (u,n') k' y')
    (wr : H.X.Writes s) (wr' : H.X.Writes w)
    (hit : H.X.In s (none,.heap b d)) (hit' : H.X.In w (none,.heap b d)) : s = w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,atT⟩ := store_name h ok hn
  obtain ⟨j,i,p,hj,live,hi,line,named,z,hz,loc⟩ := atT _ _ _ _ b d he wr hit
  obtain ⟨_,atU⟩ := store_name hu ok hn
  obtain ⟨_,_,_,hj',live',hi',_,_,_,hz',loc'⟩ := atU _ _ _ _ b d he' wr' hit'
  have addr := allocLoc_inj loc loc'
  obtain ⟨rfl,_,_⟩ := h.dest_overlap hu hj live hi hj' live' hi' (by unfold Front.Apart; omega)
  obtain ⟨_,_,_,hj'',live'',hi'',line',named',_,hz'',loc''⟩ := atT _ _ _ _ b d he' wr' hit'
  have addr' := allocLoc_inj loc loc''
  obtain ⟨_,rfl,rfl⟩ := h.dest_overlap h hj live hi hj'' live'' hi'' (by unfold Front.Apart; omega)
  obtain rfl := store_index hj live line line'
  exact inj (named.trans named'.symm)

/-- The remaining global classification for `Computed.output` need only
locate the writing launch and thread event. Its packet, element, and
instruction occurrence follow from the executed text. -/
theorem Active.output_only (h : Active D x t) (ok : H.Sound)
    (origin : ∀ w l o, o < D.c.bytes (.result x) →
      D.A.ℓ.allocLoc 1 (D.c.base (.result x)+o) = some l →
      H.X.Writes w → ¬H.X.IsInit w → H.X.In w (none,l) →
      ∃ u : S.Thread, Active D x u ∧ ∃ m k y, H.X.ev w = .own u (u,m) k y)
    (live : row t j < left D x t) (hi : i < 4)
    (he : H.X.ev s = .own t (t,n) 0 (.acc
      ⟨D.localBytes t (dest D x t j+i*4) 4,.write .weak v⟩)) :
    ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w s → w = s := by
  rintro w wr non ⟨g,hit,here⟩
  have access := (h.dest_access live).part (w:=4) (n:=4) hi
  obtain ⟨ls,hb,_,_⟩ := access.bytes t (win:=.sp .global) (.inl rfl)
  have localHit := here
  rw [In,Bytes.footprint hb he] at localHit
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp localHit
  obtain ⟨b,d,rfl⟩ := bytesAt.heap hb hl
  obtain ⟨z,hz,loc⟩ := mapM_mem hb _ hl
  have small := List.mem_range.mp hz
  have lo := access.lo
  have up := access.hi
  let o := dest D x t j+i*4+z-D.c.base (.result x)
  have eq : D.c.base (.result x)+o = dest D x t j+i*4+z := by unfold o; omega
  obtain ⟨u,hu,_,_,_,ev⟩ := origin w _ o (by unfold o; omega) (by rw [eq]; exact loc) wr non hit
  have ws : H.X.Writes s := by rw [Writes,acc?,he]; rfl
  exact hu.output_unique h ok ev he wr ws hit here

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.Active.output_unique
#print axioms Lachesis.Backward.Post.Active.output_only
