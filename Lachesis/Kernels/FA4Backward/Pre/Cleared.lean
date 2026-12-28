import Kernels.FA4Backward.Indexed
import Kernels.FA4Backward.Pre.Zero
import Kernels.FA4Backward.Pre.Loaded
import Kernels.FA4Backward.Contribution

/-!
# The dQ zero writes in an execution

The store record has two events at the same stage. The byte map
distinguishes the two events, each covering two FP32 words. The
existence proof requires completion of preprocessing. It uses no
assumption on the other launches' writes or their order.
-/

namespace Lachesis.Backward.Pre
open Front Setup Exec Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {y : Cell}
  {c : Calculation} {j k n j' : Nat} {ls : List Loc} {l : Loc} {z z' : H.E}

theorem Computed.zero (h : Computed D H t c) (hj : j < 16) :
    ∃ n : Nat, (H.runs t)[n]? = some (clearRecord D t j) := by
  apply h.record
  exact .tail _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_reverse.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))))

theorem zero_element (hr : (H.runs t)[n]? = some (clearRecord D t j)) (hk : k < 2) :
    ownAt H.runs t n 0 k = some (.acc
      ⟨D.localBytes t (clear D t j + k*8) 8,.write .weak 0⟩) := by
  unfold clearRecord at hr
  exact History.store (v:=0) hr hk (by interval_cases k <;> rfl)

/-- Retain the issuing record. The event name distinguishes its elements. -/
def Clearing (D : Setup S) (H : History S) (z : H.E) : Prop :=
  ∃ t : S.Thread, ∃ n j a, Active D t ∧ j < 16 ∧
    (H.runs t)[n]? = some (clearRecord D t j) ∧ H.X.ev z = .own t (t,n) 0 a

theorem Active.zero_bytes (h : Active D t) (hj : j < 16) (hk : k < 2)
    (he : H.X.ev z = .own t (t,n) 0 (.acc
      ⟨D.localBytes t (clear D t j + k*8) 8,.write .weak 0⟩)) :
    H.X.In z (none,l) ↔
      ∃ r < 8, D.A.ℓ.allocLoc 1 (clear D t j + k*8 + r) = some l := by
  obtain ⟨bs,hb,hm,_⟩ := ((h.clear_access hj).part (w:=8) (n:=2) hk).bytes t
    (win:=.sp .global) (.inl rfl)
  rw [In,fp_own he]
  simp only [Ev.fp,hm,D.inv.mapped_bytes D.ls hb]
  constructor
  · intro hl
    obtain ⟨b,mem,eq⟩ := List.mem_map.mp hl
    obtain rfl := (Prod.mk.inj eq).2
    obtain ⟨r,hr,loc⟩ := mapM_mem hb _ mem
    exact ⟨r,List.mem_range.mp hr,loc⟩
  rintro ⟨r,hr,loc⟩
  refine List.mem_map.mpr ⟨l,List.mem_iff_getElem?.mpr ⟨r,?_⟩,rfl⟩
  rw [← (mapM_getElem? hb).2 r,List.getElem?_range hr,Option.bind_some]
  exact loc

theorem Active.zero_clear (h : Active D t)
    (he : H.X.ev z = .own t (t,n) 0 (.acc
      ⟨D.localBytes t (clear D t j + k*8) 8,.write .weak 0⟩))
    (hin : H.X.In z (none,l)) : H.Clear l z := by
  refine ⟨?_,?_,hin,?_,t,?_,h.launch⟩
  · rw [Writes,acc?,he] <;> rfl
  · simp [IsInit,he]
  · rw [wv,acc?,he] <;> rfl
  rw [thOf,he]

/-- Every byte of one dQ accumulator word has the same clearing event.
This uses no numerical premise, even for nonfinite input words. -/
theorem cleared (D : Setup S) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hy : y.Valid D.c) (hx : y.x = .q)
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls) :
    ∃ z, Clearing D H z ∧ H.X.IsThread z ∧ ∀ l ∈ ls, H.Clear l z := by
  obtain ⟨hj,hk,t,ht,_,_,addr⟩ := clear_cell D hy hx
  obtain ⟨c,computed⟩ := complete all hc ht
  obtain ⟨n,hr⟩ := computed.zero hj
  obtain ⟨z,he⟩ := all.own_event (zero_element hr hk)
  refine ⟨z,⟨t,n,_,_,ht,hj,hr,he⟩,⟨_,_,_,_,he⟩,?_⟩
  intro l hl
  obtain ⟨r,mem,loc⟩ := mapM_mem bytes l hl
  have small := List.mem_range.mp mem
  apply ht.zero_clear he
  apply (ht.zero_bytes hj hk he).mpr
  refine ⟨Strips.queryWord y%2*4+r,by omega,?_⟩
  change D.A.ℓ.allocLoc 1 (accumulator D.c y + r) = some l at loc
  rw [addr,Nat.add_assoc] at loc
  exact loc

/-! ## Inverting a clearing event

Go through the graph's naming map to recover the element number. An
equality of `Event.own` values alone would not identify that number.
-/

private theorem Clearing.named (h : Clearing D H z) (inside : H.X.In z (none,l))
    {name : H.E → Name S.Thread Place}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    ∃ t : S.Thread, ∃ n j k r, Active D t ∧ j < 16 ∧ k < 2 ∧ r < 8 ∧
      (H.runs t)[n]? = some (clearRecord D t j) ∧ name z = .own t n 0 k ∧
      D.A.ℓ.allocLoc 1 (clear D t j + k*8 + r) = some l := by
  obtain ⟨t,n,j,a,ht,hj,hr,he⟩ := h
  obtain ⟨m,k,eq,named,atK⟩ := Prog.own_name hn he
  obtain rfl : n = m := congrArg Prod.snd eq
  have hk : k < 2 := by
    rcases k with _|_|k
    · decide
    · decide
    rw [ownAt,hr] at atK
    change none = some a at atK
    cases atK
  have word := Option.some.inj (atK.symm.trans (zero_element hr hk))
  rw [word] at he
  obtain ⟨r,lt,loc⟩ := (ht.zero_bytes hj hk he).mp inside
  exact ⟨t,_,j,k,r,ht,hj,hk,lt,hr,named,loc⟩

theorem Clearing.indices (h : Clearing D H z) (inside : H.X.In z (none,l)) {o : Nat}
    (loc : D.A.ℓ.allocLoc 1 (D.c.base (.accum .q) + o) = some l) :
    ∃ t : S.Thread, ∃ n : Nat, Active D t ∧ block t = o/65536 ∧ tid t = o%4096/16 ∧
      (H.runs t)[n]? = some (clearRecord D t (o%65536/4096)) ∧
      H.X.ev z = .own t (t,n) 0 (.acc
        ⟨D.localBytes t (clear D t (o%65536/4096) + o%16/8*8) 8,.write .weak 0⟩) := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨t,n,j,k,r,ht,hj,hk,lt,hr,named,atByte⟩ := h.named inside hn
  obtain ⟨cta,rfl,thread,rfl,_⟩ := ht.clear_decode hj hk lt (allocLoc_inj atByte loc)
  exact ⟨t,n,ht,cta,thread,hr,Prog.ev_own hn named (zero_element hr hk)⟩

/-! ## A thread issues a given vector at most once -/

private theorem first_byte (h : Active D t) (hj : j < 16) :
    ∃ l, D.A.ℓ.allocLoc 1 (clear D t j) = some l ∧
      (D.localBytes t (clear D t j) 8)[0]? = some (some t.1.val,l) := by
  have ok : D.Access (.accum .q) (clear D t j) 8 :=
    (h.clear_access hj).part (w:=8) (n:=2) (by decide : 0 < 2)
  obtain ⟨bs,hb,hm,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have len : 0 < bs.length := by rw [(mapM_getElem? hb).1,List.length_range]; decide
  have loc := (mapM_getElem? hb).2 0
  rw [List.getElem?_range (by decide : 0 < 8),List.getElem?_eq_getElem len] at loc
  refine ⟨bs[0],loc,?_⟩
  rw [hm,List.getElem?_map,List.getElem?_eq_getElem len] <;> rfl

theorem Active.clear_record (ht : Active D t) (hj : j < 16) (hj' : j' < 16)
    (eq : clearRecord D t j = clearRecord D t j') : j = j' := by
  have raw := congrArg (fun a : Record =>
    ((a.own[0]?).bind (·[0]?)).bind fun e => e.fp[0]?) eq
  change (D.localBytes t (clear D t j) 8)[0]? =
    (D.localBytes t (clear D t j') 8)[0]? at raw
  obtain ⟨l,loc,hit⟩ := first_byte ht hj
  obtain ⟨l',loc',hit'⟩ := first_byte ht hj'
  rw [hit,hit'] at raw
  obtain rfl := (Prod.mk.inj (Option.some.inj raw)).2
  have addr := allocLoc_inj loc loc'
  rw [clear_offset,clear_offset] at addr
  omega

private theorem not_quiet (D : Setup S) (t : S.Thread) (j : Nat) :
    ¬Quiet t (clearRecord D t j) := by
  rintro (h|⟨_,st,hs,reads⟩)
  · exact (by decide : (1:Nat) ≠ 0) (congrArg (fun a : Record => a.own.length) h)
  let e : Ev Place := .acc ⟨D.localBytes t (clear D t j) 8,.write .weak 0⟩
  have first : ((clearRecord D t j).own[0]?).bind (·[0]?) = some e := rfl
  rw [hs] at first
  obtain ⟨_,_,_,_,_,eq⟩ := reads e (List.mem_of_getElem? (show st[0]? = some e from first))
  simp [Fields.read,e] at eq

private theorem zero_shape {a : Act} {m : Nat} (h : Shape D t a m (clearRecord D t j)) :
    ∃ j', a = .zero j' ∧ clearRecord D t j = clearRecord D t j' := by
  have two : ((clearRecord D t j).own[0]?).map List.length = some 2 := rfl
  have one : (some (1:Nat)) ≠ some 2 := by decide
  cases a <;> simp only [Shape] at h
  · rw [h] at two; exact (one two).elim
  · obtain ⟨_,e⟩ := h; rw [e] at two; exact (one two).elim
  · obtain ⟨_,_,_,e⟩ := h; rw [e] at two
    exact ((by decide : some (4:Nat) ≠ some 2) two).elim
  · obtain ⟨_,e⟩ := h; rw [e] at two; exact (one two).elim
  · rename_i i
    obtain ⟨_,x,u,e⟩ := h
    have meet : MeetR (clearRecord D t j) ((S.prog.env t).meet full i)
        ⟨site i,x%2^32⟩ u.ins := by rw [e]; exact ⟨0,0,shuffle_head⟩
    unfold clearRecord at meet
    exact (write_no_meet meet).elim
  · obtain ⟨_,e⟩ := h; rw [e] at two; exact (one two).elim
  · exact ⟨_,rfl,h⟩
  · obtain ⟨_,e⟩ := h; rw [e] at two; exact (one two).elim
  rw [h] at two; exact (one two).elim

private theorem zero_indices (D : Setup S) (t : S.Thread) :
    ∃ start : Nat, ∀ i j, (program D t)[i]? = some (Act.zero j) →
      j < 16 ∧ i = start+j := by
  let front := [Act.start] ++ (if tid t < left D t then [Act.saved] else []) ++
    actions Act.input ++ [Act.signal] ++ (List.range 32).map Act.shuffle ++ dotActions t Act.dot
  let tail := if tid t < 128 then [Act.stat,Act.exit] else [Act.exit]
  have seq : program D t = front ++ ((List.range 16).map Act.zero ++ tail) := by
    by_cases live : tid t < left D t <;>
      simp only [program,body,front,tail,live,↓reduceIte,List.append_assoc,
        List.cons_append,List.nil_append]
  refine ⟨front.length,?_⟩
  intro i j hit
  rw [seq] at hit
  by_cases lt : i < front.length
  · rw [List.getElem?_append_left lt] at hit
    have no : Act.zero j ∉ front := by
      unfold front dotActions
      split_ifs <;> simp [actions]
    exact (no (List.mem_of_getElem? hit)).elim
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at hit
  by_cases small : i-front.length < 16
  · rw [List.getElem?_append_left (by simpa using small),List.getElem?_map,
      List.getElem?_range small,Option.map_some] at hit
    have := Act.zero.inj (Option.some.inj hit)
    omega
  rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small)] at hit
  have bad : Act.zero j ∈ tail := List.mem_of_getElem? hit
  unfold tail at bad
  split at bad <;> simp at bad

/-- As in Post.Barrier.classified, a present instruction has already
passed every earlier shuffle and parameter fetch. A clear itself has
no control reply to check. This also handles the part of a hang that
has actually performed a clear. -/
private theorem zero_pos (h : Active D t) (ok : H.Sound) (hj : j < 16) :
    ∃ n, ∀ i, H.Present t i → (H.runs t)[i]? = some (clearRecord D t j) → n = i := by
  obtain ⟨pos,seen⟩ := (uniform D ok).logged D (simulate h) h.launch
  obtain ⟨start,index⟩ := zero_indices D t
  refine ⟨pos (start+j),?_⟩
  intro i present hr
  rcases seen hr present with q | ⟨a,m,shape,here⟩
  · exact (not_quiet D t j q).elim
  obtain ⟨j',rfl,same⟩ := zero_shape shape
  obtain ⟨_,_,_,_,_,a,_,seq,_,act,rfl⟩ := here trivial
  have found : (program D t)[a]? = some (Act.zero j') := by
    rw [seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp act).1,act]
  obtain ⟨hj',idx⟩ := index _ _ found
  obtain rfl := h.clear_record hj hj' same
  rwa [← idx]

/-- An overlapping clearing store has the same CTA, thread, vector,
element and record position. Graph injectivity then gives one event. -/
theorem Clearing.unique (h : Clearing D H z) (h' : Clearing D H z') (ok : H.Sound)
    (hl : H.X.In z (none,l)) (hl' : H.X.In z' (none,l)) : z = z' := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨t,n,j,k,r,ht,hj,hk,lt,hr,own,loc⟩ := h.named hl hn
  obtain ⟨u,n',j',k',r',hu,hj',hk',lt',hr',own',loc'⟩ := h'.named hl' hn
  have addr := allocLoc_inj loc loc'
  obtain ⟨rfl,rfl,rfl⟩ := ht.clear_overlap hu hj hk hj' hk' (by unfold Front.Apart; omega)
  obtain ⟨_,atLine⟩ := zero_pos ht ok hj
  have eq : n = n' :=
    (atLine n ⟨_,_,_,Prog.ev_own hn own (zero_element hr hk)⟩ hr).symm.trans
    (atLine n' ⟨_,_,_,Prog.ev_own hn own' (zero_element hr' hk)⟩ hr')
  apply inj
  rw [own,own',eq]

/-- The caller need not supply the byte list. In particular, each of
the four bytes has a real zero writer even when the reduction label
list of this query word is empty. -/
theorem clear_word (D : Setup S) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hy : y.Valid D.c) (hx : y.x = .q) :
    ∃ ls z, bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls ∧ ls.length = 4 ∧
      Clearing D H z ∧ H.X.IsThread z ∧ ∀ l ∈ ls, H.Clear l z ∧
        ∀ e, Clearing D H e → H.X.In e (none,l) → e = z := by
  obtain ⟨hj,hk,t,ht,_,_,addr⟩ := clear_cell D hy hx
  have element := (ht.clear_access hj).part (w:=8) (n:=2) hk
  have word := element.part (w:=4) (n:=2) (Nat.mod_lt (Strips.queryWord y) (by decide))
  rw [← addr] at word
  obtain ⟨ls,hb,_⟩ := word.bytes t (win:=.sp .global) (.inl rfl)
  obtain ⟨z,hz,own,each⟩ := cleared D all hc hy hx hb
  refine ⟨ls,z,hb,(mapM_getElem? hb).1.trans List.length_range,hz,own,?_⟩
  intro l hl
  have hit := each l hl
  exact ⟨hit,fun _ h hin => h.unique hz (.inl all) hin hit.2.2.1⟩

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.cleared
#print axioms Lachesis.Backward.Pre.Clearing.indices
#print axioms Lachesis.Backward.Pre.Clearing.unique
#print axioms Lachesis.Backward.Pre.clear_word
