import Kernels.FA4Backward.Logged
import Proofs.Kit.Flat
import Proofs.Kit.Value.Observe

/-! # From final accumulator words to the converter and back to final BF16

The two FP32 halves of a load may have unrelated last writers. Even the
bytes of a single zero can have different sources. Restrict the model's
read to four bytes and use the uniqueness in `Final`. In the other direction
one store supplies both halves, each at its own byte offset. -/

namespace Lachesis.Backward.Post.Bytes
open Front Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {e : H.E}
  {x : Buffer} {ℓ : KLaunch} {a n m o i j k z : Nat} {q : S.Thread × Nat}
  {ls ws : List Loc} {g : Place} {v : Val}

private theorem length (h : bytesAt ℓ a n = some ls) :
    (ls.map ((none : Option Nat),·)).length = n := by
  rw [List.length_map]
  exact (mapM_getElem? h).1.trans List.length_range

private theorem width (H : History S) (ls : List Loc) :
    ∀ l ∈ ls.map ((none : Option Nat),·), (H.X.space l).bits = 8 := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [H.graph.space]; rfl

theorem footprint {op : Op Empty .thread} (h : bytesAt D.A.ℓ a n = some ls)
    (event : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a n,op⟩)) :
    H.X.fp e = ls.map (none,·) := by
  rw [fp_own event]
  simp only [Ev.fp,Setup.localBytes,h,Option.getD_some,D.inv.mapped_bytes D.ls h]

private theorem index (h : bytesAt ℓ a n = some ls) (hi : i < n) :
    (ls.map ((none : Option Nat),·))[i]? = (ℓ.allocLoc 1 (a+i)).map (none,·) := by
  have eq := (mapM_getElem? h).2 i
  rw [List.getElem?_range hi,Option.bind_some] at eq
  rw [List.getElem?_map,eq]

private theorem inside (all : bytesAt ℓ a n = some ls) (part : bytesAt ℓ (a+o) m = some ws)
    (fit : o+m ≤ n) (hi : i < m) :
    (ws.map ((none : Option Nat),·))[i]? = (ls.map (none,·))[o+i]? := by
  rw [index part hi,index all (by omega : o+i < n),Nat.add_assoc]

private theorem slice (w o : Nat) (hi : i < m) :
    (Val.num (bits w (8*o) (8*m))).part 8 i = (Val.num w).part 8 (o+i) := by
  rw [Val.part,Val.part]
  unfold bits
  rw [bits_mod _ (8*m) (8*i) 8 (by omega),Nat.div_div_eq_div_mul,← pow_add,Nat.mul_add 8 o i]

/-! ## A plain load after the last writes -/

private theorem latest (no : ¬H.X.Writes e)
    (seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → H.X.Cause w e)
    {s : H.E} (rf : H.X.rf s g e) : ∀ w, H.X.Writes w → H.X.In w g → ¬H.X.co s w := by
  obtain ⟨ws,_,hs,he⟩ := H.ok.wf.rf_wf _ _ _ rf
  intro w hw hl co
  have ne : w ≠ s := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  by_cases init : H.X.IsInit w
  · exact H.ok.co_cycle co (H.ok.wf.co_init _ _ init ws ⟨g,hl,hs⟩ ne)
  exact H.ok.no_read_overwritten rf hw hl ne (by rintro rfl; contradiction)
    (seen w hw init ⟨g,hl,he⟩) co

private theorem reads_latest (hr : H.X.Reads e) (no : ¬H.X.Writes e)
    (seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → H.X.Cause w e)
    (hit : H.X.In e g) {w : H.E} (hw : H.X.Writes w) (hl : H.X.In w g)
    (last : ∀ s, H.X.Writes s → H.X.In s g → ¬H.X.co w s) : H.X.rf w g e := by
  obtain ⟨s,rf⟩ := H.ok.wf.rf_total _ g hr hit
  obtain ⟨ws,_,hs,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_cases eq : w = s
  · rwa [eq]
  rcases H.ok.wf.co_total w s hw ws ⟨g,hl,hs⟩ eq with co|co
  · exact (last s ws hs co).elim
  exact (latest no seen rf w hw hl co).elim

/-- The object check concerns the whole read. A single numeric half alone
cannot exclude an object in the other half under `Exec.Returns`. -/
theorem read_half (ok : D.Access x a 8)
    (read : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a 8,.read .weak .ret v⟩))
    (seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → H.X.Cause w e)
    (ordinary : v.obj = false) (hk : k < 2)
    (fin : Final D.A.ℓ H.X (a+4*k) 4 z) (fallback : Nat) :
    bits (v.loaded 8 fallback) (32*k) 32 = z := by
  obtain ⟨ls,bytes,_,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have fp := footprint bytes read
  have hr : H.X.Reads e := by rw [Exec.Reads,acc?,read]; rfl
  have no : ¬H.X.Writes e := by simp [Exec.Writes,acc?,read,Op.writes]
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,read]; rfl
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv,fp] at ret
  rcases ret with ⟨obj,_⟩ | ⟨⟨w,rfl,lt⟩,parts⟩
  · rw [ordinary] at obj; cases obj
  rw [width_sum (width H ls),length bytes] at lt
  rw [Val.loaded,Nat.mod_eq_of_lt lt]
  obtain ⟨ws,sub,final⟩ := fin
  apply (final _).mp
  refine .inr ⟨⟨_,rfl,?_⟩,?_⟩
  · rw [width_sum (width H ws),length sub]
    exact Nat.mod_lt _ (by decide)
  rintro s g ⟨mem,wr,ins,last⟩
  have pos {i : Nat} (hi : (ws.map ((none : Option Nat),·))[i]? = some g) :
      (ls.map ((none : Option Nat),·))[4*k+i]? = some g := by
    have small := (List.getElem?_eq_some_iff.mp hi).1
    rw [length sub] at small
    rwa [← inside bytes sub (by omega) small]
  have hit : H.X.In e g := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    rw [Exec.In,fp]
    exact List.mem_of_getElem? (pos hi)
  obtain ⟨num,agree⟩ := parts s g (reads_latest hr no seen hit wr ins last)
  refine ⟨num,?_⟩
  intro i p b hi hp hb
  have small := (List.getElem?_eq_some_iff.mp hi).1
  rw [length sub] at small
  have eq := agree (4*k+i) p b (pos hi) hp hb
  rw [width H ws _ mem] at eq ⊢
  rw [show 32*k = 8*(4*k) by omega]
  exact (slice w (4*k) small).trans eq

/-- Both halves have numeric final contents, so an object source
anywhere in this load would contradict one of those two facts. -/
theorem numeric (ok : D.Access x a 8)
    (read : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a 8,.read .weak .ret v⟩))
    (seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → H.X.Cause w e)
    (fin : ∀ k < 2, ∃ z, Final D.A.ℓ H.X (a+4*k) 4 z) : v.obj = false := by
  obtain ⟨ls,bytes,_,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have fp := footprint bytes read
  have hr : H.X.Reads e := by rw [Exec.Reads,acc?,read]; rfl
  have no : ¬H.X.Writes e := by simp [Exec.Writes,acc?,read,Op.writes]
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,read]; rfl
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv] at ret
  suffices ∃ n, v = .num n by obtain ⟨_,rfl⟩ := this; rfl
  apply ret.number
  intro s g rf
  obtain ⟨hw,_,hs,he⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [Exec.In,fp] at he
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  rw [length bytes] at lt
  obtain ⟨z,ws,sub,final⟩ := fin (i/4) (by omega)
  have same := inside bytes sub (by omega) (by omega : i%4 < 4)
  rw [show 4*(i/4)+i%4 = i by omega,hi] at same
  rcases (final z).mpr rfl with ⟨obj,_⟩ | ⟨_,parts⟩
  · cases obj
  exact (parts s g ⟨List.mem_of_getElem? same,hw,hs,latest no seen rf⟩).1

theorem visible (read : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a n,.read .weak .ret v⟩))
    {w : H.E} {u : S.Thread} (issuer : H.X.thOf w = some u) (prior : u.1.val < t.1.val) :
    H.X.Cause w e := by
  refine H.visible D.inv D.ls prior issuer (fun need => H.starts need read ?_) ?_ ?_ ?_
  · rintro ⟨_,_,_,start⟩
    exact nomatch read.symm.trans start
  · rw [H.graph.own_cta read]; rfl
  · simp [Exec.Plain,Exec.tcgen05,Exec.issueOf,read]
  simp [Exec.proxy,read]

/-- The stream boundary suffices even when one accumulator is still its
initial zero and the other has many updates. -/
theorem read_pair (ok : D.Access x a 8)
    (read : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a 8,.read .weak .ret v⟩))
    (prior : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e →
      ∃ u : S.Thread, H.X.thOf w = some u ∧ u.1.val < t.1.val)
    {r : Nat → Nat} (fin : ∀ k < 2, Final D.A.ℓ H.X (a+4*k) 4 (r k))
    (hk : k < 2) (fallback : Nat) : bits (v.loaded 8 fallback) (32*k) 32 = r k := by
  have seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → H.X.Cause w e := by
    intro w hw non overlap
    obtain ⟨_,issuer,lt⟩ := prior w hw non overlap
    exact visible read issuer lt
  exact read_half ok read seen (numeric ok read seen (fun i hi => ⟨_,fin i hi⟩)) hk (fin k hk) fallback

/-! ## One store, two final numbers -/

/-- `returns_slice` is stated for physical footprints. Flatten only the
locations, keeping the original events and the same source relation. -/
private theorem observe {src : H.E → Place → Prop} {w : Nat}
    (hv : H.X.wv e = .num w)
    (lt : z < 2 ^ (8 * (ls.map ((none : Option Nat),·)).length))
    (parts : ∀ (i : Nat) g, (ls.map ((none : Option Nat),·))[i]? = some g →
      (∃ p : Nat, (H.X.fp e)[p]? = some g) ∧
       ∀ p : Nat, (H.X.fp e)[p]? = some g → (Val.num w).part 8 p = (Val.num z).part 8 i)
    (hs : ∀ s g, src s g ↔ s = e ∧ g ∈ ls.map ((none : Option Nat),·)) :
    ∀ y, H.X.Returns src (ls.map (none,·)) (.num y) ↔ y = z := by
  let Y : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place) H.E :=
    { H.X with ev := fun s => (H.X.ev s).flat }
  have flat : Flat H.X Y := ⟨fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [flat.wv] at hv
  rw [flat.fp] at parts
  rw [flat.returns]
  obtain ⟨ret,unique⟩ := returns_slice (G:=Y) hs hv lt (width H ls) parts
  exact fun y => ⟨unique y,fun eq => eq.symm ▸ ret⟩

/-- The only noninitial store at the four bytes also determines each
individual BF16 result. The event value here is already store-width. -/
theorem store_half (ok : D.Access x a 4)
    (write : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a 4,.write .weak z⟩))
    (only : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w e → w = e)
    (hk : k < 2) : Final D.A.ℓ H.X (a+2*k) 2 (bits z (16*k) 16) := by
  obtain ⟨ls,bytes,_,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  have small := ok.part (n:=2) (w:=2) hk
  rw [Nat.mul_comm k 2] at small
  obtain ⟨ws,sub,_,_⟩ := small.bytes t (win:=.sp .global) (.inl rfl)
  have fp := footprint bytes write
  have hw : H.X.Writes e := by rw [Exec.Writes,acc?,write]; rfl
  have hv : H.X.wv e = .num z := by rw [Exec.wv,acc?,write]; rfl
  have nd : (H.X.fp e).Nodup := by
    rw [fp]
    exact (bytesAt.distinct bytes).map (fun _ _ he => (Prod.mk.inj he).2)
  have pos {i : Nat} {g : Place} (hi : (ws.map ((none : Option Nat),·))[i]? = some g) :
      (H.X.fp e)[2*k+i]? = some g := by
    have lim := (List.getElem?_eq_some_iff.mp hi).1
    rw [length sub] at lim
    rwa [fp,← inside bytes sub (by omega) lim]
  have covered (g : Place) (hg : g ∈ ws.map ((none : Option Nat),·)) : H.X.In e g := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
    exact List.mem_of_getElem? (pos hi)
  have prior (g : Place) (hg : g ∈ ws.map ((none : Option Nat),·))
      (w : H.E) (wr : H.X.Writes w) (hit : H.X.In w g) (ne : w ≠ e) : H.X.co w e := by
    have overlap : H.X.Overlap w e := ⟨g,hit,covered g hg⟩
    by_cases init : H.X.IsInit w
    · exact H.ok.wf.co_init _ _ init hw overlap ne
    exact (ne (only w wr init overlap)).elim
  refine ⟨ws,sub,?_⟩
  unfold Ends
  refine observe (H:=H) (ls:=ws) hv ?_ ?_ ?_
  · rw [length sub]
    exact Nat.mod_lt _ (by decide)
  · intro i g hi
    have lim := (List.getElem?_eq_some_iff.mp hi).1
    rw [length sub] at lim
    have hp := pos hi
    refine ⟨⟨_,hp⟩,?_⟩
    intro p hp'
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨_,eq'⟩ := List.getElem?_eq_some_iff.mp hp'
    rw [(List.Nodup.getElem_inj_iff nd).mp (eq'.trans eq.symm),show 16*k = 8*(2*k) by omega]
    exact (slice z (2*k) lim).symm
  intro w g
  constructor
  · rintro ⟨hg,wr,hit,last⟩
    refine ⟨?_,hg⟩
    by_contra ne
    exact last e hw (covered g hg) (prior g hg w wr hit ne)
  rintro ⟨eq,hg⟩
  subst w
  refine ⟨hg,hw,covered g hg,?_⟩
  intro s wr hit co
  exact H.ok.co_cycle co (prior g hg s wr hit (by rintro rfl; exact H.ok.wf.co_irrefl _ co))

end Lachesis.Backward.Post.Bytes

#print axioms Lachesis.Backward.Post.Bytes.read_pair
#print axioms Lachesis.Backward.Post.Bytes.store_half
