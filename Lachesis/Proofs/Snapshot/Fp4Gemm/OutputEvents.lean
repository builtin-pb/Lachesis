import Proofs.Snapshot.Fp4Gemm.RingEvents

/-! # The events at a staging byte

A store of a lane's row (`Kept`) or the read by which a lane of warp 0 ships a strip (`Taken`): `staged` says that a staging byte
sees no others. -/
namespace Lachesis.Fp4.Stage
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t t' : Thread ℓ} {V m c i u o : Nat}
  {x y g : E} {l : Loc} {ls ld : List Loc}

/-- Store `i` of thread `t`'s `c`-th line in strip `V`. -/
structure Kept (T : Tale v (fun t => (runs t).length) wins) (t : Thread ℓ) (V c i m : Nat) (x : E) : Prop where
  inside : V < 8 * turns ℓ (pair t)
  low : kind t < 4
  word : i < 4
  did : ∃ q r, rows[c]? = some q ∧ Did T t (strips V q) m r
  name : v.name x = .own t m 0 i
  ev : ∃ n : Nat, G.ev x = .own t (t,m) 0 (.acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak n⟩)

/-- The copy of strip `V` by lane `t`: its issue `g`, the read `x` of the staged bytes `ls` and the write `y` of the elements `ld`. -/
structure Taken (T : Tale v (fun t => (runs t).length) wins) (t : Thread ℓ) (V m : Nat) (g x y : E) (ls ld : List Loc) : Prop where
  inside : V < 8 * turns ℓ (pair t)
  first : kind t = 0
  did : ∃ r, Did T t (strips V 830) m r
  names : v.name g = .own t m 0 0 ∧ v.name x = .unit t m 0 0 ∧ v.name y = .unit t m 0 1
  issue : G.ev g = .own t (t,m) 0 (.issue .bulkGroup)
  read : ∃ z, G.ev x = .unit g ⟨ls,.read .weak (.feed .src) z⟩
  write : G.ev y = .unit g ⟨ld,.copy x⟩
  from' : ∃ ps, (output (tensor ℓ program 10) (M ℓ) (N ℓ)).bytes [toInt 32 (corner ℓ t V).1,toInt 32 (corner ℓ t V).2] (place (rank t) (stagedAt (V % 4))) = some ps ∧
    ls = (ps.filterMap fun p => p.1.map fun _ => p.2).map (fun a => octet t.1 (a - place (rank t) 0)) ∧ (ps.filterMap (·.1)).mapM (ℓ.allocLoc 1) = some ld
  stage : ∀ l ∈ ls, ∃ j < 8192, l = octet t.1 (stagedAt (V % 4) + j)
  cells : ∀ l ∈ ld, ∃ n, Within t V n ∧ ℓ.allocLoc 1 n = some l

/-- A record at the copy's line is a copy. -/
theorem taken_of (W : Whole T) {r : StepOut Loc} (D : Did T t (strips V 830) m r) : ∃ g x y ls ld z, Taken T t V m g x y ls ld ∧ r = storeRec ls ld z := by
  obtain ⟨V',hV,e,_,first⟩ := (made_out (p := strips V 830) (show (830 : Nat) ∈ outLines by decide)).mp D.made
  obtain rfl := (strips_inj e).1
  obtain ⟨ps,ls,ld,z,hps,hls,hld,rfl,stage,cells⟩ := D.shipped
  obtain ⟨g,ng,hg⟩ := D.own W (k := 0) (j := 0) (x := .issue .bulkGroup) rfl
  obtain ⟨x,g',⟨_,ox⟩,nx,ng',ex,rfl,hx⟩ := D.unit_at W (q := 0) (j := 0) rfl
  obtain ⟨y,g'',⟨_,oy⟩,ny,ng'',ey,rfl,hy⟩ := D.unit_at W (q := 0) (j := 1) rfl
  obtain rfl := v.index.inj (ng'.trans ng.symm)
  obtain rfl := v.index.inj (ng''.trans ng'.symm)
  obtain rfl := Cells.op_read hx
  obtain ⟨w,rfl⟩ := Cells.op_copy hy
  obtain rfl := v.index.inj ((Op.copy.inj hy).trans nx.symm)
  exact ⟨_,_,y,_,_,_,⟨hV,first (show (830 : Nat) ∈ shipping by decide),⟨_,D⟩,⟨ng,nx,ny⟩,hg,⟨_,ex⟩,ey,⟨ps,hps,hls,hld⟩,stage,cells⟩,rfl⟩

/-- What stands in a copy's record is its read or its write. -/
theorem taken_at (W : Whole T) {r : StepOut Loc} (D : Did T t (strips V 830) m r) (st : Standing (ℓ.prog program) runs G v.name l x t m r) :
    ∃ g y ls ld, Taken T t V m g x y ls ld ∧ l ∈ ls ∨ Taken T t V m g y x ls ld ∧ l ∈ ld := by
  obtain ⟨g,x',y,ls,ld,z,K,rfl⟩ := taken_of W D
  cases st with
  | @own k j _ _ _ hx => rcases k with _ | k <;> rcases j with _ | j <;> simp [storeRec] at hx
  | @unit k j _ _ _ n hb _ _ _ hl =>
    rcases k with _ | k <;> rcases j with _ | _ | j <;> simp [storeRec] at hb <;> subst hb
    · obtain rfl := v.index.inj (n.trans K.names.2.1.symm); exact ⟨_,_,_,_,.inl ⟨K,hl⟩⟩
    · obtain rfl := v.index.inj (n.trans K.names.2.2.symm); exact ⟨_,_,_,_,.inr ⟨K,hl⟩⟩

/-- **A staging byte is stored by its row's lane and read by the copies of its stage.** -/
theorem staged (W : Whole T) (lo : 1024 ≤ o) (hi : o < 33792) (at_ : G.In x (octet u o)) (mem : G.IsMemOp x) (ni : ¬G.IsInit x) :
    (∃ t V c i m, Kept T t V c i m x) ∨ ∃ t V m g y ls ld, Taken T t V m g x y ls ld := by
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  rcases array_access W (by omega) at_ mem ni with ⟨_,_,_,_,_,_,F,_⟩ | ⟨_,_,_,_,_,U,_⟩ | ⟨t,m,⟨a,b,c,d,q⟩,r,pos,D,_,what⟩
  · obtain ⟨j,hj,e⟩ := F.span _ at_
    have := (octet_inj.mp e).2; have := (slab_spans hj).inside (five _); omega
  · have := U.span.inside (five _); omega
  obtain ⟨line,_⟩ := what.resolve_left (by omega)
  obtain ⟨V,hV,e,low,_⟩ := (made_out (p := ⟨a,b,c,d,q⟩) (by rcases line with a | rfl <;> [exact List.mem_append_left _ a; exact (by decide : (830 : Nat) ∈ outLines)])).mp D.made
  rw [e] at D
  obtain ⟨t',m',_,r',D',pos',st⟩ := place_at T mem ni at_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans pos'))
  obtain rfl := Option.some.inj (D.row.symm.trans D'.row)
  rcases line with line | rfl
  · obtain ⟨c,hc⟩ := List.mem_iff_getElem?.mp line
    obtain ⟨f,rfl⟩ := D.stored hc
    cases st with
    | @own k j _ n ev hx =>
      rcases k with _ | k <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.bind_some,Option.bind_none,reduceCtorEq] at hx
      obtain ⟨i,hi',e'⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hx)
      obtain ⟨small,rfl⟩ := List.getElem?_eq_some_iff.mp hi'
      rw [List.length_range] at small
      cases e'
      exact .inl ⟨t,V,c,j,m,hV,low,small,⟨_,_,hc,D⟩,n,_,by simpa using ev⟩
    | unit _ hb => simp at hb
  · obtain ⟨_,_,_,_,⟨K,_⟩ | ⟨K,hl⟩⟩ := taken_at W D st
    · exact .inr ⟨_,_,_,_,_,_,_,K⟩
    · obtain ⟨n,_,e⟩ := K.cells _ hl
      obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte e; cases e

end Lachesis.Fp4.Stage
