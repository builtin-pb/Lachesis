import Proofs.Exist.LaneCore

/-!
# What a lane picks at an allocator instruction

The lead lane knows the cells only after picking a base. A pair's odd lane
takes the address from the hand-over byte. A free or relinquish can
return without the optional extra peer wait.
-/

namespace Lachesis.Exist.Lane

open Front

variable {Th Cta Clu L R : Type} [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {t : Th} {s z : TState R} {r : StepOut L}
  {M : Mem L} {ins : Offers}

private theorem limits {x k} (hk : nUnits x = some k) : 0 < k ∧ k ≤ allocUnits := by
  unfold nUnits at hk
  split at hk
  · rename_i bound
    cases hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bound
    simp only [unitCols,allocUnits,tmemCols]
    omega
  · cases hk

/-- What an allocation's reads after its meeting are told: the allocators' states, the cells' contents, the
word at the last arrival and wait, and the hand-over byte. -/
private def grants (v u w w' h : Val) : Nat → Val
  | 0 => v | 2 => u | 3 => w | 4 => w' | _ => h

/-- An allocation picks base `b`, and no wait for its peer to pick the base up. -/
private def based (b : Nat) : Pick := ⟨fun | 0 => b | _ => 0,fun _ _ _ => none⟩

theorem allocate (fit : Basis P) {addr n told pick g}
    (line : Live (P.env t) s (.alloc addr n)) (site : Active (P.env t) s g (.alloc addr n))
    (h : Instr.step (P.env t) s told pick (.alloc addr n) = some (r,z)) :
    ∃ x, legal (P.env t) s x (.alloc addr n) ∧
      ∀ ins (M : Mem L), Prepared P (P.env t) s (.alloc addr n) x ins M := by
  have code := List.mem_of_getElem? site.2.1
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,k,hk,la,hl,y,ha,ld,hd,ss,hs,h⟩ := h
  obtain ⟨_,hop,_⟩ := tcStep_cases h
  refine ⟨Nat.pair x y,by simp [legal,hk],?_⟩
  intro ins M
  have all : lineMask (P.env t) s = full := line.1.trans (maskAt_full rfl)
  apply posted false
  intro a z
  simp only [duty,Nat.unpair_pair,hk,Option.getD_some,Tail]
  split
  · rename_i lead
    refine ⟨limits hk,?_⟩
    by_cases odd : (P.env t).side = 1
    · cases pair : (P.env t).pair with
      | none => simp [Env.side,pair] at odd
      | some p =>
        apply Lead.told pair odd (ld := ld) (fun _ m => ((fit.bytes hd).2 _ m).1)
        intro h w w'
        refine reply line (fullMask rfl) (f := grants w w w w' h) (pick := .all) (z := s) ?_ ?_ rfl
        · simp [Instr.step,hx,hk,hl,ha,hd,hs,pair,odd,tcStep,lead,check,
            publish,test,put,announce,last,slotAt,all,answer,grants]
        · simp [Quiet,publish,test,put,announce,last]
    apply Lead.take hl odd (fun _ m => ((fit.bytes hd).2 _ m).1)
    intro j hj
    obtain ⟨cs,hcs,both⟩ := fit.cells _ _ _ _ code j k hj
    obtain ⟨fps,hf,mine⟩ : ∃ fps, (ss.mapM fun c => ((P.env t).span (unitCols * j) tmemLanes (unitCols * k)).bind (·.mapM c.tm)) = some fps ∧
        ∀ l ∈ fps.flatten, ∃ m ∈ fps.flatten, Cell P m := by
      cases pair : (P.env t).pair with
      | none =>
        obtain rfl : _ = ss := by simpa [Env.sides,pair] using hs
        exact ⟨[cs],by simp [Side.own,hcs],fun l h => ⟨l,h,fit.cell hcs _ (by simpa using h)⟩⟩
      | some p =>
        obtain ⟨ds,hds⟩ := Option.isSome_iff_exists.mp (both p pair)
        simp only [Env.sides,pair,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
        obtain ⟨index,rank,rfl⟩ := hs
        have even : index % 2 = 0 := by simp [Env.side,pair,rank] at odd; omega
        refine ⟨[cs,ds],by simp [show (P.env t).side = 0 by simp [Env.side,pair,rank,even],hcs,hds],fun l h => ?_⟩
        obtain ⟨y,here⟩ : ∃ y, y ∈ cs := by
          rcases List.mem_append.mp (by simpa using h : l ∈ cs ++ ds) with own|remote
          · exact ⟨l,own⟩
          · exact (Front.mapM_mem hds l remote).imp fun _ h => h.1
        exact ⟨y,by simp [here],fit.cell hcs _ here⟩
    have make (ins : Offers) (v u h w w' : Val) (fits : (Cond.room k).eval v = some true → v.fits j k) :
        Response (P.env t) s (.alloc addr n) (Nat.pair x y) ins false a z
          ([[grantWord la j k v],mark fps.flatten j k u] ++ handed (P.env t) h (j+1) ++ [publish ld j] ++
            [announce (P.env t) s w,last (P.env t) s w']) := by
      refine reply line (fullMask rfl) (f := grants v u w w' h) (pick := based j) (z := s) ?_ ?_ rfl
      · cases pair : (P.env t).pair <;>
          simp [Instr.step,hx,hk,hl,ha,hd,hs,odd,pair,tcStep,lead,hf,ite_eq_left fits,check,grantWord,mark,handed,publish,test,put,announce,
            last,slotAt,all,answer,grants,based,guard]
      · cases pair : (P.env t).pair <;> simp [Quiet,grantWord,mark,handed,pair,publish,test,put,announce,last]
    refine ⟨fps.flatten,?_,fun v u h f w w' => make ins v u h w w' f⟩
    -- One access reads the cells of every side. The width of a local
    -- cell therefore determines the width on the peer as well.
    have yes := make (fun _ => none) .leftover .leftover .leftover .leftover .leftover (by simp [Cond.eval])
    rw [Response,ite_eq_left (by rfl)] at yes
    obtain ⟨r,z,hv,_⟩ := yes
    obtain ⟨ys,_,own⟩ := hv.own_eq
    have uniform := (fit.widths t _ _ _ hv.valid).1 ⟨fps.flatten,.rmw .weak (.alloc j k) none .leftover⟩
      (by rw [own]; simp [mark]) rfl
    intro l h
    obtain ⟨m,hm,cell⟩ := mine l h
    exact uniform.cell hm h cell
  · rename_i other
    intro v'
    refine reply line (fullMask rfl) (f := grants v' v' v' v' v') (pick := .all) (z := s) ?_ ?_ rfl
    · simp [Instr.step,hx,hk,hl,ha,hd,hs,tcStep,other,check,last,slotAt,all,answer,grants]
    · simp [Quiet,last]

omit [DecidableEq L] in
private theorem separate (fit : Basis P) {la : L} (hl : (P.env t).alloc = some la) :
    ∀ u j, (P.env u).bar j ≠ la := by
  intro u j h
  exact (fit.bar u j).1 (.inr ⟨t,h ▸ hl⟩)

theorem free (geo : Basis P) {addr n told pick}
    (line : Live (P.env t) s (.dealloc addr n))
    (h : Instr.step (P.env t) s told pick (.dealloc addr n) = some (r,z)) :
    ∃ x, legal (P.env t) s x (.dealloc addr n) ∧
      ∀ ins (M : Mem L), Prepared P (P.env t) s (.dealloc addr n) x ins M := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,x,hx,k,hk,la,hl,h⟩ := h
  obtain ⟨_,hop,_⟩ := tcStep_cases h
  refine ⟨Nat.pair x p,trivial,?_⟩
  intro ins M
  apply posted false
  intro a w
  by_cases lead : (P.env t).leads
  · simp only [lead,ite_true,Option.bind_eq_some_iff] at hop
    obtain ⟨cs,hcs,_⟩ := hop
    intro N
    obtain ⟨v',hv⟩ := Mem.read_exists P.space N [la]
    let op := Upd.dealloc (P.env t).side p k
    let V := N.put [la] ((op.eval v').getD v')
    obtain ⟨u',hu⟩ := Mem.read_exists P.space V cs
    refine ⟨[[.acc ⟨[la],.rmw .weak op none v'⟩,.acc ⟨cs,.rmw .weak op none u'⟩]],?_,
      ⟨Single.okRead hv rfl rfl,Single.okRead hu rfl rfl,trivial⟩,?_⟩
    · refine reply line (fullMask rfl) (f := fun | 0 => v' | _ => u') (pick := .all) (z := s) ?_ ?_ rfl
      · simp only [Instr.step,hp,hx,hk,hl,tcStep,lead,ite_true,hcs,Env.peerWait,bne_self_eq_false,Bool.false_eq_true,ite_false,
          Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.append_nil,check,op]
        rfl
      · simp [Quiet]
    · intro i j y val
      have no : (P.env i).bar j ∉ cs := fun hm => (geo.bar i j).1 (.inl (geo.cell hcs _ hm))
      change (V.put cs _ ((P.env i).bar j)).2 = _
      simp [Mem.put,no,V,separate geo hl,val]
  · apply instant
    refine reply line (fullMask rfl) (f := fun _ => a) (pick := .all) (z := s) ?_ (by simp [Quiet]) rfl
    simp only [Instr.step,hp,hx,hk,hl,tcStep,lead,Env.peerWait,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
      Option.bind_some,List.append_nil,check]
    rfl

omit [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] in
theorem relinquish {la} (hl : (P.env t).alloc = some la)
    (line : Live (P.env t) s .relinquish) :
    Prepared P (P.env t) s .relinquish 0 ins M := by
  apply posted false
  intro a w
  by_cases lead : (P.env t).leads
  · apply update _ la .weak (.relinquish (P.env t).side) (fun _ => rfl)
    intro v
    refine reply line (fullMask rfl) (f := fun _ => v) (pick := .all) (z := s) ?_ (by simp [Quiet]) rfl
    simp only [Instr.step,hl,tcStep,lead,ite_true,Env.peerWait,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
      Option.bind_some,List.append_nil,check]
    rfl
  · apply instant
    refine reply line (fullMask rfl) (f := fun _ => a) (pick := .all) (z := s) ?_ (by simp [Quiet]) rfl
    simp only [Instr.step,hl,tcStep,lead,Env.peerWait,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
      Option.bind_some,List.append_nil,check]
    rfl

end Lachesis.Exist.Lane
