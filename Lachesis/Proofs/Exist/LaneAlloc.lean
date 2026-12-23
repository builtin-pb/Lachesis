import Proofs.Exist.LaneCore

/-!
# Choices at an allocator instruction

The lead lane knows the cells only after choosing a base. On the
paired path both allocators test this same base, and the odd lane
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

theorem allocate (fit : Fit P) {addr n mt v b u w w' pv blk g}
    (line : Live (P.env t) s (.alloc addr n)) (site : Active (P.env t) s g (.alloc addr n))
    (h : Instr.step (P.env t) s (.alloc addr n) (mt,v,b,u,w,w',pv,blk) = some (r,z)) :
    ∃ x, legal (P.env t) s x (.alloc addr n) ∧
      ∀ ins (M : Mem L), Prepared P (P.env t) s (.alloc addr n) x ins M := by
  have code := List.mem_of_getElem? site.2.1
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,k,hk,la,hl,y,ha,ld,hd,ss,hs,h⟩ := h
  obtain ⟨_,hop,_⟩ := tcStep_cases h
  refine ⟨Nat.pair x y,by simp [legal,hk],?_⟩
  intro ins M
  apply posted false
  intro a z
  simp only [duty,Nat.unpair_pair,hk,Option.getD_some,Tail]
  split
  · rename_i lead
    refine ⟨limits hk,?_⟩
    cases pair : (P.env t).pair with
    | none =>
      apply Lead.single (ld := ld) hl pair (fun _ m => ((fit.bytes hd).2 _ m).1)
      intro j hj
      obtain ⟨cs,hcs,_⟩ := fit.cells _ _ _ _ code j k hj
      refine ⟨cs,fit.cell hcs,?_⟩
      intro v u fits w w'
      refine reply line (fullMask rfl) ((ins,a,z),v,j,u,w,w',pv,false) (s' := some s) ?_ ?_ ?_
      · simp [Instr.step,hx,hk,hl,ha,hd,Env.sides,pair,tcStep,lead,Side.own,fits,hcs,check,
          grantWord,mark,publish,announce,last]
      · simp [Quiet,grantWord,mark,publish,announce,last]
      · rintro _ ⟨⟩
        exact ⟨rfl,rfl⟩
    | some p =>
      cases rank : (P.env t).rank (P.env t).window with
      | none => simp [Env.sides,pair,rank] at hs
      | some index =>
        rcases Nat.mod_two_eq_zero_or_one index with even|odd
        · have peer : (p.peer la).isSome := by
            cases e : p.peer la with
            | some => rfl
            | none =>
              simp [Env.sides,pair,rank,even] at hs
              subst ss
              simp [lead,pair,rank,even,e] at hop
          obtain ⟨la',mapped⟩ := Option.isSome_iff_exists.mp peer
          apply Lead.even hl pair (by simp [rank,even]) mapped (fun _ m => ((fit.bytes hd).2 _ m).1)
          intro j hj
          obtain ⟨cs,hcs,both⟩ := fit.cells _ _ _ _ code j k hj
          obtain ⟨ds,hds⟩ := Option.isSome_iff_exists.mp (both p pair)
          have make (ins : Offers) (v v' u : Val) (f : v.fits j k) (f' : v'.fits j k) (w w' : Val) :
              Response (P.env t) s (.alloc addr n) (Nat.pair x y) ins false a z
                ([[grantWord la j k v],[grantWord la' j k v'],mark (cs ++ ds) j k u,
                  test p.hand .eq 0,put p.hand (j+1),publish ld j] ++ [announce (P.env t) s w,last (P.env t) s w']) := by
            refine reply line (fullMask rfl) ((ins,a,z),v,j,u,w,w',v',false) (s' := some s) ?_ ?_ ?_
            · simp [Instr.step,hx,hk,hl,ha,hd,Env.sides,pair,rank,even,tcStep,lead,f,f',mapped,hcs,hds,
                check,grantWord,mark,publish,test,put,announce,last]
            · simp [Quiet,grantWord,mark,publish,test,put,announce,last]
            · rintro _ ⟨⟩
              exact ⟨rfl,rfl⟩
          refine ⟨cs ++ ds,?_,make ins⟩
          -- One access reads both sets of cells. The width of a local
          -- cell therefore determines the width on the peer as well.
          have yes := make (fun _ => none) .leftover .leftover .leftover rfl rfl .leftover .leftover
          rw [Response,ite_eq_left (by rfl)] at yes
          obtain ⟨r,z,hv,_⟩ := yes
          obtain ⟨ys,_,_,own⟩ := hv.own_eq
          have mem : Ev.acc ⟨cs ++ ds,.rmw .weak (.alloc j k) none .leftover⟩ ∈ r.own.flatten := by
            rw [own]
            simp [mark]
          have uniform := (fit.widths t _ _ _ hv.valid).1 _ mem rfl
          intro l h
          rcases List.mem_append.mp h with loc|remote
          · exact fit.cell hcs _ loc
          obtain ⟨y,here,_⟩ := Front.mapM_mem hds l remote
          exact uniform.cell (List.mem_append_left _ here) h (fit.cell hcs _ here)
        · apply Lead.odd pair (by simp [rank,odd]) (ld := ld) (fun _ m => ((fit.bytes hd).2 _ m).1)
          intro j w w'
          refine reply line (fullMask rfl) ((ins,a,z),v,j,u,w,w',pv,false) (s' := some s) ?_ ?_ ?_
          · simp [Instr.step,hx,hk,hl,ha,hd,hs,pair,rank,odd,tcStep,lead,check,
              publish,test,put,announce,last]
          · simp [Quiet,publish,test,put,announce,last]
          · rintro _ ⟨⟩
            exact ⟨rfl,rfl⟩
  · rename_i other
    intro v'
    refine reply line (fullMask rfl) ((ins,a,z),v,b,u,w,v',pv,false) (s' := some s) ?_ ?_ ?_
    · simp [Instr.step,hx,hk,hl,ha,hd,hs,tcStep,other,check,last]
    · simp [Quiet,last]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

omit [DecidableEq L] in
private theorem separate (fit : Fit P) {la : L} (hl : (P.env t).alloc = some la) :
    ∀ u j, (P.env u).bar j ≠ la := by
  intro u j h
  exact (fit.bar u j).1 (.inr ⟨t,la,hl,.inl h⟩)

theorem free (geo : Fit P) {addr n mt v u v₁ blk}
    (line : Live (P.env t) s (.dealloc addr n))
    (h : Instr.step (P.env t) s (.dealloc addr n) (mt,v,u,v₁,blk) = some (r,z)) :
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
    let op := Upd.dealloc p k
    let V := N.put [la] ((op.eval v').getD v')
    obtain ⟨u',hu⟩ := Mem.read_exists P.space V cs
    refine ⟨[[.acc ⟨[la],.rmw .weak op none v'⟩,.acc ⟨cs,.rmw .weak op none u'⟩]],?_,
      ⟨Single.okRead hv rfl rfl,Single.okRead hu rfl rfl,trivial⟩,?_⟩
    · refine reply line (fullMask rfl) ((ins,a,w),v',u',v',false) (s' := some s) ?_ ?_ ?_
      · simp only [Instr.step,hp,hx,hk,hl,tcStep,lead,ite_true,hcs,Env.peerWait,Bool.false_eq_true,ite_false,
          Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.append_nil,check,op]
      · simp [Quiet]
      · rintro _ ⟨⟩
        exact ⟨rfl,rfl⟩
    · intro i j y val
      have no : (P.env i).bar j ∉ cs := fun hm => (geo.bar i j).1 (.inl (geo.cell hcs _ hm))
      change (V.put cs _ ((P.env i).bar j)).2 = _
      simp [Mem.put,no,V,separate geo hl,val]
  · apply instant
    refine reply line (fullMask rfl) ((ins,a,w),v,u,v,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hp,hx,hk,hl,tcStep,lead,Env.peerWait,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
        Option.bind_some,List.append_nil,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

omit [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] in
theorem relinquish {la} (hl : (P.env t).alloc = some la)
    (line : Live (P.env t) s .relinquish) :
    Prepared P (P.env t) s .relinquish 0 ins M := by
  apply posted false
  intro a w
  by_cases lead : (P.env t).leads
  · apply update _ la .weak .relinquish (fun _ => rfl)
    intro v
    refine reply line (fullMask rfl) ((ins,a,w),v,v,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hl,tcStep,lead,ite_true,Env.peerWait,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
        Option.bind_some,List.append_nil,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  · apply instant
    refine reply line (fullMask rfl) ((ins,a,w),.leftover,.leftover,false) (s' := some s) ?_ ?_ ?_
    · simp only [Instr.step,hl,tcStep,lead,Env.peerWait,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
        Option.bind_some,List.append_nil,check]
    · simp [Quiet]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

end Lachesis.Exist.Lane
