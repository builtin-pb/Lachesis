import Proofs.Kit.Matrix.Cells
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Step

/-!
# Enabling allocator instructions

An allocation can choose the first column. Its placement proof needs
the allocator and the cells taken by each side. Freeing accesses only
the local cells, including in a paired launch.
-/

namespace Lachesis.Flow.Can
open Front Prog

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {x n : Src Nat} {width o k : Nat} {s : State}

private def offer (e : Env Nat Loc) : Meet := (fun _ => none,.arrived 0,.arrived e.peers)

private theorem meeting {e : Env Nat Loc} {i : Instr Nat} {x : Nat}
    {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))}
    (mask : i.mask = some (.imm full)) (ok : (rest ()).isSome) :
    ∃ r u, tcStep e s i x (offer e) rest after = some (r,u) := by
  obtain ⟨stages,hit⟩ := Option.isSome_iff_exists.mp ok
  have h : (if e.leads then rest () else some []) = some (if e.leads then stages else []) := by
    rw [hit]
    split <;> rfl
  exact ⟨_,_,tcStep_some h mask rfl (by simp [offer,MeetOk,ArgOk,Offers.all])⟩

private theorem room (hu : nUnits width = some k) :
    k ≤ 16 ∧ (Val.tmem TmemState.init).fits 0 k := by
  unfold nUnits at hu
  split at hu
  · rename_i legal
    cases hu
    simp at legal
    rcases legal with rfl|rfl|rfl|rfl|rfl <;> decide
  contradiction

theorem allocate {addr} {ss : List (Side Loc)}
    (sides : ((ℓ.prog d).env t).sides = some ss)
    (placed : ∀ b ∈ ss, (b.tm (.alloc t.1)).isSome ∧ ∀ r c, (b.tm (.cell t.1 r c)).isSome)
    (hx : s.val ((ℓ.prog d).env t) x = some addr)
    (hn : s.val ((ℓ.prog d).env t) n = some width)
    (hu : nUnits width = some k)
    (space : (((ℓ.prog d).env t).bytes (.sp .shared) 4 4 addr).isSome) :
    Can ((ℓ.prog d).env t) s (.alloc x n) := by
  let e := (ℓ.prog d).env t
  obtain ⟨len,fit⟩ := room hu
  obtain ⟨_,slot⟩ := Option.isSome_iff_exists.mp space
  have span : e.span 0 128 (32*k) = some (rectangle t.1 0 128 (32*k)) :=
    locate_span ℓ d t.1 t.2 le_rfl (by omega)
  have words := mapM_isSome (l:=ss) (f:=fun b : Side Loc => b.tm (.alloc t.1)) (fun b h => (placed b h).1)
  have cells : (ss.mapM fun b : Side Loc => (rectangle t.1 0 128 (32*k)).mapM b.tm).isSome := by
    apply mapM_isSome
    intro b h
    apply mapM_isSome
    intro cell mem
    obtain ⟨r,_,j,_,rfl⟩ := mem_rectangle.mp mem
    exact (placed b h).2 _ _
  obtain ⟨ls,words⟩ := Option.isSome_iff_exists.mp words
  obtain ⟨cs,cells⟩ := Option.isSome_iff_exists.mp cells
  have ok : ([Val.tmem TmemState.init, .tmem TmemState.init].take ss.length).all
      (·.fits 0 k) := by
    apply List.all_eq_true.mpr
    intro v hv
    have := List.mem_of_mem_take hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at this
    exact this.symm ▸ fit
  refine ⟨(offer e,.tmem TmemState.init,0,.unheld,.arrived e.peers,
    .arrived (e.peers+1),.tmem TmemState.init,false),?_⟩
  change s.val e x = _ at hx
  change s.val e n = _ at hn
  change e.bytes _ _ _ _ = _ at slot
  change e.sides = _ at sides
  change ∃ r u, Instr.step e _ _ _ = some (r,u)
  simp only [Instr.step,hn,hu,show e.alloc = some (.alloc t.1) from rfl,hx,slot,sides,
    Option.bind_eq_bind,Option.bind_some]
  apply meeting rfl
  split
  · rfl
  simp only [guard,ok,↓reduceIte,words,tmemLanes,unitCols,Nat.mul_zero,
    span,Option.bind_some,Option.pure_def]
  rw [cells]
  rfl

theorem free (hx : s.val ((ℓ.prog d).env t) x = some (32*o))
    (hn : s.val ((ℓ.prog d).env t) n = some width)
    (hu : nUnits width = some k) (limit : o+k ≤ 16) :
    Can ((ℓ.prog d).env t) s (.dealloc x n) := by
  have span : ((ℓ.prog d).env t).span (32*o) 128 (32*k) = some (rectangle t.1 (32*o) 128 (32*k)) :=
    locate_span ℓ d t.1 t.2 le_rfl (by omega)
  refine ⟨(offer ((ℓ.prog d).env t),.tmem TmemState.init,.num 0,.leftover,false),?_⟩
  simp only [Instr.step,hx,hn,hu,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Option.bind_eq_bind,Option.bind_some]
  exact meeting rfl (by simp [span,unitCols,tmemLanes])

theorem relinquish : Can ((ℓ.prog d).env t) s .relinquish := by
  refine ⟨(offer ((ℓ.prog d).env t), .tmem TmemState.init,.leftover,false),?_⟩
  simp only [Instr.step,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Option.bind_eq_bind,Option.bind_some]
  exact meeting rfl rfl

#print axioms allocate
#print axioms free
end Lachesis.Flow.Can
