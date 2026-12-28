import Kernels.FA4SplitContext.MapParameter
import Kernels.FA4SplitContext.MapRebuild
import Kernels.FA4SplitContext.MapWalk

/-! # Replacing successive fields of the descriptor

An edit reads the preceding state before writing the entire slot.
The third replacement is the unique change to the decoded V view. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r w e : H.E} {x i n b : Nat}

/-- Every competing source is initial or older than this write. -/
structure Latest (H : History c S p f a) (e r : H.E) : Prop where
  different : e ≠ r
  ordered : H.X.Cause e r
  prior : ∀ ⦃w l⦄, H.X.rf w l r → H.X.In e l →
    H.X.IsInit w ∨ w = e ∨ H.X.Cause w e

theorem Latest.unique (last : Latest H e r) (write : H.X.Writes e) (ni : ¬H.X.IsInit e)
    {l : Location} (rf : H.X.rf w l r) (hit : H.X.In e l) : w = e := by
  rcases last.prior rf hit with init|eq|before
  · exact (H.ok.no_read_init rf init write hit ni last.different last.ordered).elim
  · exact eq
  by_contra ne
  exact H.ok.cohCause e w (.inr (.inl (H.ok.co_of_cause_rf rf write hit (Ne.symm ne)
    last.different last.ordered))) before

def initialWords (H : History c S p f a) (x : Nat) (r : H.E) : Prop :=
  ∀ j < 16, ∃ (w : H.E) (t : S.Thread) (i : Nat), Latest H w r ∧
    H.X.ev w = .own t (t,i) 0 (.acc
      ⟨workspace c p.ℓ x (8*j) 8,.write .weak (word (f.ℓ.arg 11) j)⟩)

theorem first_read (hx : x < c.slots) (init : initialWords H x r)
    (read : H.X.Reads r) (fp : H.X.fp r = slot c p.ℓ x 0 128) :
    H.X.rv r = .num (f.ℓ.arg 11) := by
  refine read_slot read fp (initial_map H).1 ?_
  intro j hj u rf
  obtain ⟨w,t,i,last,ev⟩ := init (j/8) (by omega)
  have get : (H.X.fp w)[j%8]? = some (none,arrayLoc c p.ℓ .maps (128*x+j)) := by
    rw [fp_own ev]
    simp only [Ev.fp,on_slot H hx (show 8*(j/8)+8 ≤ 128 by omega)]
    rw [slot_get (by omega : j%8 < 8),show 128*x+8*(j/8)+j%8 = 128*x+j by omega]
  obtain rfl := last.unique (by rw [Writes,acc?,ev]; rfl) (not_init_own ev)
    rf (List.mem_of_getElem? get)
  refine ⟨word (f.ℓ.arg 11) (j/8),_,?_,get,?_⟩
  · rw [wv,acc?,ev]; rfl
  rw [part_eight,part_eight,word,History.field_byte (by omega : j%8 < 8),Nat.div_add_mod]

inductive Chain (H : History c S p f a) (x b : Nat) : Nat → H.E → Prop
  | seeds {r : H.E} : initialWords H x r → Chain H x b 0 r
  | step {n : Nat} {r e : H.E} {t : S.Thread} {i pc m : Nat} {field : MapField} {value y : Nat} {v : Val} :
      Chain H x b n e → Latest H e r →
      (edits c b)[n]? = some (field,value) →
      (edit pc (workspace c p.ℓ x 0 128) c f.ℓ b field).shape m
        ⟨[[.acc ⟨workspace c p.ℓ x 0 128,.rmw .weak (.atom .exch [y] 128) none v⟩]],[]⟩ →
      H.X.ev e = .own t (t,i) 0 (.acc
        ⟨workspace c p.ℓ x 0 128,.rmw .weak (.atom .exch [y] 128) none v⟩) →
      Chain H x b (n+1) r

theorem write_view {pc m field value y v}
    (op : (edits c b)[n]? = some (field,value))
    (shape : (edit pc (workspace c p.ℓ x 0 128) c f.ℓ b field).shape m
        ⟨[[.acc ⟨workspace c p.ℓ x 0 128,.rmw .weak (.atom .exch [y] 128) none v⟩]],[]⟩)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc
        ⟨workspace c p.ℓ x 0 128,.rmw .weak (.atom .exch [y] 128) none v⟩))
    (old : ∃ a < 2^1024, H.X.rv e = .num a ∧
      f.ℓ.mapOf a = some (c.view .v (if n < 3 then c.keys else c.k (b+1)))) :
    y < 2^1024 ∧ H.X.wv e = .num y ∧
      f.ℓ.mapOf y = some (c.view .v (if n+1 < 3 then c.keys else c.k (b+1))) := by
  obtain ⟨u,small,num,decoder⟩ := old
  have vv : v = .num u := (show H.X.rv e = v by rw [rv,acc?,ev]; rfl).symm.trans num
  obtain ⟨v',y',eq,fit,repl⟩ := shape
  simp only [StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,
    Op.rmw.injEq,Upd.atom.injEq,true_and,and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have out := repl _ _ vv small decoder
  have written : H.X.wv e = .num y := by
    subst v
    rw [wv,acc?,ev]
    change ((Upd.eval (.atom .exch [y] 128) (.num u)).getD (.num u)) = .num y
    simp only [Upd.eval,AtomOp.apply,Option.getD_some,Nat.mod_eq_of_lt (show y < 2^(8*128) from fit)]
  refine ⟨fit,written,?_⟩
  have bound := (List.getElem?_eq_some_iff.mp op).1
  change n < 10 at bound
  interval_cases n <;> cases op <;> exact out

theorem chain_read (hx : x < c.slots) (chain : Chain H x b n r)
    (read : H.X.Reads r) (fp : H.X.fp r = slot c p.ℓ x 0 128) :
    ∃ a < 2^1024, H.X.rv r = .num a ∧
      f.ℓ.mapOf a = some (c.view .v (if n < 3 then c.keys else c.k (b+1))) := by
  induction chain with
  | seeds init => exact ⟨_,(initial_map H).1,first_read hx init read fp,(initial_map H).2⟩
  | @step n r e t i pc m field value y v prior last op shape ev ih =>
    have wfp : H.X.fp e = slot c p.ℓ x 0 128 := by rw [fp_own ev]; exact on_slot H hx (by decide)
    obtain ⟨fit,written,out⟩ := write_view op shape ev (ih (by rw [Exec.Reads,acc?,ev]; rfl) wfp)
    refine ⟨y,fit,read_slot read fp fit ?_,out⟩
    · intro j hj w rf
      have get : (H.X.fp e)[j]? = some (none,arrayLoc c p.ℓ .maps (128*x+j)) := by
        rw [wfp]; exact slot_get hj
      obtain rfl := last.unique (by rw [Writes,acc?,ev]; rfl) (not_init_own ev)
        rf (List.mem_of_getElem? get)
      exact ⟨_,_,written,get,rfl⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.chain_read
