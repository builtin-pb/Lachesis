import Kernels.FA4Backward.Main.Operands

/-! # A paired multiply, with its two numerical answers

The issue stage names two units. Each receives its own A, both halves
of B and, when accumulating, its previous D. Keep both units' told
values and the actual per-cell picks. Even a product with no numerical
answer still writes a word in each enabled cell.
-/

namespace Lachesis.Backward.Main
open Front Setup Flow
open FA4Causal (spot spot2 tcKey Dots)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {t : S.Thread} {D : Setup S}

/-- Shared and Tensor Memory operands already resolved relative to the
even issuer `t`. The rank argument selects the array's home CTA. -/
structure Product (t : S.Thread) where
  x : Mma
  rows : Nat → List Place
  cols : Nat → List Place
  terms : x.kind.k = tcKey.k

namespace Product

def dq (t : S.Thread) (q i : Nat) (acc : Bool) : Product t :=
  ⟨dqMma q i acc,
   fun j => sharedFp t j 64 fun r z y => 181248 + spot (128*q+16*i+z) r y,
   fun j => sharedFp t j 64 fun r z y => 148480 + spot (128*q+16*i+z) r y,
   by change MmaKind.f16.k = 16; decide +kernel⟩

def score (t : S.Thread) (a b d i : Nat) : Product t :=
  ⟨scoreMma a b d i,
   fun j => sharedFp t j 128 fun r z y => spot2 a r (16*i+z) y,
   fun j => sharedFp t j 64 fun r z y => b + 8192*((16*i+z)/64) + spot r ((16*i+z)%64) y,
   by change MmaKind.f16.k = 16; decide +kernel⟩

def kv (t : S.Thread) (a o i : Nat) (acc : Bool) : Product t :=
  ⟨kvMma a o i acc,fun j => packedFp t j (a+8*i),
   fun j => sharedFp t j 64 fun r z y => o + spot (16*i+z) r y,
   by change MmaKind.f16.k = 16; decide +kernel⟩

def inputs (p : Product t) (j : Nat) : List (List Place × AsyncOperand) :=
  (p.rows j,if p.x.aTmem then .tmem else .src) ::
    (p.cols 0,.src) :: (p.cols 1,.src) ::
    (if p.x.accumulate then [(outFp t j p.x,.acc)] else [])

def dot (p : Product t) (sa sb : List Nat)
    (a b : {xs : List Nat // xs.length = p.x.kind.k}) (c : Nat) : Option Nat :=
  Numerics.dot tcKey Numerics.blackwell sa sb
    ⟨a.1,a.2.trans p.terms⟩ ⟨b.1,b.2.trans p.terms⟩ c

def answers (p : Product t) (j : Nat) (u : Told) :=
  (List.range (p.inputs j).length).map (u.unit j)

def words (p : Product t) (j : Nat) (u : Told) (v : Pick) :=
  (p.x.outs p.dot (p.answers j u) 2 j).zipIdx.map fun (e,k) =>
    e.getD (v.num (Nat.pair j k)) % 2^32

def unit (p : Product t) (j : Nat) (u : Told) (v : Pick) :
    List (Lachesis.Access Place Nat .unit) :=
  (p.inputs j).zipIdx.map (fun ((fp,op),k) =>
    (⟨fp,.read .weak (.feed op) (u.unit j k)⟩ : Lachesis.Access Place Nat .unit)) ++
    [⟨outFp t j p.x,.write .weak ((p.words j u v).foldr (fun w a => w + 2^32*a) 0)⟩]

def record (p : Product t) (u : Told) (v : Pick) : Record :=
  ⟨[[.issue p.x.issue,.issue p.x.issue]],[p.unit 0 u v,p.unit 1 u v]⟩

/-- All dynamic checks after the registers have supplied `p.x`.
The side table is the one returned by the model. -/
structure Ready (p : Product t) : Prop where
  ok : p.x.ok 2 = true
  layout : PairedLayout p.x
  arithmetic : p.x.arith Env.b300 = some p.dot
  resolved : ∃ sides : Nat → Side Place,
    (S.prog.env t).sides = some [sides 0,sides 1] ∧
    ∀ j < 2, (S.prog.env t).mmaReads p.x [sides 0,sides 1] j = some (p.inputs j) ∧
      (S.prog.env t).mmaCells p.x (sides j).tm 2 j = some (outFp t j p.x)

private theorem ready (h : Active D t) (he : block t%2 = 0) (p : Product t)
    (ar : p.x.arith Env.b300 = some p.dot)
    (reads : ∀ {s : Nat → Side Place}, (S.prog.env t).window = 0 →
      (∀ j < 2, AtRank t j (s j)) → ∀ j < 2,
      p.x.ok 2 = true ∧ PairedLayout p.x ∧
      (S.prog.env t).mmaReads p.x [s 0,s 1] j = some (p.inputs j)) : p.Ready := by
  obtain ⟨hw,s,table,hs⟩ := sides D h.launch he
  obtain ⟨ok,layout,_⟩ := reads hw hs 0 (by decide)
  exact ⟨ok,layout,ar,s,table,fun j hj =>
    ⟨(reads hw hs j hj).2.2,layout.destinations (hs j hj)⟩⟩

variable {i q a b d o : Nat}

theorem ready_dq (h : Active D t) (he : block t%2 = 0) (hq : q < 2) (hi : i < 8)
    (acc : Bool) : (dq t q i acc).Ready := by
  refine ready h he _ ?_ (fun {_} hw hs j hj => ?_)
  · simp only [dot,dq,dqMma,Mma.arith]
    rfl
  · exact dq_reads hw hs hj hi hq acc

theorem ready_score (h : Active D t) (he : block t%2 = 0)
    (ha : a = 17408 ∨ a = 50176) (hb : b = 1024 ∨ b = 115712)
    (hd : d = 0 ∨ d = 256) (hi : i < 8) : (score t a b d i).Ready := by
  refine ready h he _ ?_ (fun {_} hw hs j hj => ?_)
  · simp only [dot,score,scoreMma,Mma.arith]
    rfl
  · exact score_reads hw hs hj hi ha hb hd

theorem ready_kv (h : Active D t) (he : block t%2 = 0)
    (ha : a = 0 ∨ a = 256) (ho : o = 82944 ∨ o = 99328) (hi : i < 8)
    (acc : Bool) : (kv t a o i acc).Ready := by
  refine ready h he _ ?_ (fun {_} hw hs j hj => ?_)
  · simp only [dot,kv,kvMma,Mma.arith]
    rfl
  · exact kv_reads hw hs hj hi ha ho acc

private theorem b300 (D : Setup S) (t : S.Thread) : (S.prog.env t).arch = Env.b300 := by
  have eq : (S.prog.env t).arch = (job t).ℓ.arch := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  exact eq.trans (D.common t).2.2.1

variable {p : Product t}

/-- Both units exist even when one rank owns only padding keys. -/
theorem Ready.step (h : p.Ready) (D : Setup S) {s : State} {rd ra rb ri en : Src Reg}
    {at_ : Option Nat} {ms : List (Src Reg)}
    (hx : (S.prog.env t).mmaOf s .f16 rd 0 ra at_ rb ri ms none en = some p.x)
    (u : Told) (v : Pick) :
    Instr.step (S.prog.env t) s u v (.mma .f16 rd 0 ra at_ rb ri ms none en) =
      some (p.record u v,s.adv) := by
  obtain ⟨σ,table,units⟩ := h.resolved
  obtain ⟨r0,d0⟩ := units 0 (by decide)
  obtain ⟨r1,d1⟩ := units 1 (by decide)
  have ar : p.x.arith (S.prog.env t).arch = some p.dot := by
    rw [b300 D t]; exact h.arithmetic
  have guardOk : (guard (p.x.ok 2 = true) : Option Unit) = some () := ite_eq_left h.ok
  simp only [Instr.step,hx,table,ar,Option.bind_eq_bind,Option.bind_some,
    List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd,guardOk,
    show List.range 2 = [0,1] from rfl,List.mapM_cons,List.mapM_nil,
    show [σ 0,σ 1][0]? = some (σ 0) from rfl,
    show [σ 0,σ 1][1]? = some (σ 1) from rfl,r0,r1,d0,d1,h.layout.nonempty,
    Bool.false_eq_true,↓reduceIte]
  rfl

end Product
end Lachesis.Backward.Main
