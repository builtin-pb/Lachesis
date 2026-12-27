import Kernels.SparseAttention.SoftPositions
import Kernels.SparseAttention.TCore
import Proofs.Kit.Copy

/-! # Events of a product at a recorded instruction

The third event is an accumulator read precisely when the product
accumulates. The result is one write to the entire destination. -/

namespace Lachesis.SparseAttention.Layout
open Front

structure Issue (E : Type) where
  item : Tree.Item
  n : Nat
  issuer : E
  event : Nat → E

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {off m s u i : Nat} {acc : Bool}
    {xs : List Tree.Item} {pos : Nat → Nat}

def Issue.args (p : Issue E) (acc : Bool) :=
  (List.range (if acc then 3 else 2)).map (p.item.told.unit 0)

def Issue.write (p : Issue E) (acc : Bool) := p.event (if acc then 3 else 2)

structure Issued (X : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k)
    (x : Mma) (f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat)
    (as bs ds : List Loc) (p : Issue E) : Prop where
  head : X.ev p.issuer = .own t (t,p.n) 0 (.issue x.issue)
  a : X.ev (p.event 0) = .unit p.issuer
    ⟨as,.read .weak (.feed (if x.aTmem then .tmem else .src)) (p.item.told.unit 0 0)⟩
  b : X.ev (p.event 1) = .unit p.issuer ⟨bs,.read .weak (.feed .src) (p.item.told.unit 0 1)⟩
  c : x.accumulate = true → X.ev (p.event 2) = .unit p.issuer
    ⟨ds,.read .weak (.feed .acc) (p.item.told.unit 0 2)⟩
  result : X.ev (p.write x.accumulate) = .unit p.issuer
    ⟨ds,.write .weak (written x f (p.args x.accumulate) p.item.pick)⟩

private theorem issued (x : Mma)
    (f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat)
    {as bs ds : List Loc} {y : Tree.Item} {n : Nat}
    (exe : (k.prog d).Executes runs X) (hr : (runs t)[n]? = some y.recd)
    (effect : y.recd = record x f as bs ds y.told y.pick) :
    ∃ p : Issue E, p.item = y ∧ p.n = n ∧ Issued X t x f as bs ds p := by
  rw [effect] at hr
  unfold record at hr
  obtain ⟨j,ix,head,_,ev,_⟩ := exe.unit_events hr
  refine ⟨⟨y,n,j,ix⟩,rfl,rfl,head,?_,?_,?_,?_⟩
  · exact ev 0 ⟨as,.read .weak (.feed (if x.aTmem then .tmem else .src)) (y.told.unit 0 0)⟩ rfl
  · exact ev 1 ⟨bs,.read .weak (.feed .src) (y.told.unit 0 1)⟩ rfl
  · intro yes
    exact ev 2 ⟨ds,.read .weak (.feed .acc) (y.told.unit 0 2)⟩ (by rw [yes]; rfl)
  · exact ev (if x.accumulate then 3 else 2)
      ⟨ds,.write .weak (written x f (Issue.args ⟨y,n,j,ix⟩ x.accumulate) y.pick)⟩
      (by cases h : x.accumulate <;> rfl)

theorem qk_site (exe : (k.prog d).Executes runs X)
    (site : Soft.Site xs off m (Tree.qk t.1 s i .done))
    (atRun : Tree.Positions (runs t) xs pos) :
    ∃ p : Issue E, p.n = pos off ∧ xs[off]? = some p.item ∧ (runs t)[p.n]? = some p.item.recd ∧
      Issued X t (qk s i) (Numerics.dot wsKey Numerics.blackwell)
        (rectangle t.1 (qCol i) 128 8) (keys t.1 s i) (dst t.1 400 128) p := by
  obtain ⟨y,hy,obs,_⟩ := site
  have hr := atRun.hit hy
  simp only [Tree.qk] at obs
  obtain ⟨p,hp,hn,facts⟩ := issued (qk s i) (Numerics.dot wsKey Numerics.blackwell)
    (y := y) (as := rectangle t.1 (qCol i) 128 8) (bs := keys t.1 s i) (ds := dst t.1 400 128)
    exe hr obs.effect
  exact ⟨p,hn,by rw [hp,hy],by rw [hp,hn,hr],facts⟩

theorem pv_site (exe : (k.prog d).Executes runs X)
    (site : Soft.Site xs off m (Tree.pv t.1 s u i acc .done))
    (atRun : Tree.Positions (runs t) xs pos) :
    ∃ p : Issue E, p.n = pos off ∧ xs[off]? = some p.item ∧ (runs t)[p.n]? = some p.item.recd ∧
      Issued X t (pv s u i acc) (Numerics.dot wsKey Numerics.blackwell)
        (probs t.1 i) (vals t.1 s u i) (dst t.1 (128*u) 256) p := by
  obtain ⟨y,hy,obs,_⟩ := site
  have hr := atRun.hit hy
  simp only [Tree.pv] at obs
  obtain ⟨p,hp,hn,facts⟩ := issued (pv s u i acc) (Numerics.dot wsKey Numerics.blackwell)
    (y := y) (as := probs t.1 i) (bs := vals t.1 s u i) (ds := dst t.1 (128*u) 256)
    exe hr obs.effect
  exact ⟨p,hn,by rw [hp,hy],by rw [hp,hn,hr],facts⟩

end Lachesis.SparseAttention.Layout
