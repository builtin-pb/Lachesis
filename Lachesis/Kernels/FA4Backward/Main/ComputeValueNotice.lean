import Kernels.FA4Backward.Main.ComputeValueCommit
import Kernels.FA4Backward.Main.ComputeValuePipe
import Kernels.FA4Backward.Main.Words

/-! # Publication of one product to all the tensor-load warps

There is a single completion per rank. All lanes of that rank must
observe the same phase and cross their own after-fence. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Exec Product

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {P : Ring.Plan Word H.E} {mode : Word → Nat → Ring.Mode}
  {n m p i j : Nat} {l : Place} {w e o c : H.E}

def Notice (H : History S) (P : Ring.Plan Word H.E)
    (t : S.Thread) (n : Nat) (u : S.Thread) (m p i : Nat) : Prop :=
  ∃ a c s v j q z k f,
    H.X.ev c = .own t (t,a) 0 (.issue .commit) ∧ n < a ∧
    H.X.ev s = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v) ∧
    P.arr (.mb (block u) p) i 0 s ∧
    H.X.ev q = .own u (u,j) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong (pollOrder p) .cluster) (.wait (.parity ((i+1)%2 == 0))) z⟩) ∧
    P.wait (.mb (block u) p) (i+1) q ∧
    H.X.ev f = .own u (u,k) 0 (.fence .tcAfter) ∧ j < k ∧ k < m

theorem Notice.after (notice : Notice H P t n u m p i)
    (proto : P.Protocol mode H.X) (hu : Active D u)
    {op target : AsyncOp}
    (x : Work H t n op w) (tracked : op.committed = true) (num : H.X.obj w = false)
    (memory : ∃ l, H.X.In w l ∧ H.X.space l = .tmem)
    (y : Work H u m target e) (tc : target.tcgen05 = true) (raw : H.X.obj e = false) :
    H.X.BaseCause w e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,own,ni,sig,pay,wait,ask,fence,jk,km⟩ := notice
  obtain ⟨_,issue,body⟩ := x
  obtain ⟨_,later,out⟩ := y
  have report := committed_fenced hu issue tracked ⟨num,body⟩ own ni sig wait proto pay ask (Nat.lt_succ_self _)
    memory fence jk
  exact from_report report fence later km tc ⟨raw,out⟩

/-- Any earlier product of this stream is ordered by the pipeline.
Only the boundary between two different writers needs another order. -/
def Old (H : History S) (t : S.Thread) (n : Nat) (op : AsyncOp) (f : H.E) : Prop :=
  ∃ k ≤ n, ∃ p : Product t, ∃ u v, (H.runs t)[k]? = some (p.record u v) ∧
    p.x.issue = op ∧ Work H t k p.x.issue f

def Border (H : History S) (t : S.Thread) (n : Nat) (op : AsyncOp)
    (u : S.Thread) (m : Nat) (l : Place) : Prop :=
  ∀ w e, Work H t n op w → Work H u m .tcLd e →
    H.X.Writes w → H.X.Reads e → H.X.In w l → H.X.In e l →
    ∀ f, H.X.Writes f → H.X.In f l → ¬H.X.IsInit f →
      ¬Old H t n op f → H.X.Cause f w ∨ H.X.Cause e f

theorem Notice.load (proto : P.Protocol mode H.X) (hu : Active D u)
    (x : Product.Issued D H j) (record : x.Recorded)
    (notice : Notice H P x.t x.n u m p i)
    (border : Border H x.t x.n x.p.x.issue u m l)
    (issued : H.X.ev o = .own u (u,m) 0 (.issue .tcLd))
    {v : Val} (read : H.X.ev e = .unit o ⟨[l],.read .weak (.feed .tmem) v⟩)
    (cell : l ∈ outFp x.t j x.p.x)
    {z : Nat} (write : H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak z⟩) :
    H.X.rf w l e := by
  have a : Work H x.t x.n x.p.x.issue w := ⟨_,x.seen.issue,by rw [issueOf,write]⟩
  have b : Work H u m .tcLd e := ⟨_,issued,by rw [issueOf,read]⟩
  have wr : H.X.Writes w := by rw [Writes,acc?,write]; rfl
  have rd : H.X.Reads e := by rw [Reads,acc?,read]; rfl
  have plain : ¬H.X.Writes e := by simp [Writes,acc?,read,Op.writes]
  have left := Touch.output x.active write (by simp [Op.operand?]) cell
  have right : Touch H e l := by
    refine Touch.of_unit D read ?_ (by simp [Op.operand?]) (by simp)
    rintro z hz
    obtain rfl := List.mem_singleton.mp hz
    obtain ⟨r,c,_,eq⟩ := Product.out_cell cell
    exact ⟨block x.t+j,r,c,by rw [eq,x.active.launch]⟩
  have memory : ∃ l, H.X.In w l ∧ H.X.space l = .tmem := by
    obtain ⟨r,c,_,eq⟩ := Product.out_cell cell
    rw [eq,x.active.launch] at left
    exact left.cell D
  refine left.source right wr rd plain (notice.after proto hu a rfl
    (by rw [obj,acc?,write]; rfl) memory b rfl (by rw [obj,acc?,read]; rfl)) ?_
  intro f fr hit ni ne
  by_cases old : Old H x.t x.n x.p.x.issue f
  · obtain ⟨k,le,g,y,z,hr,eq,hf⟩ := old
    obtain ⟨touch,op,_⟩ := hf.write x.active hr fr hit
    rw [eq] at hf
    rcases Nat.lt_or_eq_of_le le with lt|rfl
    · exact .inl (touch.cause left ne (Work.before (p:=x.p) hf a lt
        (.inr ⟨.inl op,by rw [Exec.operand?,acc?,write]; rfl⟩)))
    exact (ne (Work.unique (p:=x.p) (u:=x.u) (v:=x.v) record a hf wr fr left.hit hit)).elim
  exact (border w e a b wr rd left.hit right.hit f fr hit ni old).imp_right .inl

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Notice.load
