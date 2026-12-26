import Proofs.Kit.Events
import Proofs.Kit.Round

/-! Safety of a counted word. Its accesses are object reads or updates.
Every value they can see or leave behind is an arrival count. -/

namespace Lachesis.Exec.Counted

section

variable {I : Ids} {E : Type} {G : Exec I E} {l : I.Loc} [lone : I.Lone l] {a b : E}

theorem reads (hC : G.Counted l) (hm : G.IsMemOp a) (hi : ¬G.IsInit a) (hin : G.In a l) :
    G.Reads a ∧ G.obj a := by
  rcases hC.acc a hin hi with ⟨_,_,_,_,_,he⟩ | ⟨_,_,_,_,_,he⟩ | ⟨_,_,_,_,_,_,he⟩ <;>
    simp [IsMemOp,Reads,Writes,obj,acc?,he,Op.reads,Op.obj,Cond.obj,Upd.obj] at hm ⊢

theorem atomic (hC : G.Counted l) (hma : G.IsMemOp a) (hmb : G.IsMemOp b)
    (hia : ¬G.IsInit a) (hib : ¬G.IsInit b) (ha : G.In a l) (hb : G.In b l) :
    G.AtomicWith a b :=
  .inr ⟨(hC.reads hma hia ha).2,(hC.reads hmb hib hb).2,
    fun _ => ⟨fun h => (hC.one ha h).symm ▸ hb, fun h => (hC.one hb h).symm ▸ ha⟩⟩

open Classical in
/-- A returned wait for a positive count reads an arrival whose history already contains that many. -/
theorem source (hC : G.Counted l) (ha : G.Admitted) {A : Finset E}
    (hA : ∀ z, z ∈ A ↔ G.Arrival l z) {t r k sem n v} (hn : 0 < n)
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read sem (.wait (.reached n)) v⟩)) :
    ∃ z ∈ A, G.rf z l b ∧ n ≤ (A.filter (G.co · z)).card + 1 := by
  have hi := not_init_own hb
  obtain ⟨z, hrf⟩ := ha.wf.rf_total b l (by simp [Reads, acc?, hb, Op.reads]) (by simp [In, fp_own hb, Ev.fp, lone.byte])
  obtain ⟨hw, -, hl, -⟩ := ha.wf.rf_wf z _ b hrf
  have hrv : G.rv b = v := by simp [rv, acc?, hb, Op.rv?]
  have hans := ha.blocks_answers hb rfl
  have hone : ∀ e l', G.In e l → G.In e l' → l' = l := fun _ _ h h' => hC.one h h'
  rcases hC.writes hw hl with hz | hz
  · rw [ha.rv_one hone hrf (by simp [hC.init z hz hl, Val.obj]), hC.init z hz hl] at hrv
    subst v
    simp [Op.answers, Cond.eval, Nat.not_le_of_lt hn] at hans
  have hzA := (hA z).2 hz
  have hwv := bar_count (A := A) ha hone (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2)
    (fun a h => (hA a).1 h) hC.init z hzA
  rw [ha.rv_one hone hrf (by simp [hwv, Val.obj]), hwv] at hrv
  subst v
  exact ⟨z, hzA, hrf, by simpa only [Op.answers, Cond.eval, beq_iff_eq, Option.some.injEq, decide_eq_true_eq] using hans⟩

end

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Finite Th]
  {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)}
  {E : Type} {G : Exec (ids Th Cta Clu L host) E} {l : L} [(ids Th Cta Clu L host).Lone l] {e : E}

theorem finite (hx : P.ExecutesUpTo runs G) (l : L) : {a | G.Arrival l a}.Finite :=
  hx.finite_own fun _ ⟨t,r,k,_,_,he⟩ => ⟨t,r,k,_,he⟩

theorem arrived (hC : G.Counted l) (hx : P.ExecutesUpTo runs G) (ha : G.Admitted)
    (hr : G.Reads e) (hi : ¬G.IsInit e) (hin : G.In e l) : ∃ n, G.rv e = .arrived n := by
  classical
  exact hC.rv_arrived ha (A := (finite hx l).toFinset) (fun _ => by simp) hr hin

theorem defined (hC : G.Counted l) (hx : P.ExecutesUpTo runs G) (ha : G.Admitted)
    {a : Σ p, Op E p} (hin : G.In e l) (hacc : a ∈ G.acc? e) : a.2.defined = true := by
  by_cases hi : G.IsInit e
  · obtain ⟨_,_,he⟩ := hi
    simp [acc?,he] at hacc
  rcases hC.acc e hin hi with ⟨_,_,_,_,v,he⟩ | ⟨_,_,_,_,_,he⟩ | ⟨_,_,_,_,_,v,he⟩
  · obtain ⟨n,hv⟩ := hC.arrived hx ha (by simp [Reads,acc?,he,Op.reads]) hi hin
    simp [rv,acc?,he,Op.rv?] at hv
    simp [acc?,he] at hacc
    subst a; subst v; rfl
  · simp [acc?,he] at hacc
  · obtain ⟨n,hv⟩ := hC.arrived hx ha (by simp [Reads,acc?,he,Op.reads]) hi hin
    simp [rv,acc?,he,Op.rv?] at hv
    simp [acc?,he] at hacc
    subst a; subst v; rfl

theorem owed (hC : G.Counted l) (hx : P.ExecutesUpTo runs G) (ha : G.Admitted)
    (hw : G.Writes e) (hin : G.In e l) : (G.wv e).owed = false := by
  rcases hC.writes hw hin with hi | ⟨_,_,_,_,v,he⟩
  · rw [hC.init e hi hin]; rfl
  obtain ⟨n,hv⟩ := hC.arrived hx ha (by simp [Reads,acc?,he,Op.reads]) (not_init_own he) hin
  simp [rv,acc?,he,Op.rv?] at hv
  simp [wv,acc?,he,hv,Upd.eval,Val.owed]

end Lachesis.Exec.Counted
