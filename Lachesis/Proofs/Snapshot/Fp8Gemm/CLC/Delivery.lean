import Proofs.Snapshot.Fp8Gemm.CLC.Events
import Proofs.Snapshot.Shared.Project.Singleton

/-! # Both events at a multicast destination -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f : E} {w : Key} {z : Member}
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

def deposits (r : Fin 4) (i : Nat) (e : E) : Prop :=
  i ≤ (B (manager 0)).last ∧ v.name e = .unit (S 0) (begin v u 0 i+26) r 0

def dataBytes (ℓ : KLaunch) (u : Fin ℓ.nctas) (r : Fin 4) (i : Nat) :=
  bytes (ℓ.clusters.cta u r) (payload i) 16

theorem data_event (p : deposits v u r i e) :
    ∃ f raw, v.name f = .own (S 0) (begin v u 0 i+26) 0 r ∧
      G.ev f = .own (S 0) (S 0,begin v u 0 i+26) 0 (.issue (.tryCancel raw)) ∧
      G.ev e = .unit f ⟨dataBytes ℓ u r i,.write .weak raw⟩ := by
  have live := v.index.record (e := e) (t := S 0)
    (i := begin v u 0 i+26) (by rw [p.2]; rfl)
  have hr := List.getElem?_eq_getElem live
  obtain ⟨raw,a,b,c,d,row⟩ := reply_row v u p.1 hr
  rw [row] at hr
  have shape := delivered_at (ℓ := ℓ) (d := (S 0).1) (y := payload i)
    (z := Scheduler.word 208 i) (raw := raw) (a := a) (b := b) (c := c) (e := d) r
  obtain ⟨w,atR⟩ := shape.2
  have done : ((sent ℓ (S 0).1 (payload i) (Scheduler.word 208 i) raw a b c d
      ).unit[r.val]?).bind (·[0]?) = some ⟨dataBytes ℓ u r i,.write .weak raw⟩ := by
    rw [atR,place_home h u _ r.isLt]
    rfl
  obtain ⟨f,y,he,hf,atY⟩ := Prog.unit_ev v.index.atName p.2 hr done
  have eq : y = ⟨dataBytes ℓ u r i,.write .weak raw⟩ := Access.mapR_write (g := v.name) atY
  exact ⟨f,raw,hf,v.index.own hf hr shape.1,by rw [he,eq]⟩

theorem classify_sent (wr : G.Writes e) (le : i ≤ (B (manager 0)).last)
    (pos : (v.name e).record = some (S 0,begin v u 0 i+26)) :
    ∃ r, deposits v u r i e ∨ notify v u r i e := by
  have live := v.index.record pos
  have hr := List.getElem?_eq_getElem live
  obtain ⟨raw,a,b,c,d,row⟩ := reply_row v u le hr
  rw [row] at hr
  cases he : G.ev e with
  | init => exact (v.index.live pos ⟨_,_,he⟩).elim
  | own t rec k act =>
    obtain ⟨n,j,_,nm,atK⟩ := Prog.own_name v.index.atName he
    simp only [nm,Name.record,Option.some.injEq,Prod.mk.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    simp only [ownAt,hr,Option.bind_some,Option.bind_eq_some_iff,sent] at atK
    obtain ⟨st,stage,item⟩ := atK
    have := List.mem_singleton.mp (List.mem_of_getElem? stage)
    subst st
    have hx := List.mem_of_getElem? item
    simp at hx
    subst act
    simp [Exec.Writes,Exec.acc?,he] at wr
  | unit f a' =>
    obtain ⟨t,k,dst,j,out,z,nm,hout,hit,_⟩ := Prog.unit_name v.index.atName he
    simp only [nm,Name.record,Option.some.injEq,Prod.mk.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    cases hout.symm.trans hr
    obtain ⟨xs,hxs,hj⟩ := Option.bind_eq_some_iff.mp hit
    have dstLt : dst < 4 := (List.getElem?_eq_some_iff.mp hxs).choose
    have size : xs.length = 2 := by
      have hx := List.mem_of_getElem? hxs
      simp only [sent,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    refine ⟨⟨dst,dstLt⟩,?_⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact .inl ⟨le,nm⟩
    exact .inr ⟨le,nm⟩

end Lachesis.Gemm.CLC
