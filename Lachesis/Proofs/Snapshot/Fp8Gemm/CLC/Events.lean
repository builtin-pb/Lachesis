import Proofs.Kit.Staging.Copy
import Proofs.Snapshot.Fp8Gemm.CLC.Rows
import Proofs.Snapshot.Fp8Gemm.Account

/-! # Physical updates and their issuers -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f : E} {s : Fin 2} {w : Key} {z : Member}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

def receipt (ls : List Loc) (tx : Nat) (val : Val) : Ev Loc :=
  .acc ⟨ls,.rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 tx) (some .ret) val⟩

theorem credit_event (p : returnAt v u x (turn s n) e) :
    ∃ b, G.ev e = .own (T x) (T x,(B x).ack (turn s n)) 0
      (receipt (location ℓ u (.returns,s)) 0 b) := by
  obtain ⟨hx,hi,pos⟩ := p
  have live := v.index.record (e := e) (t := T x) (i := (B x).ack (turn s n)) (by rw [pos]; rfl)
  have hr := List.getElem?_eq_getElem live
  obtain ⟨b,row⟩ := credit_row v u hx hi hr
  refine ⟨b,v.index.own pos hr ?_⟩
  rw [row]
  simp only [Scheduler.word,slot_turn]
  rfl

theorem credit_pays (p : returnAt v u x (turn s n) e) :
    Pays v u e (T x) ((B x).ack (turn s n)) (location ℓ u (.returns,s)) 1 0 :=
  .own (local_to h u x) p.2.2 (credit_event v u p).choose_spec

theorem armed_event (p : prepare v u r (turn s n) e) :
    ∃ b, G.ev e = .own (S (armer r)) (S (armer r),begin v u (armer r) (turn s n)+21) 0
      (receipt (location ℓ u (.full r,s)) 16 b) := by
  change _ ∧ v.name e = .own (S (armer r)) _ 0 0 at p
  have live := v.index.record (e := e) (t := S (armer r))
    (i := begin v u (armer r) (turn s n)+21) (by rw [p.2]; rfl)
  have hr := List.getElem?_eq_getElem live
  obtain ⟨b,row⟩ := arm_row v u (r := r) (i := turn s n) p.1 hr
  refine ⟨b,v.index.own p.2 hr ?_⟩
  rw [row]
  simp only [Scheduler.word,slot_turn]
  rfl

theorem reply_event (p : notify v u r (turn s n) e) :
    ∃ f raw b, v.name f = .own (S 0) (begin v u 0 (turn s n)+26) 0 r ∧
      G.ev f = .own (S 0) (S 0,begin v u 0 (turn s n)+26) 0 (.issue (.tryCancel raw)) ∧
      G.ev e = .unit f (.signal (location ℓ u (.full r,s)) (.mb 0 (-16)) b) := by
  have live := v.index.record (e := e) (t := S 0)
    (i := begin v u 0 (turn s n)+26) (by rw [p.2]; rfl)
  have hr := List.getElem?_eq_getElem live
  obtain ⟨raw,a,b,c,d,row⟩ := reply_row v u p.1 hr
  rw [row] at hr
  have shape := delivered_at (ℓ := ℓ) (d := (S 0).1) (y := payload (turn s n))
    (z := Scheduler.word 208 (turn s n)) (raw := raw) (a := a) (b := b) (c := c) (e := d) r
  obtain ⟨w,atR⟩ := shape.2
  have which : (ℓ.clusters.cta (S 0).1 r) = ℓ.clusters.cta u r :=
    place_home h u _ r.isLt
  have done : ((sent ℓ (S 0).1 (payload (turn s n)) (Scheduler.word 208 (turn s n)) raw a b c d
      ).unit[r.val]?).bind (·[1]?) =
      some (.signal (location ℓ u (.full r,s)) (.mb 0 (-16)) w) := by
    rw [atR,which]
    simp only [Scheduler.word,slot_turn]
    rfl
  obtain ⟨f,y,he,hf,atY⟩ := Prog.unit_ev v.index.atName p.2 hr done
  have eq : y = .signal (location ℓ u (.full r,s)) (.mb 0 (-16)) w :=
    Access.mapR_signal (g := v.name) atY
  exact ⟨f,raw,w,hf,v.index.own hf hr shape.1,by rw [he,eq]⟩

/-- Every payment of the ring, with its thread and record. -/
theorem pays : ∀ {w z}, (ledger v u).Post w n z e →
    ∃ t k, Pays v u e t k (location ℓ u w) (((ledger v u).batch w n).weight z) (((ledger v u).batch w n).bytes z)
  | (.full _,_), .arm, ⟨_,p⟩ => ⟨_,_,.own (local_to h u _) p.2 (armed_event v u p).choose_spec⟩
  | (.full _,_), .completion, ⟨_,p⟩ =>
    have ⟨_,_,_,atF,issue,ev⟩ := reply_event v u p
    ⟨_,_,.unit (local_to h u _) p.2 atF issue ev (.inl (by rw [Exec.tcgen05,issue]; rfl))⟩
  | (.returns,_), .reader _, ⟨_,p⟩ => ⟨_,_,credit_pays v u p⟩

end Lachesis.Gemm.CLC
