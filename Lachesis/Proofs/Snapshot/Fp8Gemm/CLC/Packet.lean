import Proofs.Snapshot.Fp8Gemm.CLC.Delivery

/-! # One response, one destination, two events -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n i j : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {s : Fin 2} {w : Key} {z : Member}
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

/-- The response is the same at all four destinations, including
on cuts that retain only some issuers of a multicast. -/
def offered (i value : Nat) : Prop :=
  ownAt runs (S 0) (begin v u 0 i+26) 0 0 = some (.issue (.tryCancel value))

theorem unambiguous {p p' : Nat} (a : offered v u i p) (b : offered v u i p') : p = p' := by
  cases Option.some.inj (a.symm.trans b)
  rfl

structure Packet (r : Fin 4) (s : Fin 2) (n : Nat) (payload signal : E) : Prop where
  bytes : deposits v u r (turn s n) payload
  ready : notify v u r (turn s n) signal
  issued : ∃ f raw b, offered v u (turn s n) raw ∧
    v.name f = .own (S 0) (begin v u 0 (turn s n)+26) 0 r ∧
    G.ev f = .own (S 0) (S 0,begin v u 0 (turn s n)+26) 0 (.issue (.tryCancel raw)) ∧
    G.ev payload = .unit f ⟨dataBytes ℓ u r (turn s n),.write .weak raw⟩ ∧
    G.ev signal = .unit f (.signal (location ℓ u (.full r,s)) (.mb 0 (-16)) b)

theorem packet (enabled : turn s n ≤ (B (manager 0)).last)
    (pos : v.name f = .own (S 0) (begin v u 0 (turn s n)+26) 0 r) :
    ∃ e q, Packet v u r s n e q := by
  have live := v.index.record (e := f) (t := S 0) (i := begin v u 0 (turn s n)+26)
    (by rw [pos]; rfl)
  have row := List.getElem?_eq_getElem live
  obtain ⟨raw,a,b,c,d,shape⟩ := reply_row v u enabled row
  rw [shape] at row
  have msg := delivered_at (ℓ := ℓ) (d := (S 0).1) (y := payload (turn s n))
    (z := Scheduler.word 208 (turn s n)) (raw := raw) (a := a) (b := b) (c := c) (e := d) r
  obtain ⟨w,dst⟩ := msg.2
  obtain ⟨e,he⟩ := v.units (j := 0) pos row (by rw [dst]; rfl)
  obtain ⟨q,hq⟩ := v.units (j := 1) pos row (by rw [dst]; rfl)
  have data : deposits v u r (turn s n) e := ⟨enabled,he⟩
  have signal : notify v u r (turn s n) q := ⟨enabled,hq⟩
  obtain ⟨g,x,hg,issue,out⟩ := data_event v u data
  obtain ⟨p,y,w',hp,again,done⟩ := reply_event v u signal
  obtain rfl := v.index.inj (hg.trans pos.symm)
  obtain rfl := v.index.inj (hp.trans pos.symm)
  have ev := v.index.own pos row msg.1
  cases issue.symm.trans ev
  exact ⟨e,q,data,signal,_,_,w',by rw [offered,ownAt,row]; rfl,pos,issue,out,done⟩

theorem packet_of_notify (p : notify v u r (turn s n) q) :
    ∃ e, Packet v u r s n e q := by
  obtain ⟨_,_,_,pos,_⟩ := reply_event v u p
  obtain ⟨e,x,b⟩ := packet v u (r := r) p.1 pos
  obtain rfl := v.index.inj (b.ready.2.trans p.2.symm)
  exact ⟨_,b⟩

theorem packet_of_deposit (p : deposits v u r (turn s n) e) :
    ∃ q, Packet v u r s n e q := by
  obtain ⟨_,_,pos,_⟩ := data_event v u p
  obtain ⟨x,q,b⟩ := packet v u (r := r) p.1 pos
  obtain rfl := v.index.inj (b.bytes.2.trans p.2.symm)
  exact ⟨_,b⟩

end Lachesis.Gemm.CLC
