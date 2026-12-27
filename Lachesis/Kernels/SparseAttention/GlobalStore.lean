import Kernels.SparseAttention.GlobalTile
import Kernels.SparseAttention.Input
import Kernels.SparseAttention.GlobalTrack
import Kernels.SparseAttention.ShieldGlobal

/-! # Confinement of all six output stores

This includes a record with a failure caused by an unset source
register. Filling missing registers keeps each known address operand. -/

namespace Lachesis.SparseAttention.Outward
open Front Flow Shield

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {p x y : Nat} {u : Told} {v : Pick}

def Target (k : KLaunch) (l : Loc) : Prop :=
  ∃ b ∈ [Arr.out,.mx,.lse], ∃ i < b.size k, k.allocLoc 1 (b.addr k+i) = some l

inductive Shape (k : KLaunch) : Rec → Prop
  | scalar {fp : List Loc} {n : Nat} (dest : ∀ l ∈ fp, Target k l) :
    Shape k ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩
  | tensor {ls ld : List Loc} {v : Val} (dest : ∀ l ∈ ld, Target k l) :
    Shape k (storeRec ls ld v)

def Confined (k : KLaunch) (r : Rec) : Prop :=
  Internal r ∨ ∃ r', Shape k r' ∧ (r = r' ∨ r = r'.fail)

private theorem stats (h : Setup k d) {b : Arr} (hb : b ∈ [Arr.out,.mx,.lse])
    (size : b.size k = SparseAttention.rows k*256) (align : 4 ∣ b.addr k)
    (ha : Indexed k (fun j => b.addr k + 4*j) (s.regs x))
    (hs : Instr.step (env k d t) s u v
      (.st .weak (.sp .global) 4 (.disp x 64 0) [.reg y]) = some (r,z)) : Shape k r := by
  obtain ⟨j,hj,hv⟩ := ha
  have area := h.area b
  have va : s.val (env k d t) (.disp x 64 0) = some (b.addr k + 4*j) := by
    simp only [TState.val,hv]
    change some (ofInt 64 ((↑(b.addr k + 4*j) : Int) + 0)) = _
    rw [add_zero]
    rw [ofInt_nat (by omega)]
  have he := h.words t (a := b.addr k+4*j) (w := 4) (n := 1) b
    (by omega) (by omega) (by decide) (by omega)
  obtain ⟨hr,_⟩ := Instr.step_st hs (ls := wordsAt k (b.addr k + 4*j) 4 1) (by
    rw [TState.num_of_val va]; exact he)
  rw [hr]
  let fp := (List.range 4).map fun i => Box.hostAt k (b.addr k + 4*j + i)
  refine Shape.scalar (fp := fp) (n := s.num (env k d t) (.reg y) % 2^(8*4)) ?_
  intro l hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hi
  refine ⟨b,hb,4*j+i,by omega,?_⟩
  rw [← Nat.add_assoc]
  exact Box.buffer h (h.host.buffers b) (by omega)

private theorem tile (h : Setup k d) {src : Src Reg} {cs : List (Src Reg)}
    (ha : s.regs 90 = some (place 896))
    (hs : Instr.step (env k d t) s u v
      (.cpBulk (.sp .global) (.sp .shared) (.reg 90) src (.tile [cs]) none none false) =
      some (r,z)) : Shape k r := by
  have map : (env k d t).tmap (s.num (env k d t) (.reg 90)) = some (Box.entry k 2).2 := by
    rw [TState.num_of_val (show s.val (env k d t) (.reg 90) = some (place 896) from ha)]
    exact Box.lookup h t 2
  obtain ⟨m,ps,ls,ld,w,ht,hp,_,hd,rfl,_⟩ := step_cpTileStore (by rw [map]; rfl) hs
  cases Option.some.inj (ht.symm.trans map)
  refine Shape.tensor (ls := ls) (ld := ld) (v := w) ?_
  intro l hl
  obtain ⟨x,hx,he⟩ := mapM_mem hd l hl
  obtain ⟨lo,hi⟩ := output_tile h hp hx
  refine ⟨.out,by simp,x - Arr.out.addr k,by omega,?_⟩
  rw [Nat.add_sub_of_le lo]
  rwa [h.global] at he

private theorem designated (h : Setup k d) {inst : Instr Reg}
    (hl : line s.pc = (none,inst)) (hn : Next (env k d t) s r z)
    (ok : ∀ {s' : State} {r : Rec} {z : State} {u : Told} {v : Pick},
      (∀ a n, s.regs a = some n → s'.regs a = some n) →
      Instr.step (env k d t) s' u v inst = some (r,z) → Shape k r) :
    Confined k r := by
  have hc : (env k d t).code[s.pc]? = some (none,inst) := by
    rw [h.code t (Nat.ble_eq_true_of_le (next_goes h hn).1),hl]
  have good {s' : State} {r : Rec} {z : State} (he : s'.pc = s.pc)
      (hf : ∀ a n, s.regs a = some n → s'.regs a = some n)
      (hv : Lachesis.Valid (env k d t) s' r z) : Shape k r := by
    obtain ⟨u,v,key⟩ := took (show (env k d t).code[s'.pc]? = some (none,inst)
      by rw [he]; exact hc) rfl hv
    exact ok hf key
  rcases hn with hn | hn
  · exact .inr ⟨_,good rfl (fun _ _ h => h) hn,.inl rfl⟩
  cases hn with
  | error => exact .inl Internal.nil.fail
  | @unset _ _ r b full _ _ _ fill does _ =>
    exact .inr ⟨_,good (s' := {s with regs := full}) (z := b) rfl fill does,.inr rfl⟩

private theorem at_tile (h : Setup k d) (hn : Next (env k d t) s r z) (bound : Bound t s)
    {a b c : Nat} (hp : s.pc = p)
    (hl : line p = (none,.cpBulk (.sp .global) (.sp .shared) (.reg 90)
      (.disp a 32 0) (.tile [[.reg b,.reg c,.reg 85]]) none none false))
    (ha : valAt p 0 false 0 (slotOf s.regs 0) 90 = some (place 896)) : Confined k r := by
  subst p
  refine designated h hl hn ?_
  intro s' r z u v hf hs
  exact tile h (hf _ _ (bound.known.valAt (key := 0) (lane := false) ha)) hs

set_option maxHeartbeats 800000 in
theorem stores_ok (h : Setup k d) (hn : Next (env k d t) s r z)
    (bound : Bound t s) (track : Track t s) : Confined k r := by
  by_cases hp : s.pc ∈ stores
  swap
  · exact .inl (Shield.internal h hn hp)
  simp only [stores,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp|hp|hp|hp
  · have hl : line s.pc = (none,.st .weak (.sp .global) 4 (.disp 1532 64 0) [.reg 1528]) :=
      by rw [hp]; rfl
    refine designated h hl hn ?_
    intro s' r z u v hf hs
    obtain ⟨j,hj,ha⟩ := track.maxStore (by omega) (by omega)
    exact stats h (b := .mx) (by simp) rfl (h.host.aligned .mx) ⟨j,hj,hf _ _ ha⟩ hs
  · have hl : line s.pc = (none,.st .weak (.sp .global) 4 (.disp 1535 64 0) [.reg 1537]) :=
      by rw [hp]; rfl
    refine designated h hl hn ?_
    intro s' r z u v hf hs
    obtain ⟨j,hj,ha⟩ := track.sumStore (by omega) (by omega)
    exact stats h (b := .lse) (by simp) rfl (h.host.aligned .lse) ⟨j,hj,hf _ _ ha⟩ hs
  · exact at_tile h hn bound (a := 1915) (b := 1922) (c := 1923) hp rfl rfl
  · exact at_tile h hn bound (a := 2126) (b := 2128) (c := 2129) hp rfl rfl
  · exact at_tile h hn bound (a := 2332) (b := 2334) (c := 2335) hp rfl rfl
  · exact at_tile h hn bound (a := 2474) (b := 2476) (c := 2477) hp rfl rfl

end Lachesis.SparseAttention.Outward
