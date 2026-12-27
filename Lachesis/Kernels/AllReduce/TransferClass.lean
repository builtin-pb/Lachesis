import Kernels.AllReduce.TransferLocate
import Kernels.AllReduce.TransferCopy
import Kernels.AllReduce.TransferDone

/-! # Classify every transfer, including both accesses of a copy -/

namespace Lachesis.AllReduce.History.Transfers
open Front Exec Control.NormTransfers
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}

inductive Classified (T : Transfers B) (e : H.E) : Prop
  | tensorRead {j r x o n} : H.TensorRead j r x o n e → Classified T e
  | tensorStore {j r x i} : T.Store j r x i e → Classified T e
  | sum {t d} : T.Sum t d e → Classified T e
  | load {t g d} : T.Load t g d e → Classified T e
  | copy {t g i f} : T.Copy t g i f e → Classified T e

variable {t : S.Thread} (T : Transfers B) {g d : ℕ} {x : Arr} {e : H.E}

private theorem classify_shard (hp : t.1.val%16 < 8)
    (src : H.Source e t (Buffers.atShard (S:=S) C t) ((A.path t).recd (Buffers.atShard (S:=S) C t))) :
    T.Classified e := by
  rw [(B.shard_at hp).2] at src
  obtain ⟨k,d,a,h,ev⟩ := src.own_component rfl
  obtain ⟨s,hs,hd⟩ := Option.bind_eq_some_iff.mp h
  cases k <;> simp [readVec] at hs
  subst s
  have lt : d < 4 := (List.getElem?_eq_some_iff.mp hd).1
  have eq : a = ⟨heapBytes t.1.val 9
      (14336*Buffers.row (S:=S) C t + 16*Buffers.lane (S:=S) C t + 4*d) 4,
      .read .weak .ret ((B.plan t hp).v.told.own d)⟩ := by
    apply Ev.acc.inj
    apply Option.some.inj
    rw [← hd]
    interval_cases d <;> rfl
  subst a
  exact .tensorRead (Buffers.shard_tensor (A:=A) hp lt ev)

private theorem classify_store (hn : 8 ≤ t.1.val%16) (hw : x.Written)
    (src : H.Source e t ((T.norm t hn).storeAt x) ((A.path t).recd ((T.norm t hn).storeAt x))) :
    T.Classified e := by
  let N := T.norm t hn
  obtain ⟨k,d,a,h,ev⟩ := src.own_component (by rw [N.store_record hw]; rfl)
  obtain ⟨rfl,hd⟩ := N.store_index hw h
  obtain rfl := Ev.acc.inj (Option.some.inj (h.symm.trans (N.store_at hw hd)))
  exact .tensorStore (T.store_at (j:=t.1.val/16) (r:=t.1.val%8) (by omega)
    (by unfold AllReduce.norm; omega) hn hw hd ev)

private theorem classify_load (hn : 8 ≤ t.1.val%16) (hg : g < 3)
    (src : H.Source e t ((T.norm t hn).loadAt g) ((A.path t).recd ((T.norm t hn).loadAt g))) :
    T.Classified e := by
  let N := T.norm t hn
  obtain ⟨k,d,a,h,ev⟩ := src.own_component (by rw [N.load_record hg]; rfl)
  obtain ⟨rfl,hd⟩ := N.load_index hg h
  obtain rfl := Ev.acc.inj (Option.some.inj (h.symm.trans (N.load_at hg hd)))
  exact .load ⟨hg,hd,hn,ev⟩

private theorem classify_sum (hn : 8 ≤ t.1.val%16)
    (src : H.Source e t (T.norm t hn).saveAt ((A.path t).recd (T.norm t hn).saveAt)) :
    T.Classified e := by
  let N := T.norm t hn
  obtain ⟨k,d,a,h,ev⟩ := src.own_component (by rw [N.sum_record]; rfl)
  obtain ⟨rfl,hd⟩ := N.sum_index h
  obtain rfl := Ev.acc.inj (Option.some.inj (h.symm.trans (N.sum_at hd)))
  exact .sum ⟨hd,hn,ev⟩

private theorem classify_copy (hn : 8 ≤ t.1.val%16) (hg : g=1 ∨ g=2)
    (hi : issueAt t g < (A.path t).cut)
    (src : H.Source e t (issueAt t g) ((A.path t).recd (issueAt t g))) :
    T.Classified e := by
  rw [(T.norm t hn).copy_record hg] at src
  rcases src with ⟨k,stage,a,hk,ha,_⟩ | ⟨_,_,_,_,u,hu,_,ev,hy,_⟩
  · cases k <;> simp [Norm.copied] at hk
    subst stage
    simp at ha
  cases u <;> simp [Norm.copied] at hu
  obtain ⟨i,f,a,copy,only⟩ := T.issued hn hg hi
  rcases only (hy _ rfl) ev with rfl|rfl
  · exact .tensorRead (T.origin_read copy)
  · exact .copy copy

theorem partition (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e) :
    T.Classified e ∨ H.Routine e ∧ ∀ l, H.X.In e l → H.Exterior e l := by
  obtain ⟨t,i,hi,live,src⟩ := A.source hop no
  rcases Nat.lt_or_ge (t.1.val%16) 8 with hp|hn
  · by_cases site : i = Buffers.atShard (S:=S) C t
    · subst i; exact .inl (T.classify_shard hp src)
    have off := B.apart hp live site
    exact .inr ⟨src.operation off,fun _ => src.exterior off⟩
  by_cases sites : normTransfer t.1.val (A.grid t) (T.norm t hn).saveAt i
  case neg =>
    have off := T.other t hn i hi sites
    exact .inr ⟨src.operation off,fun _ => src.exterior off⟩
  left
  rcases sites with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T.classify_copy hn (.inl rfl) hi src
  · exact T.classify_copy hn (.inr rfl) hi src
  · exact T.classify_sum hn src
  · exact T.classify_load hn (g:=0) (by decide) src
  · exact T.classify_load hn (g:=1) (by decide) src
  · exact T.classify_store hn (x:=.prenormed) (.inr rfl) src
  · exact T.classify_load hn (g:=2) (by decide) src
  · exact T.classify_store hn (x:=.output) (.inl rfl) src

theorem classify {l} (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e)
    (hl : TransferByte l) (he : H.X.In e l) : T.Classified e :=
  (T.partition hop no).resolve_right fun tag => (tag.2 l he).excludes hl

end Lachesis.AllReduce.History.Transfers
