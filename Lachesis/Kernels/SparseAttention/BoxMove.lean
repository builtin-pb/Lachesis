import Kernels.SparseAttention.BoxGather

/-!
# Partition of a load into copied and zero-filled bytes

Extends step_cpTile_some to a list of boxes. The complete-tx credit is
computed before the partition. Both parts write their own bytes in order.
-/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {dw : Win}

theorem partition (H : Setup k d) (hw : dw = .sp .shared ∨ dw = .cluster)
    {P : Nat × Nat × Nat → Bool} {A B : Nat × Nat × Nat → Nat} {js : List (Nat × Nat × Nat)}
    (hg : ∀ j ∈ js, P j = true →
      (env k d t).locate (.sp .global) 1 (A j) = some (hostAt k (A j)))
    (hs : ∀ j ∈ js, B j < smBytes) :
    let ps := pairs js P A B
    (ps.filterMap (·.1)).mapM ((env k d t).locate (.sp .global) 1) =
        some ((js.filter P).map fun j => hostAt k (A j)) ∧
    (ps.filter (·.1.isSome)).mapM (fun p => (env k d t).locate dw 1 p.2) =
        some ((js.filter P).map fun j => sm t.1 (B j)) ∧
    (ps.filter (·.1.isNone)).mapM (fun p => (env k d t).locate dw 1 p.2) =
        some ((js.filter fun j => !P j).map fun j => sm t.1 (B j)) := by
  dsimp only [pairs]
  induction js with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons j js ih =>
    obtain ⟨hi,hc,hf⟩ := ih (fun i h => hg i (.tail _ h)) (fun i h => hs i (.tail _ h))
    have hd := H.own t hw (hs j (.head _)) (Nat.mod_one _) (Nat.mod_one _)
    simp only [List.filterMap_map,Function.comp_apply] at hi
    cases h : P j with
    | false => simp [h,hi,hc,hf,hd,List.mapM_cons]
    | true => simp [h,hi,hc,hf,hd,hg j (.head _) h,List.mapM_cons]

theorem load {st : TState Nat} {dst src mbarg : Src Nat} {bs : List (List (Src Nat))}
    {off o p : Nat} {m : Tmap} {cs : List (List Int)} {ps : List (Option Nat × Nat)}
    {ls ld lf : List Loc}
    (H : Setup k d) (win : dw = .sp .shared ∨ dw = .cluster)
    (hd : st.val (env k d t) dst = some (adr off))
    (ha : st.val (env k d t) src = some p)
    (hb : st.val (env k d t) mbarg = some (adr o))
    (hr : ∀ x ∈ bs.flatten, (st.val (env k d t) x).isSome)
    (hc : (bs.mapM (·.mapM fun x => (st.val (env k d t) x).map (toInt 32))) = some cs)
    (hm : (env k d t).tmap p = some m)
    (hv : ((env k d t).locate (.sp .global) m.align m.base).isSome)
    (hi : m.im2col = none)
    (hg : cs.length = 1 ∨ m.axes.tail.all (·.box = 1))
    (ho : off < smBytes ∧ off % 128 = 0)
    (hmb : o+8 ≤ smBytes ∧ o % 8 = 0)
    (hps : m.rows cs (adr off) = some ps)
    (hls : (ps.filterMap (·.1)).mapM ((env k d t).locate (.sp .global) 1) = some ls)
    (hld : (ps.filter (·.1.isSome)).mapM (fun q => (env k d t).locate dw 1 q.2) = some ld)
    (hlf : (ps.filter (·.1.isNone)).mapM (fun q => (env k d t).locate dw 1 q.2) = some lf)
    (w : Told) (v : Pick) :
    Instr.step (env k d t) st w v (.cpBulk dw (.sp .global) dst src (.tile bs) (some mbarg) none false) =
      some (tileRec ls ld (mb t.1 o) lf ps.length (w.unit 0 1) (w.unit 0 2),st.adv) := by
  have read : bs.flatten.mapM (st.val (env k d t)) = some (bs.flatten.map (st.num (env k d t))) :=
    mapM_all fun x hx => TState.val_of_isSome (hr x hx)
  have hd' := H.own t win ho.1 ho.2 (by decide)
  have hb' : (env k d t).bytes dw 8 8 (adr o) = some (mb t.1 o) :=
    H.bytesOwn t win hmb.1 (by decide) hmb.2 (by decide)
  have rh := rank H t ho.1
  have rb := rank H t (show o < smBytes by omega)
  simp at hg
  simp [Instr.step,Env.copies,Env.dests,List.partition_eq_filter_filter,
    filterMap_filter_isSome,not_comp_isSome,hd,ha,hb,read,hc,hm,hv,hi,hg,hd',hb',rh,rb,
    hps,hls,hld,hlf,tileRec,route]

end Lachesis.SparseAttention.Box
