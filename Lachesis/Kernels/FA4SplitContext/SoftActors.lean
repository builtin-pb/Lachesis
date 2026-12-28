import Kernels.FA4SplitContext.SoftVerified
import Kernels.FA4SplitContext.FMailGraph

/-! # Recover the producer of an aligned shared barrier access -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {e : H.E} {x j off : Nat}
  {l : Location}

theorem relevant_map {σ τ : Type} {w} (f : σ → τ) (op : Op σ w) :
    relevant (op.mapR f) = relevant op := by
  cases op <;> try rfl
  case read s v u => cases u <;> rfl

private theorem same_word {y o : Nat} (ho : o%8=0) (al : off%8=0)
    (left : l ∈ shared y o 8) (right : l ∈ shared x off 8) : y=x ∧ o=off := by
  obtain ⟨i,hi,rfl⟩ := W15.shared_byte left
  obtain ⟨j,hj,eq⟩ := W15.shared_byte right
  simp at eq
  exact ⟨eq.1,by omega⟩

def Emission (H : History c S p f a) (x o : Nat) (e : H.E) :=
  apart o ∧ ∃ t : S.Thread, ∃ j i n tx v kind, t.1.val=1 ∧ t.2.1.val=x ∧
    H.X.ev e = .unit i (.signal (shared x o 8) (.mb n tx) v) ∧
    H.X.ev i = .own t (t,j) 0 (.issue kind) ∧
    (kind=.bulkMb ∨ kind=.commit ∧ Fenced H t j)

theorem access (F : Frame H) (al : off%8=0) (small : off+8 ≤ 272)
    (ni : ¬ H.X.IsInit e) (use : H.X.Writes e ∨ H.X.obj e ∨ H.X.blocks e)
    (mem : l ∈ shared x off 8) (hit : H.X.In e l) :
    (∃ t : S.Thread, ∃ i k pc op, t.1.val=1 ∧ t.2.1.val=x ∧
      (correction pc → t.2.2.val/128=2) ∧
      Soft.Link.Stage H t i k (shared x off 8) op e ∧ Actor pc k off op) ∨
    Emission H x off e := by
  obtain ⟨j,hj,rfl⟩ := W15.shared_byte mem
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (off+j)) := inferInstance
  have bad : ¬ Outside keep (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (off+j)) := by
    intro h
    refine h x (off+j) ?_ rfl
    apply Bool.eq_false_iff.mpr
    intro yes
    have := Nat.ble_eq.mp (show Nat.ble 1296 (1024+(off+j)) from yes)
    omega
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner he hit)).symm
    obtain ⟨i,h,rfl,own⟩ := H.own he
    obtain ⟨r,hr,he'⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Writes,obj,blocks,acc?,he] at use ⊢
    rw [In,fp_own he] at hit
    have raw := lone.mem.mp hit
    simp only [Writes,obj,blocks,acc?,he,Option.any_some] at use
    have rel : relevant b.op := by
      rw [← relevant_map (Empty.elim : Empty → H.E)]
      simpa only [relevant,Bool.or_eq_true,or_assoc] using use
    obtain ⟨pc,ok,corr,_⟩ := verified F ht he hr
    rcases ok.own _ _ hs b (List.mem_of_getElem? hj) rel with out|⟨o,ho,fp,act,rfl⟩
    · exact (bad (out _ raw)).elim
    change _ ∈ b.fp at raw
    rw [fp] at raw
    obtain ⟨rfl,rfl⟩ := same_word ho al raw mem
    obtain ⟨_,op⟩ := b
    cases fp
    exact .inl ⟨_,_,_,_,_,ht,rfl,corr,⟨he,by rw [hr]; exact hs⟩,act⟩
  | unit i b =>
    obtain ⟨name,inj,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit he,hb.1] at hit
    have raw := lone.mem.mp hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have member := List.mem_of_getElem? hj
    have at_ := List.mem_of_getElem? hs
    have ht : u.1.val = 1 := by
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨y,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨st,at_,member⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      exact Option.some.inj (Prod.mk.inj eq).1
    obtain ⟨w,n',_,z,_,_,issue⟩ := H.issuer he
    obtain ⟨n'',m,eq,em,own⟩ := Prog.own_name hn issue
    have idx := (Prod.mk.inj eq).2
    subst n''
    cases em.symm.trans hi'
    have rel : relevant b.op := by
      simpa only [Writes,obj,blocks,acc?,he,Option.any_some,relevant,Bool.or_eq_true,or_assoc] using use
    rw [← relevant_map name,hb.2,relevant_map] at rel
    obtain ⟨pc,ok,_,fence⟩ := verified F ht issue hr
    rcases ok.unit st at_ y member rel with out|⟨o,m,tx,v,ho,away,⟨head,tail,eq,first⟩,rfl⟩
    · exact (bad (out _ raw)).elim
    obtain ⟨rfl,rfl⟩ := same_word ho al raw mem
    obtain ⟨ls,op⟩ := b
    obtain ⟨rfl,op'⟩ := hb
    cases op <;> simp [Op.mapR,Access.signal] at op'
    rcases op' with ⟨rfl,rfl,rfl,rfl⟩
    rw [ownAt,hr,Option.bind_some,eq] at own
    rcases first z (List.mem_of_getElem? own) with rfl|⟨rfl,zone⟩
    · exact .inr ⟨away,u,_,_,_,_,_,_,ht,rfl,he,issue,.inl rfl⟩
    exact .inr ⟨away,u,_,_,_,_,_,_,ht,rfl,he,issue,.inr ⟨rfl,fence zone⟩⟩

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.access
