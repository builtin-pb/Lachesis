import Kernels.SparseAttention.SoftPositions
import Proofs.Kit.Events

/-! # The two handoffs to a PV product
Rescaled accumulators use Tensor Memory stores. Each pair of rounded
probabilities uses an ordinary four-byte write to shared memory.
-/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {t : Thread k} {pc m off u e a : Nat} {p : Nat → Nat} {xs : List Tree.Item} {pos : Nat → Nat}

namespace Scale

private theorem unpack_words (p : Nat → Nat) (js : List Nat) :
    (js.map (word p)).flatMap (tcUnpack false) = js.map (word p) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    change (word p j % 2^32)::js.map (word p) = _
    rw [Nat.mod_eq_of_lt (show word p j < 2^32 from Nat.mod_lt _ (by decide))]

theorem written (exe : (k.prog d).Executes runs X)
    (site : Soft.Site xs off m (Tree.tcStore t pc a (cells t u)
      ((List.range 32).map (word p)) .done))
    (atRun : Tree.Positions (runs t) xs pos)
    (strip : (128*(e/256)+e%128)/32 = u) :
    ∃ wr issue, X.ev issue = .own t (t,pos off) 0 (.issue .tcSt) ∧
      X.ev wr = .unit issue ⟨[.cell t.1 t.2 (128*(e/256)+e%128)],.write .weak (word p (e%32))⟩ := by
  obtain ⟨x,hx,obs,_⟩ := site
  have hr := atRun.hit hx
  simp only [Tree.tcStore] at obs
  have effect := obs.effect
  simp only [Tree.transfer,unpack_words] at effect
  have head : ownAt runs t (pos off) 0 0 = some (.issue .tcSt) := by
    simp only [ownAt,hr,Option.bind_some,effect]
    rfl
  have access : (x.recd.unit[0]?).bind (·[e%32]?) =
      some ⟨[Loc.cell t.1 t.2 (128*(e/256)+e%128)],.write .weak (word p (e%32))⟩ := by
    rw [effect]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map]
    have cellsAt : (cells t u)[e%32]? = some (.cell t.1 t.2 (128*(e/256)+e%128)) := by
      rw [cells,List.getElem?_map,List.getElem?_range (by omega : e%32 < 32),Option.map_some]
      congr 2; omega
    have wordsAt : ((List.range 32).map (word p))[e%32]? = some (word p (e%32)) := by
      rw [List.getElem?_map,List.getElem?_range (by omega : e%32 < 32)]; rfl
    rw [(List.getElem?_zip_eq_some (z := (Loc.cell t.1 t.2 (128*(e/256)+e%128),word p (e%32)))).mpr ⟨cellsAt,wordsAt⟩]
    rfl
  obtain ⟨wr,issue,⟨fp,op⟩,wrEv,issueEv,_,eq⟩ := exe.unit_event hr access head
  obtain ⟨fpEq,opEq⟩ := Access.mk.inj eq
  dsimp only at fpEq opEq
  subst fp
  cases op <;> cases opEq
  exact ⟨wr,issue,issueEv,wrEv⟩

end Scale

namespace Soft

theorem published (exe : (k.prog d).Executes runs X) (_he : e < 32)
    (site : Site xs off m (Tree.store 4
      ((List.range 4).map fun u => smBytesAt t.1 (prob t (e/8)+u*4) 4)
      ((List.range 4).map fun u => p (4*(e/8)+u)) .done))
    (atRun : Tree.Positions (runs t) xs pos) :
    ∃ wr, X.ev wr = .own t (t,pos off) 0
      (.acc ⟨smBytesAt t.1 (prob t (e/8)+(e%8/2)*4) 4,.write .weak (p (e/2)%2^32)⟩) := by
  obtain ⟨x,hx,obs,_⟩ := site
  have hr := atRun.hit hx
  simp only [Tree.store,Tree.record] at obs
  have h := obs.effect
  have hu : e%8/2 < 4 := by omega
  refine exe.own_event (j := e%8/2) ?_
  dsimp only at h
  simp only [ownAt,hr,h,Option.bind_some,List.getElem?_cons_zero,List.getElem?_map]
  have hz : (((List.range 4).map fun u => smBytesAt t.1 (prob t (e/8)+u*4) 4).zip
      ((List.range 4).map fun u => p (4*(e/8)+u)))[e%8/2]? =
      some (smBytesAt t.1 (prob t (e/8)+(e%8/2)*4) 4,p (e/2)) := by
    rw [List.getElem?_zip_eq_some,List.getElem?_map,List.getElem?_map,List.getElem?_range hu]
    simp only [Option.map_some,show 4*(e/8)+e%8/2 = e/2 by omega,and_self]
  rw [hz]
  rfl

theorem prob_byte {y : Nat} (t : Thread k) (_he : e < 32) (hy : y < 2) :
    (smBytesAt t.1 (prob t (e/8)+(e%8/2)*4) 4)[2*(e%2)+y]? =
      some (sm t.1 (Layout.p (t.2.val%64) (32*(wp t/2)+e) y)) := by
  rw [smBytesAt,List.getElem?_map,List.getElem?_range (by omega : 2*(e%2)+y < 4),Option.map_some]
  apply congrArg some
  apply congrArg (sm t.1)
  unfold prob Layout.p; omega

theorem prob_part {y : Nat} (p : Nat → Nat) (e : Nat) (hy : y < 2) :
    (Val.num (p (e/2)%2^32)).part 8 (2*(e%2)+y) =
      (Val.num (rounded p e)).part 8 y := by
  simp only [Val.part,rounded,bits]
  rcases Nat.mod_two_eq_zero_or_one e with h|h <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl|rfl <;> rw [h] <;> congr 1 <;> omega

end Soft
end Lachesis.SparseAttention
