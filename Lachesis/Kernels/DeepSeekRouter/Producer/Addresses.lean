import Kernels.DeepSeekRouter.Producer.Entry
import Kernels.DeepSeekRouter.Buffer
import Proofs.Kit.Flow.Arith

/-! # The per-thread depot and the three arrays of shared words

The index of a sigmoid lookup can reach 287. The last 32 words overlap
the first 32 biased scores in the front end's layout. The guard on a
group-member lookup always tests for a real group. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}

def shared (d : KDecoded) (i : Nat) : Var :=
  ((d.V.vars.filter (·.space == .shared))[i]?).getD default

def sharedWord (t : S.Thread) (k : Nat) : List Location :=
  let (i,j) := if k < 256 then (0,k) else if k < 512 then (1,k-256) else (2,k-512)
  (List.range 4).map fun b =>
    (some t.1.val,.byte (shared S.launches[t.1].d i).name (some (row t,none)) (4*j+b))

def Layout (d : KDecoded) : Prop :=
  d.ext = none ∧
  (d.V.vars.filter (·.space == .local)) =
    [⟨(depot d).name,.local,524288,32,16,[]⟩] ∧
  (d.V.vars.filter (·.space == .shared)) =
    [⟨(shared d 0).name,.shared,1024,1024,128,[]⟩,
     ⟨(shared d 1).name,.shared,2048,1024,128,[]⟩,
     ⟨(shared d 2).name,.shared,3072,32,128,[]⟩] ∧
  [(shared d 0).name,(shared d 1).name,(shared d 2).name].Nodup

theorem layout (H : History g S a b) (ht : t.1.val = 0) :
    Layout S.launches[t.1].d := by
  rw [first H ht,kernel H]
  cases g <;> exact ⟨rfl,rfl,rfl,by decide⟩

private theorem four {env : Env Reg Location} {w : Win} {n : Nat} {f : Nat → Location}
    (h : ∀ b < 4, ∀ al, al = 1 ∨ (al = 4 ∧ b = 0) → env.locate w al (n+b) = some (f b)) :
    env.bytes w 4 4 n = some ((List.range 4).map f) := by
  have h0 := h 0 (by decide) 4 (.inr ⟨rfl,rfl⟩)
  have hb : ∀ b ∈ List.range 4, env.locate w 1 (n+b) = some (f b) :=
    fun b hb => h b (List.mem_range.1 hb) _ (.inl rfl)
  rw [Nat.add_zero] at h0
  simp [Env.bytes,h0,mapM_some hb]

theorem local_bytes (H : History g S a b) (ht : t.1.val = 0) {p} (hp : p < 8) :
    (S.prog.env t).bytes (.sp .local) 4 4 (524288+4*p) = some (localWord (S := S) t p) := by
  have h := layout H ht
  apply four
  intro j hj al ha
  rw [History.locate]
  change ((S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).locate (row t) (tid t) .local al
      (524288+4*p+j)).map _ = _
  rw [KDecoded.vars_none h.1,Vars.locate,h.2.1]
  rcases ha with rfl | ⟨rfl,rfl⟩
  all_goals
    simp only [List.findSome?_cons,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.mod_one,and_true]
    split_ifs <;> simp [row,tid] <;> omega

set_option maxHeartbeats 1000000 in
theorem shared_bytes (H : History g S a b) (ht : t.1.val = 0) {p} (hp : p < 520) :
    (S.prog.env t).bytes (.sp .shared) 4 4 (1024+4*p) = some (sharedWord (S := S) t p) := by
  have h := layout H ht
  have locate (j : Nat) (hj : j < 4) (al : Nat) :
      (S.prog.env t).locate (.sp .shared) al (1024+4*p+j) =
      (S.launches[t.1].d.V.locate (row t) (tid t) .shared al (1024+4*p+j)).map
        (fun l => (some t.1.val,l)) := by
    have hw : 1024+4*p+j < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
    have rank : S.launches[t.1].ℓ.clusters.rank (row t) = 0 := by
      change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ _ = 0
      rw [(shape H ht).2.1]
      exact Clusters.rank_one _ _
    rw [History.locate]
    change ((S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).locateIn S.launches[t.1].ℓ.clusters
        (row t) (tid t) (.sp .shared) al (1024+4*p+j)).map _ = _
    simp only [Vars.locateIn,rank,Nat.div_eq_of_lt hw,Nat.mod_eq_of_lt hw,↓reduceIte,
      KDecoded.vars_none h.1]
  unfold sharedWord
  split_ifs <;> apply four <;> intro j hj al ha
  all_goals
    rw [locate j hj,Vars.locate,h.2.2.1]
    rcases ha with rfl | ⟨rfl,rfl⟩
  all_goals
    simp only [List.findSome?_cons,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.mod_one,and_true]
    split_ifs <;> simp <;> omega

theorem disp_zero {w x : Nat} (hx : x < 2^w) : ofInt w ((x : Int)+0) = x := by
  rw [Int.add_zero,ofInt_nat hx]

theorem shared_address {base p : Nat} (hp : base+p < 520) :
    ofInt 32 ((AluOp.apply (.add 32)
      [1024+4*base,AluOp.apply (.shl 32) [p,2]] : Nat) + (0 : Int)) =
      1024 + 4 * (base+p) := by
  rw [a_add,a_shl (P:=4) rfl,disp_zero (Nat.mod_lt _ (Nat.two_pow_pos _))]
  omega

theorem pointer_ne (H : History g S a b) (x : Arr) :
    AluOp.apply (.setp .eq 64 true) [x.addr a.ℓ,0] = 0 := by
  have hl : x.addr a.ℓ < 2^64 := Nat.mod_lt _ (by decide : 0 < 256^8)
  have hn := (H.contract.arrays x).1
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

end Lachesis.Router.Producer
