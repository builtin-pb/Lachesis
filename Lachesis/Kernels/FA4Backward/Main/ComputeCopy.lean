import Kernels.FA4Backward.Main.ComputeFrame
import Kernels.FA4Backward.Main.Issuer

/-! # The shared-to-cluster transaction

The loader's copy theorem excludes this pair of windows. Here the
instruction has an extra guard. The mapped destination is outside the
sender's ordinary shared window even at the first byte. The completion
travels to the same rank as the data. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


def remote (t : S.Thread) (p : Nat) := Issuer.rank t * PTX.ctaSharedWindow + 1024 + p

def landing (t : S.Thread) := 181248 + 16384*(block t%2)

theorem room (t : S.Thread) : landing t + 16384 ≤ 231424 := by unfold landing; omega
theorem aligned (t : S.Thread) : landing t%16 = 0 := by unfold landing; omega
theorem other_lt (t : S.Thread) : Issuer.rank t < 2 := by unfold Issuer.rank; omega

open private locate_lift from Kernels.FA4Backward.Main.Shared in
theorem not_local (h : Active D t) {p : Nat} (hp : p < 231424) :
    (S.prog.env t).locate (.sp .shared) 1 (remote t p) = none := by
  have div : remote t p / PTX.ctaSharedWindow = Issuer.rank t := by
    unfold remote PTX.ctaSharedWindow; omega
  have rank : (job t).ℓ.clusters.rank (block t) = block t%2 := by
    rw [D.main t h.launch,D.main_rank]
  have different : Issuer.rank t ≠ block t%2 := by unfold Issuer.rank; omega
  rw [locate_lift]
  simp only [KLaunch.locate,Vars.locateIn,div,rank,ite_eq_right different,Option.map_none]

section
variable {R L : Type} [DecidableEq R] {env : Env R L} {s : TState R}

private theorem remote_step {dw sw : Win} {dst src k mb : Src R} {ls ld lm : List L} (told : Told) (pick : Pick)
    (hk : s.num env k % 2 ^ 32 % 16 = 0) (hw : env.locate (.sp .shared) 1 (s.num env dst) = none)
    (hls : env.bytes sw 16 (s.num env k % 2 ^ 32) (s.num env src) = some ls)
    (hld : env.bytes dw 16 (s.num env k % 2 ^ 32) (s.num env dst) = some ld)
    (hlm : env.bytes dw 8 8 (s.num env mb) = some lm) (hr : ∀ x ∈ [dst, src, k, mb], (s.val env x).isSome) :
    Instr.step env s told pick (.cpBulk dw sw dst src (.bytes k) (some mb) none false) =
      some (tileRec ls ld lm [] (s.num env k % 2 ^ 32) (told.unit 0 1) (told.unit 0 2), s.adv) := by
  have hg : sw = .sp .shared → dw = .cluster → env.locate (.sp .shared) 1 (s.num env dst) = none :=
    fun _ _ => hw
  simp [Env.bytes, Option.bind_eq_some_iff] at hls hld
  obtain ⟨hs, hls⟩ := hls
  obtain ⟨hd, hld⟩ := hld
  have hk' : s.num env k % 16 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (show 16 ∣ 2 ^ 32 by norm_num)]; exact hk
  simp [Instr.step, Env.dests, Env.copies, Option.or_none, copies_some, copies_none, Function.comp_def, hk', hs, hd,
    hls, hld, hlm, tileRec, TState.val_of_isSome (hr dst (by simp)), TState.val_of_isSome (hr src (by simp)),
    TState.val_of_isSome (hr k (by simp)), TState.val_of_isSome (hr mb (by simp))]
  rw [guard, ite_eq_left hg]; rfl


end

def copyRecord (t : S.Thread) (u : Told) :=
  tileRec (sharedBytes (block t) 132096 16384)
    (sharedBytes (Issuer.other t) (landing t) 16384)
    (sharedBytes (Issuer.other t) 344 8) [] 16384 (u.unit 0 1) (u.unit 0 2)

def copy (t : S.Thread) : Act := .localStep fun z => ∃ u, z = copyRecord t u

variable {dst src mb sz : Src Reg} {b : Regs} {pc : Nat} {K : State → Prop}

private theorem bulk_step (h : Active D t)
    {s : State}
    (hd : s.val (S.prog.env t) dst = some (remote t (landing t)))
    (hs : s.val (S.prog.env t) src = some (base t+132096))
    (hm : s.val (S.prog.env t) mb = some (peer t))
    (hk : s.val (S.prog.env t) sz = some 16384)
    (u : Told) (v : Pick) :
    Instr.step (S.prog.env t) s u v (.cpBulk .cluster (.sp .shared) dst src
      (.bytes sz) (some mb) none false) = some (copyRecord t u,s.adv) := by
  have dest := h.cluster_bytes (other_lt t) (room t) (by decide) (aligned t) rfl
  have val : ∀ a ∈ [dst,src,sz,mb], (s.val (S.prog.env t) a).isSome := by
    intro a ha'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
    rcases ha' with rfl|rfl|rfl|rfl
    · rw [hd]; rfl
    · rw [hs]; rfl
    · rw [hk]; rfl
    · rw [hm]; rfl
  have step := remote_step (dw:=.cluster) (sw:=.sp .shared)
    (dst:=dst) (src:=src) (k:=sz) (mb:=mb) (env:=S.prog.env t) (s:=s)
    (ls:=sharedBytes (block t) 132096 16384) (ld:=sharedBytes (Issuer.other t) (landing t) 16384)
    (lm:=sharedBytes (Issuer.other t) 344 8) u v (by rw [TState.num_of_val hk]; rfl)
    (by rw [TState.num_of_val hd]; exact not_local h (by have := room t; omega))
    (by rw [TState.num_of_val hs,TState.num_of_val hk]; exact h.shared_bytes (by decide) (by decide) rfl rfl)
    (by rw [TState.num_of_val hd,TState.num_of_val hk]; exact dest)
    (by rw [TState.num_of_val hm]; exact h.cluster_mbar (other_lt t) (p:=344) (by decide) rfl) val
  rw [TState.num_of_val hk] at step
  exact step

theorem issue (h : Active D t)
    (bound : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.cpBulk .cluster (.sp .shared)
      dst src (.bytes sz) (some mb) none false))
    (hd : opd (block t%2*PTX.ctaSharedWindow) b dst = some (remote t (landing t)))
    (hs : opd (block t%2*PTX.ctaSharedWindow) b src = some (base t+132096))
    (hm : opd (block t%2*PTX.ctaSharedWindow) b mb = some (peer t))
    (hk : opd (block t%2*PTX.ctaSharedWindow) b sz = some 16384)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m b f (copyRecord t u :: log)) :
    (script t done).Walk t K (n+1) pc m b (copy t :: f) log := by
  have key (s : State) (st : At K s pc m b) := bulk_step h
    (st.kn.opd h.text hd) (st.kn.opd h.text hs) (st.kn.opd h.text hm) (st.kn.opd h.text hk)
  refine Script.record h.text bound hc (fun s st => ⟨.all,.all,_,_,key s st _ _⟩) ?_
  rintro s z y st ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((key s st u v).symm.trans eq))
  refine ⟨⟨⟨u,rfl⟩,?_⟩,fun _ => ⟨rfl,_,_,st.next,cont u⟩⟩
  intro l o ins meet
  obtain ⟨s',hs',mem⟩ := meet.mem
  obtain rfl := List.mem_singleton.mp hs'
  simp at mem



end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.issue
