import Proofs.FA4Clc.Steer.Answer
import Proofs.FA4Clc.Stats.Access
import Proofs.FA4Clc.Output.Plan
import Proofs.Kit.Separate

/-!
# Ordinary loads, shared stores and the allocation result

Read the byte of a load from the actual element list. Outside the
statistics exchange, shared loads stay within the response or the
returned base. The grant also uses the allocator and meeting words
and, in the performing lane, the allocated cells.
-/

namespace Lachesis.FA4Clc.Proof.Scalar

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread)

private def watch : Watch where
  sources
    | .ld _ (.sp .shared) _ _ a | .alloc a _ => some [a]
    | _ => none
  allow _ pc line xs := match line.2,xs with
    | .ld _ (.sp .shared) k ds _,[x] =>
      (x == 1024+response.offset && k*ds.length ≤ 16) ||
      (x == 1024+280 && k*ds.length ≤ 4) || Stats.sites.contains pc
    | .alloc ..,[x] => x == 1024+280
    | _,_ => true

private theorem inspected :
    (decodeKernelText text).toOption.map (fun d =>
      watch.sweep description.crew d.body 50000 description.control budget.liveness) = some true := by
  native_decide

private theorem writes :
    (decodeKernelText text).toOption.map (fun d => d.body.zipIdx.all fun ((_,i),pc) =>
      match i with
      | .st _ (.sp .shared) .. => Stats.sites.contains pc || (Output.vectors.lookup pc).isSome
      | _ => true) = some true := by native_decide

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Thread ℓ} {n k pc : Nat} {mask : Guard Nat} {r : StepOut Loc}
  {a b : Src Nat} {ds : List Nat} {l : Loc} {s s' : State}

theorem store {sem : Strength Wr} {xs : List (Src Nat)}
    (hd : decodeKernelText text = .ok d)
    (line : d.body[pc]? = some (mask,.st sem (.sp .shared) k a xs)) :
    pc ∈ Stats.sites ∨ (Output.vectors.lookup pc).isSome := by
  have ok := List.all_eq_true.mp (FA4.of_decode writes hd) _
    (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  exact (Bool.or_eq_true_iff.mp ok).imp_left List.contains_iff_mem.mp

private theorem own (hit : ¬Misses r l) (nil : r.unit = []) :
    ∃ i j : Nat, ∃ y : Access Loc Empty .thread, (r.own[i]?).bind (·[j]?) = some (.acc y) ∧ l ∈ y.fp := by
  by_contra none
  refine hit ⟨?_,?_⟩
  · intro i j y hy mem
    exact none ⟨i,j,y,hy,mem⟩
  intro i j y hy
  simp [nil] at hy

private theorem byte {e : Env Nat Loc} {w : Win}
    (step : Took e s (.ld .weak w k ds a) r s') (hit : ¬Misses r l) :
    ∃ x u, s.val e a = some x ∧ u < k*ds.length ∧ e.locate w 1 (x+u) = some l := by
  obtain ⟨_,take⟩ := step
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at take
  obtain ⟨x,hx,ls,found,_,_,rfl,_⟩ := take
  obtain ⟨_,_,_,slot,mem⟩ := own hit rfl
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp slot
  cases List.mem_singleton.mp (List.mem_of_getElem? hs)
  obtain ⟨⟨fp,_,_⟩,part,eq⟩ := List.mem_map.mp (List.mem_of_getElem? hy)
  cases eq
  obtain ⟨i,hi,j,hj,loc⟩ := Env.elems_loc found (List.of_mem_zip part).1 mem
  refine ⟨x,i*k+j,hx,?_,by rwa [← Nat.add_assoc]⟩
  have le := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul,Nat.mul_comm ds.length] at le
  omega

theorem parameter (step : Took ((ℓ.prog d).env t) s (.ld .weak (.sp .param) k ds a) r s')
    (hit : ¬Misses r l) : d.V.spaceOf l = .param := by
  obtain ⟨_,_,_,_,loc⟩ := byte step hit
  rw [Warp.env_locate_param] at loc
  obtain ⟨_,mem,j,rfl⟩ := Warp.paramLoc_byte loc
  exact Warp.param_space mem j

private theorem cell {x m width : Nat} {cs : List Loc}
    (valid : ((ℓ.prog d).env t).span x m width = some cs) (mem : l ∈ cs) :
    ∃ c row col, l = .cell c row col := by
  obtain ⟨u,_,loc⟩ := mapM_mem valid l mem
  change ℓ.locate d t.1 t.2 (.sp .tmem) 1 u = some l at loc
  simp only [KLaunch.locate,Vars.locateIn] at loc
  split at loc
  · cases loc
    exact ⟨_,_,_,rfl⟩
  contradiction

private theorem grant {i j x m : Nat} {y : Access Loc Empty .thread}
    (stages : GrantStages ((ℓ.prog d).env t) s t.1 r x m
      (GrantSlot.span "__dynamic_shmem__0" t.1 280))
    (slot : (r.own[i]?).bind (·[j]?) = some (.acc y)) (mem : l ∈ y.fp) :
    groupStorage l ∨ ∃ c row col, l = .cell c row col := by
  obtain ⟨_,_,_,_,_,_,_,_,_,valid,shape⟩ := stages
  obtain ⟨xs,hx,hy⟩ := Option.bind_eq_some_iff.mp slot
  have stage := List.mem_of_getElem? hx
  have ev := List.mem_of_getElem? hy
  rw [shape] at stage
  split at stage
  · rename_i lead
    simp [syncEvs] at stage
    rcases stage with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [meetEv] at ev <;> subst y
    all_goals first
      | exact .inl (.inr ⟨t.1,mem⟩)
      | exact .inr (cell (valid lead).2 mem)
      | rw [List.mem_singleton] at mem; subst l; exact .inl (.inl rfl)
  simp [syncEvs] at stage
  rcases stage with rfl|rfl|rfl <;> simp [meetEv] at ev <;> subst y <;>
    rw [List.mem_singleton] at mem <;> subst l <;> exact .inl (.inl rfl)

theorem free (unpaired : d.paired = false)
    (step : Took ((ℓ.prog d).env t) s (.dealloc a b) r s') (hit : ¬Misses r l) :
    groupStorage l ∨ ∃ c row col, l = .cell c row col := by
  obtain ⟨⟨_,_,_,_,_⟩,step⟩ := step
  simp only [Instr.step,show ((ℓ.prog d).env t).alloc = some (.alloc t.1) from rfl,
    Env.peerWait_unpaired (Warp.env_pair unpaired t),Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  obtain ⟨nil,took⟩ := taken step
  obtain ⟨_,_,y,slot,mem⟩ := own hit nil
  obtain ⟨_,stages,shape⟩ := took (.inr ⟨_,_,y,slot⟩)
  obtain ⟨xs,hx,hy⟩ := Option.bind_eq_some_iff.mp slot
  have stage := List.mem_of_getElem? hx
  have ev := List.mem_of_getElem? hy
  rw [shape] at stage
  split at stages
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at stages
    obtain ⟨_,cells,rfl⟩ := stages
    simp [syncEvs] at stage
    rcases stage with rfl|rfl|rfl <;> simp [meetEv] at ev
    all_goals try subst y; rw [List.mem_singleton] at mem; subst l; exact .inl (.inl rfl)
    rcases ev with rfl|rfl
    · rw [List.mem_singleton] at mem
      subst l
      exact .inl (.inl rfl)
    exact .inr (cell cells mem)
  cases stages
  simp [syncEvs] at stage
  rcases stage with rfl|rfl <;> simp [meetEv] at ev <;> subst y <;>
    rw [List.mem_singleton] at mem <;> subst l <;> exact .inl (.inl rfl)

variable (hd : decodeKernelText text = .ok d) (checked : Checked d g)
  (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1)) (hr : (ℓ.prog d).Runs runs)
  (atN : (runs t)[n]? = some r)

include hd checked block single hr atN

theorem load (line : d.body[((tape t).st n).pc]? = some (mask,.ld .weak (.sp .shared) k ds a))
    (fire : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (step : Took ((ℓ.prog d).env t) ((tape t).st n) (.ld .weak (.sp .shared) k ds a) r s')
    (hit : ¬Misses r l) :
    control ℓ l ∨ groupStorage l ∨ ((tape t).st n).pc ∈ Stats.sites := by
  have B := checked.blocks ℓ block single
  have seen : watch.Passes tape := (Watch.certified (FA4.of_decode inspected hd)).passes B checked.ready hr
  obtain ⟨args,read,ok⟩ := seen (List.getElem?_eq_some_iff.mp atN).1 line fire rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one read
  obtain ⟨x',u,addr,hu,loc⟩ := byte step hit
  have same : x' = x := Option.some.inj (addr.symm.trans hx)
  subst x'
  obtain ⟨_,_,_,⟨_,_,_,single⟩,_⟩ := B.entry (fun _ _ => 0) t
  have eq : l = .byte "__dynamic_shmem__0" (some (t.1,none)) (x+u-1024) :=
    (resolved (c := t.1) (t := t.2) B.single single (.inl rfl) loc).2.2
  simp only [watch,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.contains_iff_mem] at ok
  rcases ok with (⟨base,len⟩|⟨base,len⟩)|site
  · refine .inl ⟨t.1,.inl (List.mem_map.mpr ⟨u,List.mem_range.mpr (hu.trans_le len),?_⟩)⟩
    simp only [eq,base,response,Nat.add_assoc,Nat.add_sub_cancel_left]
  · refine .inr (.inl (.inr ⟨t.1,List.mem_map.mpr ⟨u,List.mem_range.mpr (hu.trans_le len),?_⟩⟩))
    simp only [eq,base,Nat.add_assoc,Nat.add_sub_cancel_left]
  exact .inr (.inr site)

theorem alloc (line : d.body[((tape t).st n).pc]? = some (mask,.alloc a b))
    (fire : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (step : Took ((ℓ.prog d).env t) ((tape t).st n) (.alloc a b) r s')
    (hit : ¬Misses r l) :
    groupStorage l ∨ ∃ c row col, l = .cell c row col := by
  have B := checked.blocks ℓ block single
  have seen : watch.Passes tape := (Watch.certified (FA4.of_decode inspected hd)).passes B checked.ready hr
  obtain ⟨args,read,ok⟩ := seen (List.getElem?_eq_some_iff.mp atN).1 line fire rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one read
  have address : x = 1024+280 := beq_iff_eq.mp ok
  obtain ⟨nil,give⟩ := grant_of B.unpaired step
  obtain ⟨i,j,y,slot,mem⟩ := own hit nil
  obtain ⟨_,p,fp,hp,_,found,stages⟩ := give (.inr ⟨i,j,y,slot⟩)
  have pos : p = 1024+280 := (Option.some.inj (hp.symm.trans hx)).trans address
  subst p
  obtain ⟨_,_,_,⟨_,_,_,single⟩,_⟩ := B.entry (fun _ _ => 0) t
  have span : fp = GrantSlot.span "__dynamic_shmem__0" t.1 280 :=
    (shared_bytes (c := t.1) (t := t.2) B.single single (.inl rfl)
      (show 1024 ≤ 1024+280 by decide) found).2
  rw [span] at stages
  exact grant stages slot mem

#print axioms parameter
#print axioms load
#print axioms alloc
#print axioms store
end Lachesis.FA4Clc.Proof.Scalar
