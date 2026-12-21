import Proofs.Kit.Barriers.Continue.Words

/-! # Active continuations at the end of a run, after location checks -/

namespace Lachesis.Flow.Barriers.Footprints
open Front Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {x : Var} {s : State} {a : Src Nat} {m n : Nat} {u : Uses} {i : Instr Nat}
  {xs : List (Src Nat)} {ns : List Nat} {maps : List Nat}

theorem store {k} (f : Holds x d ℓ)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : fits x n (k*xs.length))
    (inputs : (a::xs).mapM (s.val ((ℓ.prog d).env t)) = some ns) :
    Can ((ℓ.prog d).env t) s (.st .weak (.sp .shared) k a xs) := by
  obtain ⟨_,hw⟩ := Option.isSome_iff_exists.mp (elems (c := t.1) (t := t.2) f ok)
  obtain ⟨_,hv⟩ := tail inputs
  change Env.elems ((ℓ.prog d).env t) _ _ _ _ = _ at hw
  apply Operands.existsStep (c := ())
  simp [Instr.step,ha,hw,hv,Option.pure_def]

theorem tcRead {k o ds}
    (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : lane (t.2.val/32) (n+o) (List.length ds)) :
    Can ((ℓ.prog d).env t) s (.tcLd .s32x32b false ds a o k) := by
  simp only [lane,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact tc_load_some (c := t.1) (t := t.2) (ℓ := ℓ) (d := d) ha ok.1 ok.2 _

theorem tcWrite {k o}
    (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : lane (t.2.val/32) (n+o) xs.length)
    (inputs : (a::xs).mapM (s.val ((ℓ.prog d).env t)) = some ns) :
    Can ((ℓ.prog d).env t) s (.tcSt .s32x32b false a o k xs) := by
  simp only [lane,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨_,hv⟩ := tail inputs
  exact tc_store_some (c := t.1) (t := t.2) (ℓ := ℓ) (d := d) ha ok.1 ok.2 hv _

private theorem prefetch (supplied : ∀ n ∈ maps, (ℓ.maps.lookup n).isSome)
    (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : maps.contains n) :
    Can ((ℓ.prog d).env t) s (.prefetchMap a) := by
  obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp (supplied n (by simpa using ok))
  change Env.tmap ((ℓ.prog d).env t) n = _ at found
  apply Operands.existsStep (c := ())
  simp [Instr.step,ha,found,Option.pure_def]

private theorem mapped {dst} (shape : ℓ.cluster = (1,1,1)) (ha : s.val ((ℓ.prog d).env t) a = some n) (ok : (mapaOf 1 n 0).isSome) :
    Can ((ℓ.prog d).env t) s (.mapa dst a (.imm 0)) := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
  rw [← KLaunch.mapa_one shape d t.1 t.2] at h
  change Env.mapa ((ℓ.prog d).env t) n 0 = _ at h
  apply Operands.existsStep (c := ())
  simp [Instr.step,ha,h,show s.val ((ℓ.prog d).env t) (.imm 0) = some 0 from rfl,Option.pure_def]

set_option maxHeartbeats 1000000 in
theorem checked (f : Holds x d ℓ) (supplied : ∀ n ∈ maps, (ℓ.maps.lookup n).isSome)
    (hu : uses i = some u) (need : (sources i).isSome)
    (inputs : (Operands.reads i).mapM (s.val ((ℓ.prog d).env t)) = some ns)
    {args} (values : ((watch x maps).inputs i).mapM (s.val ((ℓ.prog d).env t)) = some args)
    (ok : allow x maps (t.2.val/32) i args) : Can ((ℓ.prog d).env t) s i := by
  unfold uses at hu
  split at hu
  case' h_10 =>
    obtain ⟨p,he,-⟩ := Option.bind_eq_some_iff.mp hu
    fun_cases port i <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
    all_goals try cases ‹Win›
    all_goals try cases ‹Space›
    all_goals try subst_vars
  case' h_4 fld => cases fld
  all_goals try contradiction
  all_goals first
    | obtain ⟨n,m,ha,hb,rfl⟩ := Warp.mapM_two values
    | obtain ⟨n,ha,rfl⟩ := Warp.mapM_one values
  all_goals try simp only [Operands.reads,port,ite_true,Option.map_some,Option.getD_some] at inputs
  all_goals first
    | exact request f ha hb ok
    | exact init f ha hb ok
    | exact post f (.inl rfl) ha hb ok inputs
    | exact post f (.inr rfl) ha hb ok inputs
    | exact named (.inl rfl) ha hb ok
    | exact named (.inr rfl) ha hb ok
    | exact commit f ha ok
    | exact wait f ha ok inputs
    | exact prefetch supplied ha ok
    | exact mapped f.1 ha ok
    | exact tcRead ha ok
    | exact tcWrite ha ok inputs
    | exact store f ha ok inputs
    | exact Operands.load ha (elems (c := t.1) (t := t.2) f ok)

variable {Q : Type} [DecidableEq Q] {desc : Description Q} {g : Schedule Q LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {v : String} {finish : Q} {ids : List Nat} {fuel slots capacity : Nat}

theorem progress (test : audit desc fuel slots capacity ids d) (enough : capacity ≤ ℓ.dyn)
    (supplied : ∀ n ∈ addresses d ids, (ℓ.maps.lookup n).isSome)
    (block : Blocks desc d ℓ v finish) (ready : desc.Evidence d g)
    (hr : (ℓ.prog d).Runs runs) (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (live : s.fault = false) (remain : Operands.Needed pending d ℓ t s) : Operands.Needed Operands.pending d ℓ t s := by
  simp only [audit,Option.any_eq_true] at test
  obtain ⟨y,arr,covered⟩ := test
  intro guard z pc fires action ns values
  by_cases need : (sources z).isSome
  · have request : ((watch y (addresses d ids)).request z).isNone = false := by
      unfold Watch.request
      split
      · rfl
      change (sources z).isNone = false
      simpa using need
    obtain ⟨args,val,ok⟩ := (Watch.certified covered).atEnd block ready hr run live pc fires request
    obtain ⟨_,use⟩ := ready.supports (List.mem_of_getElem? pc)
    exact checked (array_holds block.single arr enough) supplied use need values val ok
  exact remain pc fires (by simp [pending,action,show sources z = none by simpa using need]) ns values

end Lachesis.Flow.Barriers.Footprints
