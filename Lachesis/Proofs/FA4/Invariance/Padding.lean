import Proofs.Kit.Value.Chain

/-!
# Finite V padding is immaterial

A zero product does not choose the common MMA exponent and contributes
zero at any exponent. Its other factor must still decode. This is why
logical input equality suffices even with physically present padding.
-/

namespace Lachesis.Numerics

open Lachesis.Float (f16 f32 Term Fmt)

private def related (u v : Term) := u = v ∨ u.sig = 0 ∧ v.sig = 0

private theorem fold {xs ys : List Term} (h : List.Forall₂ related xs ys)
    (f : ℤ → Term → ℤ) (zero : ∀ s t, t.sig = 0 → f s t = s) (s : ℤ) :
    xs.foldl f s = ys.foldl f s := by
  induction h generalizing s with
  | nil => rfl
  | cons h _ ih =>
    rw [List.foldl_cons,List.foldl_cons]
    rcases h with rfl|⟨hx,hy⟩
    · apply ih
    rw [zero _ _ hx,zero _ _ hy]
    apply ih

private theorem same_fused {xs ys : List Term} (h : List.Forall₂ related xs ys)
    (F : Nat) (floor : ℤ) : fused F floor xs = fused F floor ys := by
  unfold fused
  rw [fold h (fun e t => if t.sig == 0 then e else max e t.exp) (by intro s t ht; simp [ht])]
  apply Prod.ext
  · apply fold h
    intro s t ht
    simp [ht]
  · rfl

variable {a b b' : Nat → Nat}

private theorem same_terms (is : List Nat)
    (ha : ∀ i ∈ is, (f16.ex false (a i)).fin = true)
    (hb : ∀ i ∈ is, (f16.ex false (b i)).fin = true)
    (hb' : ∀ i ∈ is, (f16.ex false (b' i)).fin = true)
    (he : ∀ i ∈ is, b i = b' i ∨ a i = 0) :
    ∃ ps qs, (((is.map a).zip (is.map b)).mapM fun (u,v) =>
      do pure ((← f16.decode u).mul (← f16.decode v))) = some ps ∧
      (((is.map a).zip (is.map b')).mapM fun (u,v) =>
      do pure ((← f16.decode u).mul (← f16.decode v))) = some qs ∧
      ps.length = is.length ∧ List.Forall₂ related ps qs := by
  induction is with
  | nil => exact ⟨[],[],rfl,rfl,rfl,.nil⟩
  | cons i is ih =>
    obtain ⟨ps,qs,hp,hq,hl,hr⟩ := ih (fun _ h => ha _ (List.mem_cons_of_mem _ h))
      (fun _ h => hb _ (List.mem_cons_of_mem _ h)) (fun _ h => hb' _ (List.mem_cons_of_mem _ h))
      (fun _ h => he _ (List.mem_cons_of_mem _ h))
    obtain ⟨u,hu⟩ := Fmt.decode_fin (ha i (by simp))
    obtain ⟨v,hv⟩ := Fmt.decode_fin (hb i (by simp))
    obtain ⟨w,hw⟩ := Fmt.decode_fin (hb' i (by simp))
    refine ⟨u.mul v :: ps,u.mul w :: qs,?_,?_,by simp only [List.length_cons,hl],.cons ?_ hr⟩
    · rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.mapM_cons,hp]
      simp only [hu,hv,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.mapM_cons,hq]
      simp only [hu,hw,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rcases he i (by simp) with h|h
    · rw [h] at hv
      exact .inl (congrArg (Term.mul u) (Option.some.inj (hv.symm.trans hw)))
    rw [h] at hu
    have hz : u.sig = 0 := by
      have eq : u = ⟨0,-14,10⟩ := Option.some.inj (hu.symm.trans rfl)
      rw [eq]
    exact .inr ⟨by simp [Term.mul,hz],by simp [Term.mul,hz]⟩

private theorem same_dot (c : Nat)
    (ha : ∀ i < 16, (f16.ex false (a i)).fin = true)
    (hb : ∀ i < 16, (f16.ex false (b i)).fin = true)
    (hb' : ∀ i < 16, (f16.ex false (b' i)).fin = true)
    (he : ∀ i < 16, b i = b' i ∨ a i = 0) :
    dot ⟨.tc,f16,f16,f32,16,Env.b300,none,false⟩ blackwell [] [] ⟨(List.range 16).map a,operand_length⟩
      ⟨(List.range 16).map b,operand_length⟩ c =
    dot ⟨.tc,f16,f16,f32,16,Env.b300,none,false⟩ blackwell [] [] ⟨(List.range 16).map a,operand_length⟩
      ⟨(List.range 16).map b',operand_length⟩ c := by
  obtain ⟨ps,qs,hp,hq,hl,hr⟩ := same_terms (a:=a) (b:=b) (b':=b') (List.range 16)
    (fun i h => ha i (List.mem_range.mp h)) (fun i h => hb i (List.mem_range.mp h))
    (fun i h => hb' i (List.mem_range.mp h)) (fun i h => he i (List.mem_range.mp h))
  rw [List.length_range] at hl
  have hl' := hr.length_eq.symm.trans hl
  have hf (t : Term) := same_fused (List.Forall₂.cons (show related t t from .inl rfl) hr) 25 (-133)
  simp only [dot,Elt.decode,hp,hq]
  simp only [blackwell,Elt.bits,show f16.bits = 16 from rfl,Key.terms,Option.bind_eq_bind,Option.bind_some,Option.getD_none,
    show (8*32/16 : Nat) = 16 from rfl,
    one_chunk (show (ps.map (·, false)).length = 16 by simpa using hl) (by decide),
    one_chunk (show (qs.map (·, false)).length = 16 by simpa using hl') (by decide),
    plain_anchors,List.map_nil,List.foldl_nil,List.map_map,Function.comp_def,List.map_id',
    List.foldlM_cons,List.foldlM_nil,addChunk,Elt.decode,
    show Elt.fl f32 ≠ Elt.fl f16 by decide,↓reduceIte,Option.pure_def]
  cases hc : f32.decode c <;> simp only [Option.bind_none,Option.bind_some,hf]

theorem chain_padding {c j : Nat}
    (ha : ∀ i < 16*j, (f16.ex false (a i)).fin = true)
    (hb : ∀ i < 16*j, (f16.ex false (b i)).fin = true)
    (hb' : ∀ i < 16*j, (f16.ex false (b' i)).fin = true)
    (he : ∀ i < 16*j, b i = b' i ∨ a i = 0) :
    chain (dot ⟨.tc,f16,f16,f32,16,Env.b300,none,false⟩ blackwell [] []) a b c j =
    chain (dot ⟨.tc,f16,f16,f32,16,Env.b300,none,false⟩ blackwell [] []) a b' c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chain,chain,ih (fun _ h => ha _ (by omega)) (fun _ h => hb _ (by omega))
      (fun _ h => hb' _ (by omega)) (fun _ h => he _ (by omega))]
    apply congrArg (Option.bind _)
    funext w
    exact same_dot (a:=fun i => a (16*j+i)) (b:=fun i => b (16*j+i)) (b':=fun i => b' (16*j+i)) w
      (fun _ h => ha _ (by omega)) (fun _ h => hb _ (by omega)) (fun _ h => hb' _ (by omega))
      (fun _ h => he _ (by omega))

#print axioms chain_padding

end Lachesis.Numerics
