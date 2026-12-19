import Front.Prog

/-!
# Recover the code and declarations of a successful decode

The loop and layout arguments both start here. Neither needs to
unfold the other pass to extract its own input and successful result.
-/

namespace Lachesis.Realizable.Layout

open Front

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {b : β}
    (h : xs.lookup k = some b) : (k,b) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ u, x = .ok u ∧ f u = .ok r := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem pure_ok {α : Type} {x y : α} : (pure x : Except String α) = .ok y ↔ x = y :=
  ⟨fun h => Except.ok.inj h,fun h => by rw [h]; rfl⟩

theorem skip_if {α : Type} {p : Prop} [Decidable p] {x y : Except String α} {r : α}
    (h : (if p then x else y) = .ok r) (hx : x ≠ .ok r) : y = .ok r := by
  split at h
  · exact (hx h).elim
  · exact h

def Source (text : String) (V : Vars) : Prop :=
  ∃ ver ts rest tops name ps dirs body ds texts decls named users items j layout,
    lex text = some (.word ".version" :: .word ver :: .word ".target" :: ts) ∧
    targetsOf ts = .ok rest ∧ topsOf rest = .ok tops ∧ Top.entry name ps dirs body ∈ tops ∧
    (∀ d ∈ ds, Top.decl d ∈ tops) ∧
    varsOf (ds ++ ps ++ bodyVars body) = .ok (texts,decls) ∧
    namedOf texts decls users items = .ok named ∧
    PTX.buildLayout (decls.drop j ++ decls.take j) named = .ok layout ∧
    Vars.of (apart texts) layout = .ok V

set_option maxHeartbeats 500000 in
/-- The group check, variables and code all come from the same invocation
of the reader. -/
theorem inputs {text : String} {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    (∃ ss, kernelGroup ss = .ok d.paired ∧ needsPeers ss = d.peers) ∧
    Source text d.V ∧ ∀ P : Instr Reg → Prop,
      (∀ {E F n vs body nb C fuel top s s' b l n' k v' fr code ys},
        (readBody E d.V F n vs body nb C fuel top).run s = .ok ((b,l,n',k,v',fr),s') →
        codeOf [b] = .ok (code,ys) → ∀ p ∈ code, P p.2) →
      ∀ p ∈ d.body, P p.2 := by
  unfold decodeKernelText at hd
  split at hd
  swap
  · cases hd
  rename_i ts hts
  split at hd
  swap
  · cases hd
  obtain ⟨rest,htargets,hd⟩ := bind_ok.mp hd
  obtain ⟨tops,htops,hd⟩ := bind_ok.mp hd
  have hd := skip_if hd (fun e => by cases e)
  generalize he : (tops.filterMap fun
      | .entry nm ps dirs body => if (none : Option String).all (· == nm) then some (nm,ps,dirs,body) else none
      | _ => none) = es at hd
  rcases es with _ | ⟨⟨nm,ps,dirs,body⟩,_|⟨_,_⟩⟩
  · cases hd
  swap
  · cases hd
  obtain ⟨_,heq,hd⟩ := bind_ok.mp hd
  obtain rfl := pure_ok.mp heq
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  extract_lets _ _ at hd
  have hd := skip_if hd (fun e => by cases e)
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨_,hg,hd⟩ := bind_ok.mp hd
  extract_lets _ _ at hd
  obtain ⟨⟨⟩,-,hd⟩ := bind_ok.mp hd
  obtain ⟨_,-,hd⟩ := bind_ok.mp hd
  repeat have hd := skip_if hd (fun e => by cases e)
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨texts,decls⟩,hvars,hd⟩ := bind_ok.mp hd
  obtain ⟨named,hnamed,hd⟩ := bind_ok.mp hd
  obtain ⟨layout,hlayout,hd⟩ := bind_ok.mp hd
  obtain ⟨V,hV,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨⟨b,l,n,k,v,f⟩,s⟩,hb,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨code,ys⟩,hc,hd⟩ := bind_ok.mp hd
  obtain rfl := pure_ok.mp hd
  refine ⟨⟨_,hg,rfl⟩,?_,?_⟩
  · have hin := List.mem_filterMap.mp ((congrArg (fun xs => (nm,ps,dirs,body) ∈ xs) he).mpr (List.mem_singleton_self _))
    obtain ⟨top,hm,h⟩ := hin
    cases top <;> simp only [reduceCtorEq,Option.some.injEq,Prod.mk.injEq,Option.all_none,ite_true] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    refine ⟨_,_,rest,tops,_,_,_,_,_,texts,decls,named,_,_,_,layout,hts,htargets,htops,hm,?_,hvars,hnamed,hlayout,hV⟩
    intro d h
    obtain ⟨top, member, reads⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter h)
    cases top <;> simp only [reduceCtorEq, Option.some.injEq] at reads
    cases reads
    exact member
  · exact fun P ok => ok hb hc

/-- Recover the layout input and lift any instruction invariant from
`codeOf` to the decoded body. -/
theorem decoded {text : String} {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    Source text d.V ∧ ∀ P : Instr Reg → Prop,
      (∀ {E F n vs body nb C fuel top s s' b l n' k v' fr code ys},
        (readBody E d.V F n vs body nb C fuel top).run s = .ok ((b,l,n',k,v',fr),s') →
        codeOf [b] = .ok (code,ys) → ∀ p ∈ code, P p.2) →
      ∀ p ∈ d.body, P p.2 :=
  (inputs hd).2

end Lachesis.Realizable.Layout
