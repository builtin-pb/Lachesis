import Front.Kit
import Proofs.Kit.Realizable.Front.LayoutDecode

/-!
# Declarations' vector widths

A declaration's head names its vector width by `.v2` or `.v4`, or none: one, two or four elements.
-/

namespace Lachesis.Realizable.Layout

open Front

def Legal (d : Decl) : Prop := d.vec ∈ [1,2,4]

variable {ts us : List Tok}

-- Expose the first bind directly. The reader matches jointly on fuel and the remaining tokens.
set_option smartUnfolding false in
/-- Every element a comma-separated list reads satisfies what its element reader gives. -/
theorem comma_list {α : Type} {p : List Tok → Except String (α × List Tok)} {P : α → Prop}
    (read : ∀ {ts x r}, p ts = .ok (x,r) → P x)
    {xs} (e : commas p ts = .ok (xs,us)) : ∀ x ∈ xs, P x := by
  suffices go : ∀ n {ts : List Tok} {xs}, commas.go p n ts = .ok (xs,us) → ∀ x ∈ xs, P x from go _ e
  intro n
  induction n with
  | zero =>
    intro ts xs e
    change (do let (x,r) ← p ts; pure ([x],r)) = _ at e
    obtain ⟨⟨x,r⟩,hx,e⟩ := bind_ok.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
    simpa using read hx
  | succ n ih =>
    intro ts xs e
    change (p ts >>= _) = _ at e
    obtain ⟨⟨x,r⟩,hx,e⟩ := bind_ok.mp e
    have px := read hx
    rcases r with _ | ⟨(x | ch | str),zs⟩
    case' cons.punct =>
      by_cases he : ch = ','
      · subst ch
        change (do let (ys,z) ← commas.go p n zs; pure (x::ys,z)) = _ at e
        obtain ⟨⟨ys,z⟩,hy,e⟩ := bind_ok.mp e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
        exact List.forall_mem_cons.mpr ⟨px,ih hy⟩
      simp [he] at e
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      simpa using px

private theorem headDecl_legal {hs mk} (e : headDecl hs = .ok mk) (is : List Item) : Legal (mk is) := by
  unfold headDecl at e
  have e := skip_if e (fun z => by cases z)
  obtain ⟨⟨_,_⟩,_,e⟩ := bind_ok.mp e
  dsimp only at e
  split at e
  all_goals
    try
      obtain ⟨⟨_,_⟩,_,e⟩ := bind_ok.mp e
      have e := skip_if e (fun z => by cases z)
    have e := skip_if e (fun z => by cases z)
    split at e
    swap
    · cases e
    split at e
    swap
    · cases e
    obtain rfl := pure_ok.mp e
    unfold Legal
    dsimp only
    split_ifs <;> simp

theorem decl {many d} (e : Decl.of many ts = .ok (d,us)) : Legal d := by
  simp only [Decl.of] at e
  obtain ⟨mk,hm,e⟩ := bind_ok.mp e
  obtain ⟨⟨_,_⟩,_,e⟩ := bind_ok.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
  exact headDecl_legal hm _

end Lachesis.Realizable.Layout
