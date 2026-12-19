import Proofs.Kit.Realizable.Front.LayoutDecl

/-!
# The declarations read in a kernel text

Every declaration the module reader returns, at the top level, among an entry's parameters or in its body, comes from
`Decl.of`, so its vector width is one, two or four (`Legal`).
-/

namespace Lachesis.Realizable.Layout

open Front

def LegalBody (is : List BItem) := ∀ d, BItem.decl d ∈ is → Legal d

def LegalTop : Top → Prop
  | .decl d => Legal d
  | .entry _ ps _ body => (∀ p ∈ ps, Legal p) ∧ LegalBody body
  | _ => True

variable {ts us : List Tok} {n : Nat}

private theorem params {ps} (e : paramsOf ts = .ok (ps,us)) : ∀ p ∈ ps, Legal p := by
  unfold paramsOf at e
  split at e
  · obtain ⟨rfl,-⟩ := Prod.mk.inj (pure_ok.mp e)
    simp
  obtain ⟨⟨_,r⟩,hr,e⟩ := bind_ok.mp e
  have hp := comma_list (P := Legal) (fun e => decl e) hr
  dsimp only at e
  split at e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
    exact hp
  · cases e

private theorem stmt_decl {dc} (e : declStmt ts = .ok (dc,us)) : Legal dc := by
  unfold declStmt at e
  obtain ⟨⟨dc',r'⟩,hd,e⟩ := bind_ok.mp e
  dsimp only at e
  split at e
  · obtain ⟨rfl,-⟩ := Prod.mk.inj (pure_ok.mp e)
    exact decl hd
  · cases e

private theorem stmt_item {d it d'} (e : bodyOf.stmt ts d = .ok (it,d',us)) : ∀ b, it = .decl b → Legal b := by
  unfold bodyOf.stmt at e
  split at e
  swap
  · cases e
  split at e
  swap
  · cases e
  obtain ⟨rfl,_⟩ := Prod.mk.inj (pure_ok.mp e)
  simp

private theorem body {d is} (e : bodyOf.go n d ts = .ok (is,us)) : LegalBody is := by
  induction n generalizing ts d is with
  | zero => cases e
  | succ n ih =>
    cases ts with
    | nil => cases e
    | cons t ts =>
      have step {it d' r}
          (he : (do
            let x ← pure (it,d',r)
            let y ← bodyOf.go n x.2.1 x.2.2
            pure (x.1 :: y.1,y.2)) = .ok (is,us))
          (hi : ∀ b, it = .decl b → Legal b) : LegalBody is := by
        obtain ⟨⟨is',r'⟩,hb,he⟩ := bind_ok.mp
          (show (bodyOf.go n d' r >>= fun y => pure (it :: y.1,y.2)) = .ok (is,us) from he)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp he)
        intro d hd
        rcases List.mem_cons.mp hd with e|m
        · exact hi d e.symm
        · exact ih hb d m
      rw [bodyOf.go.eq_def] at e
      dsimp only at e
      split at e <;> try casesm* _ + 1 = Nat.succ _
      · cases e
      · cases e
      · exact ih e
      split at e
      · exact ih (by simpa using e)
      split at e
      · exact step e (by simp)
      · split at e
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
          simp [LegalBody]
        · exact step e (by simp)
      · split at e
        · split at e
          · obtain ⟨_,_,e⟩ := bind_ok.mp e
            split at e
            · exact step e (by simp)
            · cases e
          · exact step e (by simp)
        split at e
        · cases e
        split at e
        · obtain ⟨⟨dc,r⟩,hd,e⟩ := bind_ok.mp e
          have hl := stmt_decl hd
          dsimp only at e
          exact step e (by simpa using hl)
        · obtain ⟨⟨it,d',r⟩,hi,e⟩ := bind_ok.mp e
          exact step (it := it) (d' := d') e (stmt_item hi)
      · obtain ⟨⟨it,d',r⟩,hi,e⟩ := bind_ok.mp e
        exact step (it := it) (d' := d') e (stmt_item hi)

private theorem entry {it} (e : topsOf.entry ts = .ok (it,us)) : LegalTop it := by
  unfold topsOf.entry at e
  split at e
  swap
  · cases e
  obtain ⟨⟨ps,r⟩,hp,e⟩ := bind_ok.mp e
  obtain ⟨⟨ds,z⟩,hd,e⟩ := bind_ok.mp e
  dsimp only at e
  split at e
  swap
  · cases e
  obtain ⟨⟨bs,y⟩,hb,e⟩ := bind_ok.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
  exact ⟨params hp,body hb⟩

theorem tops {xs} (e : topsOf.go n ts = .ok xs) : ∀ x ∈ xs, LegalTop x := by
  induction n generalizing ts xs with
  | zero => cases e; simp
  | succ n ih =>
    cases ts with
    | nil =>
      obtain rfl := pure_ok.mp e
      simp
    | cons t ts =>
      have step {it : List Top} {r}
          (he : (do
            let x ← pure (it,r)
            pure (x.1 ++ (← topsOf.go n x.2))) = .ok xs)
          (hi : ∀ x ∈ it, LegalTop x) : ∀ x ∈ xs, LegalTop x := by
        obtain ⟨xs',hx,he⟩ := bind_ok.mp
          (show (topsOf.go n r >>= fun ys => pure (it ++ ys)) = .ok xs from he)
        obtain rfl := pure_ok.mp he
        exact fun x h => (List.mem_append.mp h).elim (hi x) (ih hx x)
      rw [topsOf.go.eq_def] at e
      dsimp only at e
      split at e
      · exact ih e
      split at e
      · exact ih (by simpa using e)
      split at e
      · obtain ⟨_,_,e⟩ := bind_ok.mp e
        exact ih e
      split at e
      · obtain ⟨_,_,e⟩ := bind_ok.mp e
        exact step e (by simp [LegalTop])
      iterate 3
        · obtain ⟨⟨it,r⟩,hi,e⟩ := bind_ok.mp e
          exact step (it := [it]) e (by simpa using entry hi)
      iterate 3
        · obtain ⟨⟨f,r⟩,-,e⟩ := bind_ok.mp e
          refine step (it := f.toList.map fun (nm, F) => .func nm F) e fun x hx => ?_
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
          trivial
      all_goals try cases e
      obtain ⟨⟨dc,r⟩,hd,e⟩ := bind_ok.mp e
      exact step (it := [.decl dc]) e (by simpa [LegalTop] using stmt_decl hd)

end Lachesis.Realizable.Layout
