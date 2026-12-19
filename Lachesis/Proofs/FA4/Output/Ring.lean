import Proofs.FA4.Staging.Window
import Proofs.FA4.LoadBox
import Proofs.Kit.Value.Tile
import Proofs.Kit.Value.Transfer

/-!
# Last writer of an input box

A write in an earlier phase precedes the chosen fill. A later phase
follows the read. In the same phase the slot identifies the batch,
the warp election identifies the loader and the address identifies
the half. Within the instruction the copy and fill are disjoint.
-/

namespace Lachesis.FA4.Out

open Front Staging Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {l : Loc} {r w x i j : E} {p : Point} {t s : Thread ℓ}

theorem box_unique (events : (ℓ.prog d).Executes runs G)
    {n idx base off : Nat} {a : StepOut Loc} (hg : (runs t)[n]? = some a)
    (hp : f.pos t n = p) (hrec : LoadBox ℓ d t.1 idx base off a)
    (point : At f G t p 0 i) (wi : G.issueOf w = some i) (xi : G.issueOf x = some i)
    (hw : G.WriteOnly w) (hx : G.WriteOnly x) (hl : G.In w l) (hl' : G.In x l) : w = x := by
  obtain ⟨src,dst,fill,v,y,rfl,hperm,-⟩ := hrec
  have nd : (dst ++ fill).Nodup := hperm.nodup_iff.mpr
    (List.Nodup.map (fun a b h => by simpa [shared] using h) List.nodup_range)
  obtain ⟨k,o,hn,hq,hev⟩ := point
  obtain rfl := f.inj hn (List.getElem?_eq_some_iff.mp hg).1 (hq.trans hp.symm)
  exact events.unit_write_unique hg hev (tileRec.unique nd) wi xi hw hx hl hl'

theorem ring_rf {B : Type} {b : B} {u : Nat} {load : B → Nat → Point}
    {base full empty phase : B → Nat} {F : Thread ℓ → B → Nat → E → E → Prop}
    (ha : G.Admitted)
    (facts : ∀ {t b u i w}, F t b u i w → f.wins t ∧ t.2.val/32 = 14 ∧
      InRange G w t.1 (base b) 32768 ∧ InRange G w t.1 (base b + 16384*u) 16384 ∧
      Payload f G t (load b u) .bulkMb i w ∧ G.Writes w)
    (overlap : ∀ {b b' : B} {n}, base b ≤ n → n < base b+32768 →
      base b' ≤ n → n < base b'+32768 →
      full b = full b' ∧ empty b = empty b' ∧ (phase b = phase b' → b = b'))
    (h : F t b u i w)
    (box : ∀ {j x}, F t b u j x → G.In x l → w = x)
    (reader : ∃ j, G.issueOf r = some j) (noWrite : ¬G.Writes r)
    (inside : InRange G r s.1 (base b) 32768)
    (classify : ∀ {x}, G.Writes x → G.In x l → ¬G.IsInit x → ∃ t b u j, F t b u j x)
    (before : t.1 = s.1 → w ≠ r → G.Cause w r)
    (earlier : ∀ {t' b' u' j x}, F t' b' u' j x → t'.1 = t.1 → full b' = full b →
      phase b' < phase b → x ≠ w → G.Cause x w)
    (later : ∀ {t' b' u' j x}, F t' b' u' j x → s.1 = t'.1 → empty b = empty b' →
      phase b < phase b' → r ≠ x → G.Cause r x)
    (hw : G.In w l) (hr : G.In r l) (hread : G.Reads r) : G.rf w l r := by
  obtain ⟨win,loader,range,half,payload,writes⟩ := facts h
  obtain ⟨hc,-⟩ := range.meet inside hw hr
  have hc := Fin.ext hc
  have hne : w ≠ r := by rintro rfl; exact noWrite writes
  obtain ⟨_,hw'⟩ := Exec.unitOf_some payload.issue.1
  obtain ⟨_,iss⟩ := reader
  obtain ⟨_,hr'⟩ := Exec.unitOf_some iss
  refine Exec.rf_between ha hread hr (by simp [Exec.IsInit,hr']) (by simp [Exec.IsNc,hr'])
    writes hw (by simp [Exec.IsInit,hw']) hne (before hc hne) ?_
  intro x wx hx hn ne
  obtain ⟨t',b',u',j,h'⟩ := classify wx hx hn
  obtain ⟨win',loader',range',half',-⟩ := facts h'
  obtain ⟨hc',n,lo,hi,lo',hi'⟩ := range.meet range' hw hx
  have hc' := Fin.ext hc'
  obtain ⟨hf,he,hs⟩ := overlap lo hi lo' hi'
  rcases Nat.lt_trichotomy (phase b') (phase b) with hp | hp | hp
  · exact .inl (earlier h' hc'.symm hf.symm hp ne)
  · obtain rfl := hs hp.symm
    obtain rfl := f.winner win win' hc' (loader.trans loader'.symm)
    obtain ⟨-,_,_,_,_,_⟩ := half.meet half' hw hx
    obtain rfl : u = u' := by omega
    exact (ne (box h' hx).symm).elim
  · exact .inr (later h' (hc.symm.trans hc') he hp (by rintro rfl; exact noWrite wx))

#print axioms ring_rf
end Lachesis.FA4.Out
