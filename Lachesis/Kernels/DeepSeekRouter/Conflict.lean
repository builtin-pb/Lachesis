import Kernels.DeepSeekRouter.Reconstruct
import Kernels.DeepSeekRouter.Cluster.Early

/-! # Data races

All cross-launch overlap is global. In the cluster, the only global
reads are the packed halves. The early path suffices when a CTA has
not finished contributing. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Producer.Tracks H} {t u : S.Thread} {i j k n : Nat}
    {a b : Access Location Empty .thread} {e f : H.E} {l : Location}
    (D : Watch H) (E : Producer.Election P) (supply : FromStores D)

include E supply

theorem global_overlap (ht : t.1.val = 1) (hu : u.1.val = 1)
    (he : H.X.ev e = .own t (t,i) k (.acc a)) (no : a.op.obj = false)
    (hf : H.X.ev f = .own u (u,j) n (.acc b)) (no' : b.op.obj = false)
    (we : H.X.Writes e) (hl : H.X.In e l) (hm : H.X.In f l)
    (sp : H.X.space l = .global) : e = f ∨ H.X.Cause f e := by
  obtain ⟨rfl,ls,sem,v,rfl⟩ := D.global_write ht he no we hl sp
  obtain ⟨rfl,h⟩ := D.memory hu hf no' hm
  rw [sp] at h
  cases h with
  | packed _ _ _ active _ half early =>
    exact .inr (D.packed_order hu ht active half early hf he no we ⟨l,hm,hl⟩)
  | store =>
    left
    by_cases pub : D.Published
    · obtain ⟨V,w,_,inputs⟩ := D.assembled E pub
      exact writes_eq H V w inputs.ticket (inputs.seen supply) ht hu he hf ⟨l,hl,sp⟩ ⟨l,hl,hm⟩
    exact early_eq H (D.seen_early pub) ht hu he hf ⟨l,hl,sp⟩ ⟨l,hl,hm⟩

omit E supply in
private theorem heap (H : History g S A B) (l : Location) (ht : t.1.val = 0) (hu : u.1.val = 1)
    (x : l.1 = none ∨ l.1 = some t.1.val) (y : l.1 = none ∨ l.1 = some u.1.val) :
    H.X.space l = .global := by
  obtain ⟨a,l⟩ := l
  simp only [ht,hu] at x y
  rcases x with rfl|rfl
  · exact H.global_space l
  simp at y

theorem no_race
    (scan : ∀ ⦃l r p⦄, l ∈ Region.scan.word r p → ¬H.X.RaceAt l)
    (offsets : ∀ ⦃l r p⦄, l ∈ Region.offsets.word r p → ¬H.X.RaceAt l) :
    ¬ H.X.Race := by
  rintro ⟨l,race⟩
  obtain ⟨e,f,we,mem,ne,nf,hl,hm,diff,weak,ab,ba,_⟩ := id race
  have distinct := ne_of_conflict we ne diff weak
  obtain ⟨t,i,k,a,he,no,x⟩ := H.payload ne (.inr we) hl (.inr race)
  obtain ⟨u,j,n,b,hf,no',y⟩ := H.payload nf mem hm (.inr race)
  have := (H.coords t).1
  have := (H.coords u).1
  by_cases ht : t.1.val = 0
  · by_cases hu : u.1.val = 0
    · exact (E.together D.frame ht hu he no hf no' we hl hm).elim distinct ab
    have hu' : u.1.val = 1 := by omega
    exact ab (D.cross ht hu' he hf no' hm (heap H l ht hu' x y))
  have ht' : t.1.val = 1 := by omega
  by_cases hu : u.1.val = 0
  · exact ba (D.cross hu ht' hf he no hl (heap H l hu ht' y x))
  have hu' : u.1.val = 1 := by omega
  obtain ⟨rfl,h⟩ := D.memory ht' he no hl
  generalize sp : H.X.space l = s at h
  cases h with
  | store => exact (D.global_overlap E supply ht' hu' he no hf no' we hl hm sp).elim distinct ba
  | zero | inc => rw [In,Region.fp he] at hl; exact D.hist_safe hl race
  | total => rw [In,Region.fp he] at hl; exact scan hl race
  | offset => rw [In,Region.fp he] at hl; exact offsets hl race
  | _ => simp [Writes,acc?,he,Op.writes] at we

end Lachesis.Router.Cluster.Watch
