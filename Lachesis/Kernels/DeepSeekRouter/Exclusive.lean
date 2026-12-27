import Kernels.DeepSeekRouter.OwnRow
import Kernels.DeepSeekRouter.Final

/-! # A packed field or a scratch word is written once -/

namespace Lachesis.Router.Producer.Election
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t u : S.Thread} {i j k o p n m v w : Nat} {x y : Arr}
    {a : Access Location Empty .thread} {e f : H.E} {l : Location}
    {E : Election P} (F : Frame H)

include F in
theorem one_writer (ht : t.1.val = 0) (hu : u.1.val = 0)
    (dst : Emission (E.laneTrace t ht) i x o n v)
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨arrayBytes (S:=S) A.ℓ t x o n,.write .weak v⟩))
    (hf : H.X.ev f = .own u (u,j) k (.acc a)) (no : a.op.obj = false)
    (wf : H.X.Writes f) (hl : l ∈ spanBytes A.ℓ x o n) (hm : H.X.In f l) : e = f := by
  obtain ⟨rfl,other⟩ := E.data_at F hu hf no hm
  rw [global_of_mem H hl] at other
  cases other with
  | input => simp [Writes,acc?,hf,Op.writes] at wf
  | emit dst' =>
    rw [In,H.array_fp (dst'.bound H hu) hf] at hm
    obtain ⟨eq,off⟩ := Emission.owner H ht hu dst dst' hl hm
    have same := (H.overlap (dst.bound H ht) (dst'.bound H hu) hl hm).1
    subst u; cases same; cases off
    have pos := (dst.same dst').1
    subst j
    exact E.once F ht he hf

/- The cluster's lack of writes into a buffer on the completed path
is used here only for final observation. -/
include F in
theorem Wrote.final (post : E.Wrote x o n v)
    (clean : ∀ {u : S.Thread} {j k a} {f : H.E} {l}, u.1.val = 1 →
      H.X.ev f = .own u (u,j) k (.acc a) → a.op.obj = false → H.X.Writes f →
      H.X.In f l → l ∈ spanBytes A.ℓ x o n → False) :
    H.Stored x o n v := by
  obtain ⟨t,ht,i,e,dst,he⟩ := post
  have hw : H.X.Writes e := by simp [Writes,acc?,he,Op.writes]
  have fp := H.array_fp (dst.bound H ht) he
  refine ⟨dst.bound H ht,e,hw,fp,by rw [wv,acc?,he]; rfl,?_⟩
  rintro f wf ⟨l,hf,hl⟩ ne
  by_cases ni : H.X.IsInit f
  · exact H.ok.wf.co_init _ _ ni hw ⟨l,hf,hl⟩ ne
  rw [In,fp] at hl
  obtain ⟨u,j,k,a,ev,no,-⟩ := H.payload ni (.inr wf) hf
    (.inl (by rw [global_of_mem H hl]; decide))
  by_cases hu : u.1.val = 0
  · exact (ne (one_writer F ht hu dst he ev no wf hl hf).symm).elim
  have h := (H.coords u).1
  exact (clean (by omega) ev no wf hf hl).elim

end Lachesis.Router.Producer.Election
