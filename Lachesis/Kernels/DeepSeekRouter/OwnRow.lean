import Kernels.DeepSeekRouter.Posting

/-! # Within the producer grid, overlapping accesses with a writer
are either the same write or a publication followed by a read. -/

namespace Lachesis.Router.Producer.Election
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t u : S.Thread} {i j k n m v : Nat}
    {a b : Access Location Empty .thread} {e f : H.E} {l : Location}
    (E : Election P) (F : Frame H)

include E F in
theorem local_defined (ht : t.1.val = 0)
    (he : H.X.ev e = .own t (t,i) k (.acc a)) (no : a.op.obj = false)
    (rf : H.X.rf f l e) (loc : H.X.space l = .local) : ¬ H.X.IsInit f := by
  obtain ⟨_,rd,_,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨rfl,h⟩ := E.data_at F ht he no hl
  rw [loc] at h
  cases h with
  | save => simp [Reads,acc?,he,Op.reads] at rd
  | restore z lt =>
    let d := E.laneTrace t ht
    let j := savedAt (d.detail z).groups (Trace.start g A.ℓ t) (lane t)
    let v := stored (d.detail z) (lane t)
    have prev := (d.before_read z lt).2
    have hit := ((E.path t ht).path.record (d.has_save z _ lt)).2.2
    obtain ⟨w,hw⟩ := H.earlier he (m:=j) (n:=0) (j:=0)
      (z:=.acc ⟨localWord (S:=S) t (lane t),.write .weak v⟩) (.inl prev)
      (by rw [ownAt,(P t).agree _ (prev.trans (E.ordinary F ht he rfl).1),hit]; rfl)
    have ca := H.ok.po_acc_cause (H.po hw he (.inl prev)) hw he (by rw [proxy,hw])
      (by rw [proxy,he]) (by rw [Exec.address,Exec.address,hw,he]; rfl)
    intro ini
    refine H.ok.no_read_init rf ini ?_ ?_ (not_init_own hw) ?_ ca
    · simp [Writes,acc?,hw,Op.writes]
    · rwa [In,local_fp hw,← local_fp he,← In]
    · rintro rfl; simp [Reads,acc?,hw,Op.reads] at rd

include E F in
theorem together (ht : t.1.val = 0) (hu : u.1.val = 0)
    (he : H.X.ev e = .own t (t,i) k (.acc a)) (no : a.op.obj = false)
    (hf : H.X.ev f = .own u (u,j) m (.acc b)) (no' : b.op.obj = false)
    (we : H.X.Writes e) (hl : H.X.In e l) (hm : H.X.In f l) :
    e = f ∨ H.X.Cause e f := by
  obtain ⟨rfl,x⟩ := E.data_at F ht he no hl
  obtain ⟨rfl,y⟩ := E.data_at F hu hf no' hm
  generalize H.X.space l = sp at x y
  cases x with
  | emit dst =>
    rw [In,H.array_fp (dst.bound H ht) he] at hl
    cases y with
    | input _ _ _ _ _ hx bound =>
      rw [In,H.array_fp bound hf] at hm
      obtain ⟨rfl,_⟩ := H.overlap (dst.bound H ht) bound hl hm
      rcases dst.output with rfl|rfl|rfl <;> rcases hx with h|h <;> cases h
    | emit dst' =>
      rw [In,H.array_fp (dst'.bound H hu) hf] at hm
      have eq := (H.overlap (dst.bound H ht) (dst'.bound H hu) hl hm).1
      obtain ⟨tu,off⟩ := Emission.owner H ht hu dst dst' hl hm
      subst u
      cases eq; cases off
      have pos := (dst.same dst').1
      subst j
      exact .inl (E.once F ht he hf)
  | post pub =>
    rw [In,shared_fp he] at hl
    cases y with
    | post => exact .inl (E.unique_post F ht pub he hl
        (by simp [Writes,acc?,hf,Op.writes]) (not_init_own hf) hm)
    | take _ _ _ after =>
      rw [In,shared_fp hf] at hm
      obtain ⟨_,rowEq,rfl⟩ := shared_inj H ht hl hm
      exact .inr (E.order F ht hu rowEq pub after he hf)
  | save z n hn =>
    rw [In,local_fp he] at hl
    cases y with
    | save =>
      rw [In,local_fp hf] at hm
      obtain ⟨eq,rfl⟩ := local_eq hl hm
      subst u
      exact .inl (E.once F ht he hf)
    | restore =>
      rw [In,local_fp hf] at hm
      obtain ⟨eq,idx⟩ := local_eq hl hm
      subst u
      subst n
      have prev := ((E.laneTrace t ht).before_read z hn).2
      exact .inr (H.ok.po_acc_cause (H.po he hf (.inl prev)) he hf (by rw [proxy,he])
        (by rw [proxy,hf]) (by rw [Exec.address,Exec.address,he,hf]; rfl))
  | _ => simp [Writes,acc?,he,Op.writes] at we

end Lachesis.Router.Producer.Election
#print axioms Lachesis.Router.Producer.Election.together
