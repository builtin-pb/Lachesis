import Kernels.TopkMask.RangeLocation

/-! # The key read in a histogram pass

Passing the first barrier forces all lanes to take the selection
branch and issue their staging stores. The writer found by vector
coverage is the last writer for this word up to the scalar read. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {t u : S.Thread}
    {i j b n o k d p pc : Nat} {e f : H.E} {v : Val}

private theorem Stage.Wrote.at_read {T : ∀ t, H.Trace t}
    (w : Stage.Wrote T i f u j b) (clean : ¬H.X.Failed)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,.read .weak .ret v⟩))
    (al : o%4 = 0) (overlap : H.X.Overlap f e) :
    ∃ a m, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
      H.X.ev f = .own u (u,a) 0 (.acc ⟨Lane.sharedWord u o,.write .weak m⟩) ∧
      ¬H.barAt u a ∧ H.barIndex u a = Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i := by
  obtain ⟨l,hl,hr⟩ := overlap
  rw [In,w.fp,Stage.word] at hl
  rw [In,History.shared_fp he] at hr
  obtain ⟨hk,hc,rfl⟩ := Lane.shared_overlap (by omega) al hl hr
  obtain ⟨no,time⟩ := w.clock clean
  exact ⟨_,_,hk,hc,w.event,no,time.trans (Radix.same_start i hk hc)⟩

namespace Radix.Row
variable (T : ∀ t, H.Trace t) {r : Row (T t) i}

private theorem same_row (r : Row (T t) i) (clean : ¬H.X.Failed)
    {x : Ev (Option Nat × Loc)} (he : H.X.ev e = .own t (t,n) k x)
    (lt : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i < H.barIndex t n)
    (hk : u.1 = t.1) (hc : u.2.1.val = t.2.1.val) :
    Nonempty (Row (T u) i) := by
  obtain ⟨a⟩ := (T t).reached he rfl rfl lt
  have ord := r.ordinary
  rw [((T t).value r.live (a.limits clean r.live le_rfl)).2] at ord
  have valid := (T t).seq.valid_at r.live
  have live : i < (T u).seq.count := by
    rw [(T u).seq.valid_iff,assigned,hc]
    exact (congrArg (fun κ : Fin S.launches.length =>
      row S.launches[κ].ℓ (t.2.1.val/3) i < rows S.launches[κ].ℓ) hk).mpr valid
  rw [←same_start i hk hc] at lt
  obtain ⟨a⟩ := (T u).reached he hk hc lt
  apply Row.exists_of _ live
  rw [((T u).value live (a.limits clean live le_rfl)).2,hc]
  rw [congrArg (fun κ : Fin S.launches.length =>
    Sites.ordinary S.launches[κ].ℓ (t.2.1.val/3) i) hk]
  exact ord

private theorem read_key (h : r.Uses (2080+4*cursor 1 t.2.2.val j) e (.read .weak .ret v))
    (clean : ¬H.X.Failed) (hj : j < Lane.countVisits t) :
    v = .num (key (logit S.launches[t.1].ℓ (assigned t i)
      (t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 1 t.2.2.val j))) := by
  obtain ⟨a,m,read,no,lo,hi⟩ := h.location clean
  obtain ⟨u,hk,hc,s,hs,b,hb,same,col⟩ := H.key_owner t hj
  obtain ⟨other⟩ := same_row T r clean read lo hk hc
  have early := lo
  rw [←same_start i hk hc] at early
  obtain ⟨arr⟩ := (T u).reached read hk hc early
  obtain ⟨f,w,_⟩ := Stage.wrote_before_bar arr clean other.live le_rfl other.stage_eq hs hb
  have overlap : H.X.Overlap f e := by
    unfold Overlap In
    rw [w.fp,same,History.shared_fp read]
    exact ⟨_,List.mem_cons_self,List.mem_cons_self⟩
  obtain ⟨_,_,_,_,write,quiet,time⟩ := w.at_read clean read (by omega) overlap
  have cause := History.shared_order write read hk hc (time.trans_lt lo) quiet
  refine (H.key_source (j := j) read w same cause
    (History.key_writer T clean read (by omega)) ?_).trans ?_
  · intro g i' v' s' b' wr touch
    obtain ⟨_,_,hl,hu,ev,nb,ord⟩ := wr.at_read clean read (by omega) touch
    constructor
    · intro lt
      exact History.shared_order ev write (hl.trans hk.symm) (hu.trans hc.symm)
        (by rw [ord,time]; exact Sites.start_strict _ _ lt) nb
    · intro gt
      exact History.shared_order read ev hl.symm hu.symm
        (hi.trans_le ((Sites.start_strict _ _).monotone gt |>.trans_eq ord.symm)) no
  · have rowEq : assigned u i = assigned t i := by
      unfold assigned
      rw [hc]
      exact congrArg (fun κ : Fin S.launches.length => row S.launches[κ].ℓ (t.2.1.val/3) i) hk
    rw [rowEq,col]
    exact congrArg (fun κ : Fin S.launches.length =>
      Val.num (key (logit S.launches[κ].ℓ (assigned t i)
        (t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 1 t.2.2.val j)))) hk

theorem At.key_value (a : r.At d p pc e (.acc ⟨Lane.keyWord t j,.read .weak .ret v⟩))
    (clean : ¬H.X.Failed) (hj : j < Lane.countVisits t) :
    v = .num (key (logit S.launches[t.1].ℓ (assigned t i)
      (t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 1 t.2.2.val j))) :=
  read_key T (r := r) (.inr (.inl ⟨d,p,pc,⟨a⟩⟩)) clean hj

end Radix.Row
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Radix.Row.At.key_value
