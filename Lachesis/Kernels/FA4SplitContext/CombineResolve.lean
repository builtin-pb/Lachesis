import Kernels.FA4SplitContext.CombineBytes
import Kernels.DeepSeekRouter.Readback

/-! # Four-byte shared reads justified byte by byte -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Exec

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i off z : Nat} {e d : H.E} {v : Val}

structure SafeRead (H : History c S p f a) (e : H.E) : Prop where
  known : ∀ ⦃w l⦄, H.X.rf w l e → H.X.wv w ≠ .leftover
  order : ∀ ⦃w l⦄, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.In e l →
    H.X.Cause w e ∨ H.X.Cause e w

theorem latest {n : Nat}
    (ht : t.1.val = 2)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨localBytes t off n,.read .weak .ret v⟩))
    (write : H.X.Writes d) (ni : ¬H.X.IsInit d)
    (dest : ∀ l, H.X.In e l → H.X.In d l) (value : H.X.wv d ≠ .leftover)
    (cause : H.X.Cause d e)
    (only : ∀ w j, addr t.2.1.val j ∈ localBytes t off n →
      H.X.Writes w → ¬H.X.IsInit w → H.X.In w (addr t.2.1.val j) → ¬H.X.Cause e w →
        w = d ∨ H.X.Cause w d ∧ H.X.Cause w e) :
    SafeRead H e ∧ ∀ ⦃w l⦄, H.X.rf w l e → w = d := by
  have ne : d ≠ e := by
    rintro rfl
    simp [Exec.Writes,acc?,ev,Op.writes] at write
  have pick (w l) (wr : H.X.Writes w) (nz : ¬H.X.IsInit w) (hit : H.X.In w l)
      (rd : H.X.In e l) (no : ¬H.X.Cause e w) : w = d ∨ H.X.Cause w d ∧ H.X.Cause w e := by
    rw [In,fp ev] at rd
    obtain ⟨_,_,rfl⟩ := (member ht).mp rd
    exact only _ _ rd wr nz hit no
  have source (w l) (rf : H.X.rf w l e) : w = d := by
    obtain ⟨wr,_,ww,rd⟩ := H.ok.wf.rf_wf _ _ _ rf
    have atD := dest _ rd
    have nz : ¬H.X.IsInit w := fun init => H.ok.no_read_init rf init write atD ni ne cause
    rcases pick w l wr nz ww rd (H.ok.not_cause_rf rf) with eq|⟨prior,_⟩
    · exact eq
    by_contra neq
    exact H.ok.no_read_overwritten rf write atD (Ne.symm neq) ne cause
      (H.ok.co_of_cause wr write ⟨_,ww,atD⟩ neq prior)
  refine ⟨⟨fun w l rf => ?_,?_⟩,fun _ _ rf => source _ _ rf⟩
  · rw [source _ _ rf]
    exact value
  intro w l wr nz ww rd
  by_cases late : H.X.Cause e w
  · exact .inr late
  rcases pick w l wr nz ww rd late with rfl|⟨_,prior⟩
  · exact .inl cause
  exact .inl prior

theorem resolve (ht : t.1.val = 2)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨localBytes t off 4,.read .weak .ret v⟩))
    (fit : z < 2^32) (write : H.X.Writes d) (ni : ¬H.X.IsInit d)
    (dest : H.X.fp d = localBytes t off 4) (value : H.X.wv d = .num z)
    (cause : H.X.Cause d e)
    (only : ∀ w n, addr t.2.1.val n ∈ localBytes t off 4 →
      H.X.Writes w → ¬H.X.IsInit w → H.X.In w (addr t.2.1.val n) → ¬H.X.Cause e w →
        w = d ∨ H.X.Cause w d ∧ H.X.Cause w e) :
    v = .num z ∧ SafeRead H e := by
  have read : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  have ret : H.X.rv e = v := by rw [rv,acc?,ev]; rfl
  obtain ⟨safe,seen⟩ := latest ht ev write ni
    (fun l hit => by rwa [In,dest,← fp ev]) (by simp [value]) cause only
  refine ⟨?_,safe⟩
  rw [← ret]
  apply Router.from_words H.ok read (fp ev) (fun _ hit => bits8 H ht hit) (by
    simpa only [localBytes,List.length_map,List.length_range] using fit)
  intro w l rf
  obtain rfl := seen rf
  exact ⟨dest,value⟩

end Lachesis.FA4SplitContext.Combine.Shared
