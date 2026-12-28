import Kernels.FA4SplitContext.CombinePublished
import Kernels.FA4SplitContext.PrepareVisible

/-! # A load covered by a publication has the value of that publication

For a published word, any read that takes all bytes from non-initial
writes sees exactly the final bytes. This works even if they arise from
several writes and uses the model's Returns relation in both places.
-/

namespace Lachesis.FA4SplitContext
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched}

theorem Once.sources {E I} {X : Exec (ids I (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {k : KLaunch} {who addr n v r ls}
    (once : Once k X who addr n v) (ok : X.Admitted)
    (bytes : bytesAt k addr n = some ls)
    (seen : ∀ l ∈ ls.map (none,·), ∃ w, X.rf w l r ∧ ¬X.IsInit w) :
    (fun w l => l ∈ ls.map (none,·) ∧ X.rf w l r) = (fun w l =>
      l ∈ ls.map (none,·) ∧ X.Writes w ∧ X.In w l ∧ ∀ e, X.Writes e → X.In e l → ¬X.co w e) := by
  obtain ⟨zs,eq,_,only⟩ := once
  have same : zs = ls := Option.some.inj (eq.symm.trans bytes)
  subst zs
  funext w l
  apply propext
  by_cases mem : l ∈ ls.map (none,·)
  · obtain ⟨z,fromZ,noninitial⟩ := seen l mem
    have atZ := (ok.wf.rf_wf z l r fromZ).2.2.1
    have writes := (ok.wf.rf_wf z l r fromZ).1
    have onlyZ : ∀ u, X.Writes u → ¬X.IsInit u → X.In u l → u = z := by
      have loc := mem
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp loc
      obtain ⟨_,_,_,_,_,one⟩ := only g hg
      exact fun u wu ni hu => (one u wu ni hu).trans (one z writes noninitial atZ).symm
    constructor
    · rintro ⟨_,rf⟩
      have same := ok.wf.rf_unique w z l r rf fromZ
      subst z
      refine ⟨mem,writes,atZ,?_⟩
      intro e we he co
      by_cases init : X.IsInit e
      · exact ok.co_cycle co (ok.wf.co_init e w init writes ⟨l,he,atZ⟩
          (fun h => noninitial (h ▸ init)))
      exact ok.wf.co_irrefl _ ((onlyZ e we init he) ▸ co)
    · rintro ⟨_,ww,hw,end_⟩
      by_cases init : X.IsInit w
      · exact (end_ z writes atZ (ok.wf.co_init w z init writes ⟨l,hw,atZ⟩
          (fun h => noninitial (h ▸ init)))).elim
      exact ⟨mem,(onlyZ w ww init hw).symm ▸ fromZ⟩
  · exact iff_of_false (fun h => mem h.1) (fun h => mem h.1)

theorem Once.read {E I} {X : Exec (ids I (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {k : KLaunch} {who addr n v r ls}
    (once : Once k X who addr n v) (ok : X.Admitted)
    (bytes : bytesAt k addr n = some ls) (rd : X.Reads r)
    (fp : X.fp r = ls.map (none,·))
    (seen : ∀ l, X.In r l → ∃ w, X.rf w l r ∧ ¬X.IsInit w) :
    X.rv r = .num v := by
  have keep : (fun w l => X.rf w l r) = (fun w l => l ∈ ls.map (none,·) ∧ X.rf w l r) := by
    funext w l
    apply propext
    exact ⟨fun rf => ⟨fp ▸ (show l ∈ X.fp r from (ok.wf.rf_wf _ _ _ rf).2.2.2),rf⟩,And.right⟩
  have sets := once.sources ok bytes (r:=r) (by rw [← fp]; exact seen)
  obtain ⟨zs,eq,last,_⟩ := once
  have same : zs = ls := Option.some.inj (eq.symm.trans bytes)
  subst zs
  have val := ok.wf.rv_wf r rd
  rw [keep,sets,fp] at val
  rcases val with ⟨obj,w,l,source,eq⟩ | ⟨⟨num,value,fits⟩,parts⟩
  · have saved := (last v).mpr rfl
    rcases saved with ⟨bad,_⟩|⟨_,read⟩
    · cases bad
    rw [eq,(read w l source).1] at obj
    cases obj
  · have final := (last num).mp (.inr ⟨⟨num,rfl,fits⟩,value ▸ parts⟩)
    exact value.trans (congrArg Val.num final)

namespace History
variable (H : History c S p f a)

include H in
theorem count_value {t : S.Thread} {y : H.E} {q k v b d}
    (hb : b < c.batch)
    (rd : H.X.ev y = .own t q k (.acc ⟨Combine.source c p.ℓ .counts (4*b) 4,.read .weak .ret v⟩))
    (ht : t.1.val = 2)
    (once : Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 d)
    (store : ∀ l, H.X.In y l → ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    v = .num d := by
  have bound : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
  have bs := H.bytes .counts bound
  have prev : bytesAt f.ℓ (c.base .counts+4*b) 4 = some (arrayBytes c p.ℓ .counts (4*b) 4) := by
    simpa only [bytesAt,KLaunch.allocLoc,H.contract.same.1] using bs
  have fp : H.X.fp y = (arrayBytes c p.ℓ .counts (4*b) 4).map (none,·) := by
    rw [fp_own rd]
    exact H.heap_names (i:=2) (by simp [H.launches]) (fun _ => bytesAt.heap bs)
  have value := once.read H.ok prev (r:=y) (by simp [Reads,acc?,rd,Op.reads]) fp
    (fun l atY => by
      obtain ⟨z,rf,hz,_⟩ := (H.count_byte hb rd ht atY once (store l atY)).2
      exact ⟨z,rf,hz⟩)
  simpa [rv,acc?,rd,Op.rv?] using value

end History
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.History.count_value
