import Kernels.SparseAttention.SafetySteps

/-! # Initializing a query slice, a score, or half the output -/

namespace Lachesis.SparseAttention.Safety.Region
open Front

variable {k : KLaunch} {t : Thread k} {x : Region} {q : Tree}
    {i j c r p s u e n : Nat} {xs : List Nat}

private theorem fresh {m : Mma} {f as bs ds p a} (hz : m.accumulate = false) :
    ¬acc (Layout.record m f as bs ds p a) := by
  rintro ⟨st,hs,y,hy,tag⟩
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hy with read|write
  · obtain ⟨⟨⟨fp,op⟩,j⟩,hj,rfl⟩ := List.mem_map.mp read
    have h : (fp,op) ∈ inputFP m.aTmem m.accumulate as bs ds := List.fst_mem_of_mem_zipIdx hj
    change some op = some AsyncOperand.acc at tag
    cases tag
    cases b : m.aTmem <;> simp [inputFP,b,hz] at h
  · obtain rfl := List.mem_singleton.mp write
    cases tag

private theorem writes {m : Mma} {f as bs ds p a} (op : m.issue = x.writer)
    (inside : ∀ h < 128, ∀ z, x.columns z → Loc.cell c h z ∈ ds) :
    x.covers c (Layout.record m f as bs ds p a) := by
  unfold Layout.record
  dsimp only
  rw [op]
  let n := (inputFP m.aTmem m.accumulate as bs ds).length
  refine ⟨_,(inputFP m.aTmem m.accumulate as bs ds).length,
    .write .weak (Layout.written m f ((List.range n).map (p.unit 0)) a),ds,rfl,?_,inside,rfl,rfl⟩
  · simp only [List.getElem?_append,List.length_map,List.length_zipIdx,
      ite_eq_right (lt_irrefl _),Nat.sub_self,List.getElem?_cons_zero] <;> rfl

private theorem scoreStart : PriorWrite .score c (Tree.qk c s 0 q) := by
  refine .step ?_ ?_
  · rintro _ v p _ rfl ⟨_,a|a⟩
    · exact fresh rfl a.2
    · cases a.1
  rintro _ v p _ rfl no
  refine (no (writes rfl ?_)).elim
  intro h lo z col
  exact (Layout.mem_dst (.inl rfl)).mpr (cell_rectangle.mpr ⟨rfl,lo,col⟩)

private theorem valueStart : PriorWrite (.value u) c (Tree.pv c s u 0 false q) := by
  refine .step ?_ ?_
  · rintro _ v p _ rfl ⟨_,a|a⟩
    · exact fresh rfl a.2
    · cases a.1
  rintro _ v p _ rfl no
  refine (no (writes rfl ?_)).elim
  intro h lo z col
  exact (Layout.mem_dst (.inr rfl)).mpr (cell_rectangle.mpr ⟨rfl,lo,col⟩)

private theorem other (more : PriorWrite (.value u) c q) :
    PriorWrite (.value u) c (Tree.pv c s 0 0 false q) := by
  refine .step ?_ (fun _ _ _ _ _ _ => more)
  rintro _ v p _ rfl ⟨_,a|a⟩
  · exact fresh rfl a.2
  · cases a.1

private theorem values (hu : u < 2) :
    PriorWrite (.value u) c (Tree.valuesTile c s e false q) := by
  refine wait (fence (fence ?_))
  rw [show List.range 4 = 0::1::2::3::[] from rfl,List.foldr_cons]
  rcases u with _|_|u
  · exact valueStart
  · exact other valueStart
  · omega

private theorem qk (more : PriorWrite (.value u) c q) :
    PriorWrite (.value u) c (Tree.qk c s i q) := by
  refine .step ?_ (fun _ _ _ _ _ _ => more)
  rintro _ v p _ rfl ⟨_,a|a⟩
  · have bad : some [@Ev.issue Loc (.mma 400 (64,128) true)] =
        some [@Ev.issue Loc (.mma (128*u) (64,256) true)] := a.1
    simp at bad
  · cases a.1

private theorem keys (more : PriorWrite (.value u) c q) :
    PriorWrite (.value u) c (Tree.keyBlock c s e i q) :=
  arrive (wait (fence (batch (fun _ _ _ => qk) more)))

private theorem scores (more : PriorWrite (.value u) c q) :
    PriorWrite (.value u) c (Tree.scores c p i j q) := by
  have body : PriorWrite (.value u) c (Tree.keys c (i%3) (i/3) q) :=
    keys (keys (commit (.inr ⟨by nofun,by omega⟩) more))
  refine wait (fence (wait (fence (fence (fence (qk (qk (commit
    (.inr ⟨by nofun,by decide⟩) ?_))))))))
  split
  · exact wait body
  · exact body

theorem query_ready (hw : Progress.Issuer t) (jobs : Jobs k t.1 xs) (hi : i < 18) :
    PriorWrite (.query i) t.1 (Tree.program t xs) :=
  program hw jobs fun _ => length (loaded (queryStart hi))

theorem score_ready (hw : Progress.Issuer t) (jobs : Jobs k t.1 xs) :
    PriorWrite .score t.1 (Tree.program t xs) := by
  refine program hw jobs fun q => length (loaded (staged ?_))
  have := two_le_tiles k t.1
  rw [show tiles k t.1 = (tiles k t.1-1)+1 by omega,Tree.turns]
  exact wait (fence (wait (fence (fence (fence scoreStart)))))

theorem value_ready (hw : Progress.Issuer t) (jobs : Jobs k t.1 xs) (hu : u < 2) :
    PriorWrite (.value u) t.1 (Tree.program t xs) := by
  refine program hw jobs fun q => length (loaded (staged ?_))
  have := two_le_tiles k t.1
  rw [show tiles k t.1 = (tiles k t.1-2)+1+1 by omega,Tree.turns]
  refine scores ?_
  rw [Tree.products,ite_eq_left rfl,Tree.turns]
  refine scores ?_
  rw [Tree.products,ite_eq_right (by decide)]
  exact values hu

end Lachesis.SparseAttention.Safety.Region
#print axioms Lachesis.SparseAttention.Safety.Region.value_ready
