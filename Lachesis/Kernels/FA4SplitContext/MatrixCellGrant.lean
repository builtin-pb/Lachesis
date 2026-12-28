import Kernels.FA4SplitContext.MatrixCellGraph
import Proofs.Kit.Matrix.Handoff

/-! # From the allocator to a single-cell read through the first barrier 2 -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x row col : Nat} {e d w : H.E} {v : Val}

theorem load_info (F : Frame H)
    (he : H.X.ev e = .unit d ⟨[(some 1,.cell x row col)],.read .weak (.feed .tmem) v⟩) :
    Issuance H d x ∧ row < 128 ∧ col < 512 := by
  have mem : H.X.In e (some 1,.cell x row col) := by rw [In,fp_unit he]; exact .head _
  exact (unit_cell F he mem).2 v rfl

private theorem cell_address (S : Launches) {k : Nat} {x : Nat} (pos : 0 < k) :
    S.host.address (cells x 0 k) = some 0 := by
  unfold cells
  have mem : Loc.cell x 0 0 ∈ rectangle x 0 128 k :=
    cell_rectangle.mpr ⟨rfl,by decide,Nat.zero_le _,by omega⟩
  generalize eq : rectangle x 0 128 k = ls at mem ⊢
  cases ls with
  | nil => contradiction
  | cons l ls =>
    obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp (show l ∈ rectangle x 0 128 k by rw [eq]; exact .head _)
    rfl

private theorem touches {t : S.Thread} {m k b : Nat} (hi : col < k) (lo : row < 128)
    (given : H.X.ev w = .own t (t,m) 3
      (.acc ⟨cells x 0 k,.rmw .weak (.alloc b 16) none v⟩)) :
    H.X.In w (some 1,.cell x row col) ∧ H.X.address w = some 0 := by
  constructor
  · rw [In,fp_own given]
    apply List.mem_map.mpr
    refine ⟨(some 1,.cell x row col),?_,rfl⟩
    exact List.mem_map_of_mem (f:=(some 1,·)) (cell_rectangle.mpr ⟨rfl,lo,Nat.zero_le _,by omega⟩)
  · rw [address,given]
    exact cell_address S (Nat.zero_lt_of_lt hi)

theorem granted (F : Frame H)
    (he : H.X.ev e = .unit d ⟨[(some 1,.cell x row col)],.read .weak (.feed .tmem) v⟩)
    (rf : H.X.rf w (some 1,.cell x row col) e) : ¬H.X.IsInit w := by
  obtain ⟨⟨u,n,r,s,ht,rfl,hot,track,ev,hr,_,_⟩,lo,hi⟩ := load_info F he
  obtain ⟨i,lt,j,ji,hit,fence⟩ := track.started hot.1
  have visible := H.visible_before ev lt fence
  obtain ⟨z,fz⟩ := visible (k:=0) (j:=0) rfl
  obtain ⟨s',u',w',record,_,_⟩ := id hit
  have early := H.visible_before ev (ji.trans lt) record
  obtain ⟨_,start⟩ := early (k:=0) (j:=0) rfl
  have site := Gate.located F ht start hit
  obtain ⟨_,_,ha,hq⟩ := site.raw rfl
  obtain ⟨a',arr⟩ := H.earlier ev (.inl (ji.trans lt)) ha
  obtain ⟨q,wait⟩ := H.earlier ev (.inl (ji.trans lt)) hq
  obtain ⟨t,l,g,b,num,grant,ca,_⟩ := published_before F site arr wait
  obtain ⟨y,given⟩ := grant.given
  have ne : g ≠ e := by rintro rfl; rw [he] at given; cases given
  have path : H.X.BasePath q d := path_after fz (H.po wait fz (.inl ji)) (H.po fz ev (.inl lt))
    (by rw [tcgen05,ev]; rfl) (by rw [Exec.allocator,tcgen05,acc?,wait]; rfl)
  have edge : H.X.BasePath d e := IssueEdge.base ⟨by rw [obj,acc?,he]; rfl,by rw [issueOf,he]⟩
  obtain ⟨hit,addr⟩ := touches hi lo given
  have cause := (ca.path (path.trans edge)).on_cell hit (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    (by simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]; rfl) ne
    (by intro a; rw [operand?,acc?,given]; nofun) (by intro a; rw [operand?,acc?,he]; nofun)
    (by rw [proxy,given]; nofun)
    (by simp [proxy,he,Op.operand?,H.graph.space]; split <;> nofun)
    (by rw [addr,address,he]; rfl)
  exact fun init => H.ok.no_read_init rf init (by rw [Writes,acc?,given];rfl)
    hit (not_init_own given) ne cause

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.granted
