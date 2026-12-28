import Kernels.FA4Backward.Main.LoadReadOrder

/-! # Extracting a statistic from a bulk read

As in Post.Bytes, for each physical byte identify read-from with
the last write in coherence order. The width of a sample is four
bytes. All samples must have numeric final contents to exclude the
object alternative for the entire transaction. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {r : H.E} {g : Place} {ℓ : KLaunch}
    {j b a : Nat} {ls ws : List Loc} {value : Nat → Nat}

private theorem last (hr : H.X.Reads r) (no : ¬H.X.Writes r)
    (seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w r → H.X.Cause w r)
    (hit : H.X.In r g) (s : H.E) :
    H.X.rf s g r ↔ H.X.Writes s ∧ H.X.In s g ∧
      ∀ w, H.X.Writes w → H.X.In w g → ¬H.X.co s w := by
  have latest (u) (rf : H.X.rf u g r) (w) (hw : H.X.Writes w) (hl : H.X.In w g) :
      ¬H.X.co u w := by
    obtain ⟨wr,_,hu,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    intro co
    have ne : w ≠ u := by rintro rfl; exact H.ok.wf.co_irrefl _ co
    by_cases init : H.X.IsInit w
    · exact H.ok.co_cycle co (H.ok.wf.co_init _ _ init wr ⟨g,hl,hu⟩ ne)
    exact H.ok.no_read_overwritten rf hw hl ne (by rintro rfl; contradiction)
      (seen w hw init ⟨g,hl,hit⟩) co
  constructor
  · intro rf
    obtain ⟨wr,_,hs,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    exact ⟨wr,hs,latest _ rf⟩
  rintro ⟨wr,hs,end_⟩
  obtain ⟨u,rf⟩ := H.ok.wf.rf_total _ g hr hit
  obtain ⟨hw,_,hu,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_cases eq : s = u
  · rwa [eq]
  rcases H.ok.wf.co_total s u wr hw ⟨g,hs,hu⟩ eq with co|co
  · exact (end_ u hw hu co).elim
  exact (latest _ rf s wr hs co).elim

private theorem byte (all : bytesAt ℓ a 512 = some ls)
    (sub : bytesAt ℓ (a+4*j) 4 = some ws) (hj : j < 128) (hb : b < 4) :
    (ws.map ((none : Option Nat),·))[b]? = (ls.map (none,·))[4*j+b]? := by
  have e := (mapM_getElem? all).2 (4*j+b)
  have f := (mapM_getElem? sub).2 b
  rw [List.getElem?_range (by omega : 4*j+b < 512),Option.bind_some] at e
  rw [List.getElem?_range hb,Option.bind_some,Nat.add_assoc] at f
  rw [List.getElem?_map,List.getElem?_map,← e,← f]

private theorem length {n : Nat} (sub : bytesAt ℓ a n = some ws) :
    (ws.map ((none : Option Nat),·)).length = n := by
  rw [List.length_map]
  exact (mapM_getElem? sub).1.trans List.length_range

private theorem width (H : History S) (ws : List Loc) :
    ∀ b ∈ ws.map ((none : Option Nat),·), (H.X.space b).bits = 8 := by
  intro b hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  rw [H.graph.space]; rfl

private theorem part (z : Nat) (hb : b < 4) :
    (Val.num (bits z (32*j) 32)).part 8 b = (Val.num z).part 8 (4*j+b) := by
  rw [Val.part,Val.part]
  unfold bits
  rw [bits_mod _ 32 (8*b) 8 (by omega),Nat.div_div_eq_div_mul,← pow_add,
    show 32*j + 8*b = 8*(4*j+b) by omega]

theorem final_part (all : bytesAt ℓ a 512 = some ls)
    (fp : H.X.fp r = ls.map (none,·)) (hr : H.X.Reads r) (no : ¬H.X.Writes r)
    (seen : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.Overlap w r → H.X.Cause w r)
    (fin : ∀ j < 128, Final ℓ H.X (a+4*j) 4 (value j)) (hj : j < 128) :
    (H.X.rv r).part 32 j = some (value j) := by
  rcases H.ok.wf.rv_wf _ hr with ⟨obj,w,g,rf,eq⟩ | ⟨⟨z,rv,_⟩,parts⟩
  · have mem := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    have last_ := (last hr no seen mem _).mp rf
    rw [In,fp] at mem
    obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp mem
    have lim := (List.getElem?_eq_some_iff.mp hd).1
    rw [length all] at lim
    have valid : d/4 < 128 := by omega
    obtain ⟨ws,sub,ends⟩ := fin (d/4) valid
    have pos := byte all sub valid (by omega : d%4 < 4)
    rw [show 4*(d/4)+d%4 = d by omega,hd] at pos
    rcases (ends _).mpr rfl with ⟨bad,_⟩ | ⟨_,digits⟩
    · cases bad
    have clear := (digits w g ⟨List.mem_of_getElem? pos,last_⟩).1
    rw [eq,clear] at obj
    cases obj
  rw [rv,Val.part]
  apply congrArg some
  obtain ⟨ws,sub,ends⟩ := fin j hj
  apply (ends _).mp
  refine .inr ⟨⟨_,rfl,?_⟩,?_⟩
  · rw [width_sum (width H ws),length sub]
    exact Nat.mod_lt _ (by decide)
  rintro s g ⟨mem,src⟩
  have pos {i : Nat} (hi : (ws.map ((none : Option Nat),·))[i]? = some g) :
      (H.X.fp r)[4*j+i]? = some g := by
    have small := (List.getElem?_eq_some_iff.mp hi).1
    rw [length sub] at small
    rwa [fp,← byte all sub hj small]
  have hit : H.X.In r g := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact List.mem_of_getElem? (pos hi)
  obtain ⟨num,agree⟩ := parts s g ((last hr no seen hit _).mpr src)
  refine ⟨num,?_⟩
  intro i p b hi hp hb
  have small := (List.getElem?_eq_some_iff.mp hi).1
  rw [length sub] at small
  have eq := agree (4*j+i) p b (pos hi) hp hb
  rw [rv,width H ws _ mem] at eq
  rw [width H ws _ mem,part z small]
  exact eq

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.final_part
