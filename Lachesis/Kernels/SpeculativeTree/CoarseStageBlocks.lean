import Kernels.SpeculativeTree.CoarseStageAddr
import Kernels.SpeculativeTree.CoarseStageRead

/-! # The four unrollings of the sum loop

The address register in the 16-wide group points 8 words ahead. All
four unrollings carry the same prefix and read in increasing order. -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j c counter : Nat} {rs : List (Nat × Record)}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def group16 (x : Batch) (t : S.Thread) (c a counter : Nat) : Regs :=
  [(116,pref x t.2.1.val a),(117,x.chunks%16),(119,c),(121,1068+4*c),(123,counter)] ++ common x t

include H ht ok lead in
theorem block16 (hc : c+16 ≤ (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 162 1 (group16 (calls (t.1.val/3)) t c c counter) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0)) :
    let x := calls (t.1.val/3)
    ∃ rs', T.Walk k (j+32) 194 1 (group16 x t c (c+16) counter) rs' ∧
      rs'.map Prod.snd = (List.range (c+16)).map (fetched x t 0) := by
  have hm := (H.inputs t.1).width.2.2
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c) (p:=116) (d:=125) (l:=124)
    (a:=.disp 121 32 (-32)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+1) (p:=125) (d:=127) (l:=126)
    (a:=.disp 121 32 (-28)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+2) (p:=127) (d:=129) (l:=128)
    (a:=.disp 121 32 (-24)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+3) (p:=129) (d:=131) (l:=130)
    (a:=.disp 121 32 (-20)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+4) (p:=131) (d:=133) (l:=132)
    (a:=.disp 121 32 (-16)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+5) (p:=133) (d:=135) (l:=134)
    (a:=.disp 121 32 (-12)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+6) (p:=135) (d:=137) (l:=136)
    (a:=.disp 121 32 (-8)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+7) (p:=137) (d:=139) (l:=138)
    (a:=.disp 121 32 (-4)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+8) (p:=139) (d:=141) (l:=140)
    (a:=.disp 121 32 (0)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+9) (p:=141) (d:=143) (l:=142)
    (a:=.disp 121 32 (4)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+10) (p:=143) (d:=145) (l:=144)
    (a:=.disp 121 32 (8)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+11) (p:=145) (d:=147) (l:=146)
    (a:=.disp 121 32 (12)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+12) (p:=147) (d:=149) (l:=148)
    (a:=.disp 121 32 (16)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+13) (p:=149) (d:=151) (l:=150)
    (a:=.disp 121 32 (20)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+14) (p:=151) (d:=153) (l:=152)
    (a:=.disp 121 32 (24)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+15) (p:=153) (d:=116) (l:=154)
    (a:=.disp 121 32 (28)) P rfl rfl rfl
    (disp32 (p:=1068+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  refine ⟨_,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
  simp only [List.map_append,List.map_cons,List.map_nil,prev]
  change _ = (List.range (c+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1)).map _
  simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]

def group8 (x : Batch) (t : S.Thread) (c a : Nat) : Regs :=
  [(116,pref x t.2.1.val a),(157,x.chunks%8),(119,c),(161,1036+4*c)] ++ common x t

include H ht ok lead in
theorem block8 (hc : c+8 ≤ (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 207 1 (group8 (calls (t.1.val/3)) t c c) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0)) :
    let x := calls (t.1.val/3)
    ∃ rs', T.Walk k (j+16) 223 1 (group8 x t c (c+8)) rs' ∧
      rs'.map Prod.snd = (List.range (c+8)).map (fetched x t 0) := by
  have hm := (H.inputs t.1).width.2.2
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c) (p:=116) (d:=163) (l:=162)
    (a:=.disp 161 32 (0)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+1) (p:=163) (d:=165) (l:=164)
    (a:=.disp 161 32 (4)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+2) (p:=165) (d:=167) (l:=166)
    (a:=.disp 161 32 (8)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+3) (p:=167) (d:=169) (l:=168)
    (a:=.disp 161 32 (12)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+4) (p:=169) (d:=171) (l:=170)
    (a:=.disp 161 32 (16)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+5) (p:=171) (d:=173) (l:=172)
    (a:=.disp 161 32 (20)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+6) (p:=173) (d:=175) (l:=174)
    (a:=.disp 161 32 (24)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+7) (p:=175) (d:=116) (l:=176)
    (a:=.disp 161 32 (28)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  refine ⟨_,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
  simp only [List.map_append,List.map_cons,List.map_nil,prev]
  change _ = (List.range (c+1+1+1+1+1+1+1+1)).map _
  simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]

def group4 (x : Batch) (t : S.Thread) (c a : Nat) : Regs :=
  [(116,pref x t.2.1.val a),(178,x.chunks%4),(119,c),(182,1036+4*c)] ++ common x t

include H ht ok lead in
theorem block4 (hc : c+4 ≤ (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 232 1 (group4 (calls (t.1.val/3)) t c c) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0)) :
    let x := calls (t.1.val/3)
    ∃ rs', T.Walk k (j+8) 240 1 (group4 x t c (c+4)) rs' ∧
      rs'.map Prod.snd = (List.range (c+4)).map (fetched x t 0) := by
  have hm := (H.inputs t.1).width.2.2
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c) (p:=116) (d:=184) (l:=183)
    (a:=.disp 182 32 (0)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+1) (p:=184) (d:=186) (l:=185)
    (a:=.disp 182 32 (4)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+2) (p:=186) (d:=188) (l:=187)
    (a:=.disp 182 32 (8)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c+3) (p:=188) (d:=116) (l:=189)
    (a:=.disp 182 32 (12)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  refine ⟨_,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
  simp only [List.map_append,List.map_cons,List.map_nil,prev]
  change _ = (List.range (c+1+1+1+1)).map _
  simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]

def group1 (x : Batch) (t : S.Thread) (c a counter : Nat) : Regs :=
  [(116,pref x t.2.1.val a),(193,1036+4*c),(194,counter)] ++ common x t

include H ht ok lead in
theorem block1 (hc : c+1 ≤ (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 247 1 (group1 (calls (t.1.val/3)) t c c counter) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0)) :
    let x := calls (t.1.val/3)
    ∃ rs', T.Walk k (j+2) 249 1 (group1 x t c (c+1) counter) rs' ∧
      rs'.map Prod.snd = (List.range (c+1)).map (fetched x t 0) := by
  have hm := (H.inputs t.1).width.2.2
  have P := loadAdd H (t:=t) ht ok lead (s:=0) (c:=c) (p:=116) (d:=116) (l:=195)
    (a:=.disp 193 32 (0)) P rfl rfl rfl
    (disp32 (p:=1036+4*c) rfl (by omega) (by omega)) rfl (by decide) (by omega)
  refine ⟨_,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
  simp only [List.map_append,List.map_cons,List.map_nil,prev]
  change _ = (List.range (c+1)).map _
  simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]

end Lachesis.SpeculativeTree.CoarseStage
