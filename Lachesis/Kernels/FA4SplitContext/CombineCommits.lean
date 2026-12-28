import Kernels.FA4SplitContext.CombineFirst
import Kernels.FA4SplitContext.CombineWait

/-! # Four ordered commits and a drain in the issued trace -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {z : State}
  {es : List (Entry Location)} {x : Entry Location}
  {r : Record} {R : Replies} {P : Path H t es z n}

def Commits (es : List (Entry Location)) (k l : Nat) :=
  ∃ a b c d w pa pb pc pd pw,
    k < a ∧ a < b ∧ b < c ∧ c < d ∧ d < w ∧ w < l ∧
    es[a]? = some (commit pa) ∧ es[b]? = some (commit pb) ∧
    es[c]? = some (commit pc) ∧ es[d]? = some (commit pd) ∧ es[w]? = some (drain pw 3)

theorem Through.committed (h : Through P i j) {ev : H.E} {y}
    (event : H.X.ev ev = .own t (t,i) m y)
    (lt : k < j) (hk : es[k]? = some (commit pc)) :
    ∃ a, H.X.ev a = .own t (t,P.along.pos k) 0 (.commitGroup false) ∧ H.X.IsCommitGroup false a := by
  obtain ⟨small,r,hr,shape,_⟩ := h.visit lt hk
  cases shape
  obtain ⟨a,ha⟩ := H.earlier event (j:=0) (z:=.commitGroup false) (n:=0) (.inl small)
    (by rw [ownAt,hr]; rfl)
  exact ⟨a,ha,by simp [IsCommitGroup,ha]⟩

theorem Through.four (h : Through P i l) {ev e : H.E} {y}
    (event : H.X.ev ev = .own t (t,i) m y)
    (groups : Commits es k l) (issue : H.X.ev e = .own t (t,P.along.pos k) 0 (.issue .cpAsync)) :
    ∃ j < i, ∃ w, H.X.ev w = .own t (t,j) 0 (.asyncWait (.group false 3)) ∧
      H.X.CommitsBetween false e w 4 := by
  obtain ⟨a,b,c,d,w,_,_,_,_,_,ka,ab,bc,cd,dw,wl,ha,hb,hc,hd,hw⟩ := groups
  obtain ⟨A,ea,ca⟩ := h.committed event (by omega : a < l) ha
  obtain ⟨B,eb,cb⟩ := h.committed event (by omega : b < l) hb
  obtain ⟨C,ec,cc⟩ := h.committed event (by omega : c < l) hc
  obtain ⟨D,ed,ce⟩ := h.committed event (by omega : d < l) hd
  obtain ⟨small,r,hr,shape,_⟩ := h.visit wl hw
  cases shape
  obtain ⟨W,ew⟩ := H.earlier event (j:=0) (z:=.asyncWait (.group false 3)) (n:=0) (.inl small)
    (by rw [ownAt,hr]; rfl)
  exact ⟨_,small,W,ew,four_commits ca cb cc ce
    (H.po issue ea (.inl (P.along.strict ka))) (H.po ea eb (.inl (P.along.strict ab)))
    (H.po eb ec (.inl (P.along.strict bc))) (H.po ec ed (.inl (P.along.strict cd)))
    (H.po ed ew (.inl (P.along.strict dw)))⟩

theorem Commits.prepend {xs} (g : Commits es k l) :
    Commits (xs ++ es) (xs.length+k) (xs.length+l) := by
  obtain ⟨a,b,c,d,w,pa,pb,pc,pd,pw,ka,ab,bc,cd,dw,wl,ha,hb,hc,hd,hw⟩ := g
  refine ⟨xs.length+a,xs.length+b,xs.length+c,xs.length+d,xs.length+w,pa,pb,pc,pd,pw,
    by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  simp [List.getElem?_append_right (Nat.le_add_right _ _),ha,hb,hc,hd,hw]

theorem Commits.append {xs} (g : Commits es k l) : Commits (es ++ xs) k l := by
  obtain ⟨a,b,c,d,w,pa,pb,pc,pd,pw,ka,ab,bc,cd,dw,wl,ha,hb,hc,hd,hw⟩ := g
  refine ⟨a,b,c,d,w,pa,pb,pc,pd,pw,ka,ab,bc,cd,dw,wl,?_⟩
  exact ⟨List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1 |>.trans ha,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1 |>.trans hb,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1 |>.trans hc,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1 |>.trans hd,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1 |>.trans hw⟩

theorem log_commits :
    Commits (trace t c p a b R) (CScan.front t c p a b).length (firstBar t c p a b) := by
  rw [unfolded]
  apply Commits.append
  rw [firstBar,early,List.length_append]
  apply Commits.prepend (k:=0)
  simp only [beginning,first_groups,candidate]
  split_ifs
  · exact ⟨1,3,5,7,8,185,224,232,241,242,by decide,by decide,by decide,by decide,by decide,
      Nat.lt_succ_self _,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨1,3,5,6,7,185,224,232,241,242,by decide,by decide,by decide,by decide,by decide,
      Nat.lt_succ_self _,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨1,3,4,6,7,185,224,232,241,242,by decide,by decide,by decide,by decide,by decide,
      Nat.lt_succ_self _,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨1,3,4,5,6,185,224,232,241,242,by decide,by decide,by decide,by decide,by decide,
      Nat.lt_succ_self _,rfl,rfl,rfl,rfl,rfl⟩

end Lachesis.FA4SplitContext.Combine
