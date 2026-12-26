import Kernels.TopkMask.LaneTail

/-! # The memory actions of a reset suffix

Taking an offset through an append needs only the length of its left
operand. The list of bins uses one index formula for all three stores.
-/

namespace Lachesis.TopkMask.History.Trace.Finish
open Front Exec Lane
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}

inductive Touch (F : T.Finish) : Nat → List (Option Nat × Loc) → Op Empty .thread → Prop where
  | mark (lead : t.2.2.val = 0) :
      Touch F 2 (stateWord t 3080) (.rmw (.strong (.relaxed,.relaxed) .gpu)
        (.atom (.alu (.add 32)) [1] 4) (some .ret) (F.ticket.1.own 0))
  | store (lead : t.2.2.val = 0) :
      Touch F 3 (Reset.flag t) (.write .weak F.value)
  | read : Touch F F.flagPos (Reset.flag t) (.read .weak .ret (F.reply.1.own 0))
  | bin (clear : Reset.clears F.reply) (lane : t.2.2.val < 256) {d : Nat} (hd : d < 3) :
      Touch F (F.flagPos+1+d) (stateWord t (4*t.2.2.val + 1024*d)) (.write .weak 0)
  | release (clear : Reset.clears F.reply) (lead : t.2.2.val = 0) :
      Touch F 12 (stateWord t 3080) (.write (.strong .release .gpu) 0)

def Fits (F : T.Finish) (n : Nat) (xs : Actions) : Prop :=
  ∀ ⦃j pc k i : Nat⦄ ⦃r : Record⦄ ⦃ls op⦄, xs[j]? = some (pc,r) →
    (r.own[k]?).bind (·[i]?) = some (.acc ⟨ls,op⟩) →
    List.length ls = 4 → k = 0 ∧ F.Touch (n+j) ls op

namespace Fits
variable {F : T.Finish} {n pc m : Nat} {xs ys : Actions} {x : Ev (Option Nat × Loc)}

theorem nil : F.Fits n [] := by simp [Fits]

theorem append (pre : F.Fits n xs) (post : F.Fits (n+xs.length) ys) :
    F.Fits n (xs ++ ys) := by
  intro j pc k i r ls op hit own len
  by_cases first : j < xs.length
  · rw [List.getElem?_append_left first] at hit
    exact pre hit own len
  rw [List.getElem?_append_right (by omega)] at hit
  have h := post hit own len
  rwa [show n+xs.length+(j-xs.length) = n+j by omega] at h

theorem one (h : ∀ {ls op}, x = .acc ⟨ls,op⟩ → F.Touch n ls op) :
    F.Fits n [(pc,⟨[[x]],[]⟩)] := by
  intro j p k i r ls op hit own _
  cases j <;> simp at hit
  obtain ⟨_,rfl⟩ := hit
  cases k <;> cases i <;> simp at own
  exact ⟨rfl,h own⟩

theorem cons (h : F.Fits n [(pc,⟨[[x]],[]⟩)]) (rest : F.Fits (n+1) xs) :
    F.Fits n ((pc,⟨[[x]],[]⟩)::xs) := h.append rest

theorem bar {y : Told} (line : IsBar pc) : F.Fits n (Bar.item t pc m y) := by
  intro _ _ _ _ _ _ _ hit own len
  have b := Meeting.of_item line (List.mem_of_getElem? hit)
  obtain ⟨_,eq|eq|eq|eq⟩ := b.access own <;> cases eq <;> cases len

theorem wrote (F : T.Finish) :
    F.Fits 1 (Reset.wrote t (T.seq.atRow T.seq.count).phase F.ticket) := by
  unfold Reset.wrote
  split
  · rename_i lead
    refine cons (one (by intros; contradiction)) (cons (one ?_) (cons (one ?_)
      (one (by intros; contradiction))))
    · intro ls op eq
      cases eq
      exact .mark lead
    · intro ls op eq
      cases eq
      have red : F.value % 2^32 = F.value := Nat.mod_mod _ _
      change F.Touch 3 (Reset.flag t) (.write .weak (F.value % 2^32))
      rw [red]
      exact .store lead
  · exact nil

theorem bins (clear : Reset.clears F.reply) :
    F.Fits (F.flagPos+1) (Reset.bins t) := by
  unfold Reset.bins
  split
  · rename_i lane
    intro j p k i r ls op hit own _
    have hj : j < 3 := by simpa using (List.getElem?_eq_some_iff.mp hit).1
    rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,List.getElem_range] at hit
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    cases k <;> cases i <;> simp [Action.writes] at own
    rcases own with ⟨rfl,rfl⟩
    exact ⟨rfl,.bin clear lane hj⟩
  · exact nil

theorem after (F : T.Finish) :
    F.Fits (F.flagPos+1)
      (if Reset.clears F.reply then Reset.bins t ++
        Bar.item t Site.cleared ((T.seq.atRow T.seq.count).meets+2) F.last ++ Reset.released t
       else []) := by
  split
  · rename_i clear
    refine append (append (bins clear) (bar rfl)) ?_
    unfold Reset.released
    split
    · rename_i lead
      have small : t.2.2.val < 256 := by omega
      rw [F.flagPos_eq,ite_eq_left lead,Reset.bins,ite_eq_left small]
      refine cons (one (by intros; contradiction)) (one ?_)
      intro ls op eq
      cases eq
      exact .release clear lead
    · exact nil
  · exact nil

end Fits

theorem touch (F : T.Finish) : F.Fits 0 T.seq.done := by
  rw [F.eq,Reset.ending]
  refine Fits.append (Fits.append (Fits.append (Fits.bar rfl) (Fits.wrote F))
    (Fits.bar rfl)) ?_
  rw [Nat.zero_add]
  refine Fits.append (Fits.append (Fits.one ?_) (Fits.after F)) (Fits.one (by intros; contradiction))
  intro ls op eq
  cases eq
  exact .read

end Lachesis.TopkMask.History.Trace.Finish
#print axioms Lachesis.TopkMask.History.Trace.Finish.touch
