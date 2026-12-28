import Kernels.DeepSeekRouter.Sync.Stores

/-! # Scan and offset publication in a possibly incomplete graph -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B} (D : Watch H)

include D

theorem scan_word (c p : Nat) : Broadcast H .scan c p where
  unique := by
    intro a b l hl wa na ha wb nb hb
    obtain ⟨t,ht,tc,tp,tl,ev⟩ := D.total_store hl wa na ha
    obtain ⟨u,hu,uc,up,ul,ev'⟩ := D.total_store hl wb nb hb
    have eq := thread_ext (ht.trans hu.symm) (tc.trans uc.symm)
      (by unfold warp tid at tp up; unfold lastLane tid at tl ul; omega)
    subst u
    have seen := D.before ht ev rfl
    have step := (D.view t ht).total_record tl
    exact H.same_event ev ev' ⟨_,((D.path t).agree _ seen).trans (congrArg some step),rfl⟩
  sent := by
    intro b l hl rd hit
    obtain ⟨t,ht,i,x,ev,mem⟩ := D.on_word rd.not_init (.inl rd) hit hl
    cases mem with
    | vector i w v hw late =>
      rw [In,Region.fp ev] at hit
      obtain ⟨_,rc,wp⟩ := Region.disjoint hit hl
      subst c p
      have ct := (H.coords t).2.1
      rw [ht] at ct
      obtain ⟨u,⟨hu,same,uid⟩,_⟩ := H.thread (j:=1) (c:=rank t) (n:=32*w+31) (by decide) ct (by omega)
      have last : lastLane u := by unfold lastLane tid; omega
      have wu : warp u = w := by unfold warp tid; omega
      apply D.preceding ht hu same ev ((D.view t ht).after_vector (D.before ht ev rfl) late)
      intro j seen gate idx
      have lo := (D.view u hu).before_vector last seen gate idx
      rw [← wu]
      exact ⟨_,lo,_,(D.view u hu).total_record last⟩
    | inc | peer | lookup =>
      rw [In,Region.fp ev] at hit
      cases (Region.disjoint hit hl).1
    | _ => simp [Exec.Reads,acc?,ev,Op.reads] at rd

theorem offsets_word (c p : Nat) : Broadcast H .offsets c p where
  unique := by
    intro a b l hl wa na ha wb nb hb
    obtain ⟨t,ht,tc,tp,ev⟩ := D.cursor_store hl wa na ha
    obtain ⟨u,hu,uc,up,ev'⟩ := D.cursor_store hl wb nb hb
    have eq := thread_ext (ht.trans hu.symm) (tc.trans uc.symm) (tp.trans up.symm)
    subst u
    have seen := D.before ht ev rfl
    have step := (D.view t ht).offset_record (Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) seen)
    exact H.same_event ev ev' ⟨_,((D.path t).agree _ seen).trans (congrArg some step),rfl⟩
  sent := by
    intro b l hl rd hit
    obtain ⟨t,ht,i,x,ev,mem⟩ := D.on_word rd.not_init (.inl rd) hit hl
    cases mem with
    | lookup v active valid =>
      rw [In,Region.fp ev] at hit
      obtain ⟨_,rc,wp⟩ := Region.disjoint hit hl
      subst c p
      have ct := (H.coords t).2.1
      rw [ht] at ct
      obtain ⟨u,⟨hu,same,uid⟩,_⟩ := H.thread (j:=1) (c:=rank t) (by decide) ct valid
      apply D.preceding ht hu same ev ((D.view t ht).after_ready (D.before ht ev rfl))
      intro j seen gate idx
      have lo := (D.view u hu).before_ready seen gate idx
      rw [← uid]
      exact ⟨_,lo,_,(D.view u hu).offset_record (by omega)⟩
    | inc | peer | vector =>
      rw [In,Region.fp ev] at hit
      cases (Region.disjoint hit hl).1
    | _ => simp [Exec.Reads,acc?,ev,Op.reads] at rd

end Lachesis.Router.Cluster.Watch
