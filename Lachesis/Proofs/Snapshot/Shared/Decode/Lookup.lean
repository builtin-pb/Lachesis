import Proofs.Snapshot.Shared.Decode.Body

/-!
# Reducing the decoder's opcode search

The successful prefixes must agree with the opcode on the first
component. A bucket can contain additional entries, and the relative
order of matches matters when two have the same length. Filter in
place before running the original longest-prefix search.
-/

namespace Lachesis.TextProof

open Front Std

namespace Opcode

private abbrev Entries := List (String × Form)

private def first (xs : List String) := key (xs.headD "")

private def bucket : Entries → TreeMap Nat Entries
  | [] => ∅
  | e :: es =>
    let t := bucket es
    let k := first (parts e.1 ".")
    t.insert k (e :: t[k]?.getD [])

private def candidates (es : Entries) (op : List String) :=
  (bucket es)[first op]?.getD []

private def hit (op : List String) (e : String × Form) : Option (Nat × Form) :=
  let ks := parts e.1 "."
  if op.take ks.length == ks then some (ks.length,e.2) else none

private def splitName (e : String × Form) := !(parts e.1 ".").isEmpty

private theorem same {op ks : List String} (ne : ks.isEmpty = false)
    (h : op.take ks.length = ks) : first ks = first op := by
  cases ks with
  | nil => cases ne
  | cons x xs =>
    cases op with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons,List.take_succ_cons,List.cons.injEq] at h
      simp [first,h.1]

private theorem hits (es : Entries) (op : List String) (valid : es.all splitName) :
    (candidates es op).filterMap (hit op) = es.filterMap (hit op) := by
  unfold candidates
  induction es with
  | nil => simp [bucket]
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true_iff] at valid
    obtain ⟨nonempty,rest⟩ := valid
    specialize ih rest
    rw [bucket]
    dsimp only
    rw [TreeMap.getElem?_insert]
    split
    · rename_i eq
      rw [Std.compare_eq_iff_eq.mp eq,Option.getD_some,List.filterMap_cons,List.filterMap_cons,ih]
    · rename_i ne
      have miss : hit op e = none := by
        simp only [hit]
        split
        · rename_i yes
          exact (ne (Std.compare_eq_iff_eq.mpr (same (op:=op) (ks:=parts e.1 ".")
            (by simpa [splitName] using nonempty) (beq_iff_eq.mp yes)))).elim
        · rfl
      rw [ih,List.filterMap_cons,miss]

noncomputable def lookup (es : Entries) (op : List String) : Option (Form × List String) :=
  Indexed.Lachesis.Front.lookupForm
    (if es.all splitName then candidates es op else es) op

theorem lookup_ok : Indexed.Lachesis.Front.lookupForm = lookup := by
  funext es op
  unfold lookup
  split
  · rename_i valid
    have found := hits es op valid
    unfold hit at found
    unfold Indexed.Lachesis.Front.lookupForm
    rw [show (fun (e : String × Form) =>
        let ks := parts e.1 "."
        if op.take ks.length == ks then some (ks.length,e.2) else none) =
        (fun (k, f) => let ks := parts k "."
                       if op.take ks.length == ks then some (ks.length,f) else none) from rfl] at found
    rw [found]
  · rfl

end Opcode

set_option maxHeartbeats 2200000 in
run_meta specialize `Bucketed [`Indexed.Lachesis.Front] ``Indexed.Lachesis.Front.readBody #[``Opcode.lookup_ok]

end Lachesis.TextProof
