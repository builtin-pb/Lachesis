import Front.Prog
import Std.Data.TreeMap.Lemmas

/-!
# Certified indexes for the decoder

The original declaration check searches for the first repeated string.
An index can prove that there are none. On any collision the decoder
itself reports the error, if there is one. The same key can select
a bucket of a lexical frame. Lookup within a bucket respects shadowing.
Neither equality below requires injectivity of the key.
-/

namespace Lachesis.TextProof
open Front Std

def key (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun k b => 256 * k + b.toNat) 1

private def fresh (t : TreeMap Nat Unit) : List String → Bool
  | [] => true
  | x::xs => !t.contains (key x) && fresh (t.insert (key x) ()) xs

private theorem distinct {t : TreeMap Nat Unit} {xs : List String} (h : fresh t xs) :
    xs.Nodup ∧ ∀ x ∈ xs, key x ∉ t := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    have ⟨first,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨nd,no⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨fun yes => no x yes TreeMap.mem_insert_self,nd⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · rw [TreeMap.mem_iff_contains]
      intro yes; rw [yes] at first; cases first
    · exact fun yes => no _ mem (TreeMap.mem_insert.mpr (.inr yes))

def uniqueNames {m : Type → Type} [Monad m] [MonadExcept String m]
    (xs : List String) (msg : String → String) : m Unit :=
  if fresh ∅ xs then pure () else onceEach xs msg

theorem uniqueNames_ok : @onceEach = @uniqueNames := by
  funext m monad exc xs message
  unfold uniqueNames
  split
  · rename_i ok
    have nd := (distinct ok).1
    have clear : (xs.find? fun x => xs.count x > 1) = none :=
      List.find?_eq_none.mpr fun x _ h =>
        (Nat.not_lt_of_le (List.nodup_iff_count.mp nd x)) (of_decide_eq_true h)
    simp [onceEach,clear]
  · rfl

private def index {α : Type} : List (String × α) → TreeMap Nat (List (String × α))
  | [] => ∅
  | e :: es =>
    let t := index es
    let k := key e.1
    t.insert k (e :: t[k]?.getD [])

private def fetch {α : Type} (t : TreeMap Nat (List (String × α))) (s : String) := (t[key s]?.getD []).lookup s

private theorem fetch_ok {α : Type} (fr : List (String × α)) (s : String) : fetch (index fr) s = fr.lookup s := by
  unfold fetch
  induction fr with
  | nil => simp [index]
  | cons e es ih =>
    obtain ⟨k,b⟩ := e
    rw [index]
    dsimp only
    rw [TreeMap.getElem?_insert]
    split
    · simp only [Option.getD_some,List.lookup_cons]
      rename_i eq
      have same : key k = key s := Std.compare_eq_iff_eq.mp eq
      rw [same,ih]
    · rename_i ne
      have diff : s ≠ k := by rintro rfl; exact ne Std.compare_self
      rw [List.lookup_cons,show (s == k) = false by simpa using diff,ih]

def resolve (fr : Frame) (s : String) : Option Front.Bind :=
  let t := index fr
  (fetch t s).orElse fun _ => (rangeKey s).bind (fetch t)

theorem resolve_ok : Frame.named = resolve := by
  funext fr s
  simp only [Frame.named,resolve,show fetch (index fr) = (fun k => List.lookup k fr) from
    funext (fetch_ok fr)]

/-- Fast paths for two uses of the label list. They do not require
that the input already have unique keys. -/
def target (s : String) (xs : List (String × Nat)) := fetch (index xs) s

theorem target_ok : @List.lookup String Nat _ = target := by
  funext s xs
  exact (fetch_ok xs s).symm

private theorem no_duplicates {xs : List String} (h : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons,List.filter_eq_self.mpr,ih nd]
    exact fun y hy => by simpa using (show y ≠ x from fun eq => no (eq ▸ hy))

def uniqueLabels (xs : List String) :=
  if fresh ∅ xs then xs else xs.eraseDups

theorem uniqueLabels_ok : @List.eraseDups String _ = uniqueLabels := by
  funext xs
  unfold uniqueLabels
  split
  · exact no_duplicates (distinct (t := ∅) (by assumption)).1
  · rfl

/-- The data of an index. Recording this finite tree once permits
checking any number of segments that refer to the same frame. -/
abbrev Dictionary := DTreeMap.Internal.Impl Nat (fun _ => Frame)

def directory (fr : Frame) : Dictionary := (index fr).inner.inner

def consult (t : Dictionary) (s : String) : Option Front.Bind :=
  let read := fun name => (DTreeMap.Internal.Impl.Const.get? t (key name) |>.getD []).lookup name
  (read s).orElse fun _ => (rangeKey s).bind read

theorem consult_ok (fr : Frame) : consult (directory fr) = Frame.named fr := by
  rw [resolve_ok]
  rfl

end Lachesis.TextProof
