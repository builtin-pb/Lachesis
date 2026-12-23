import Proofs.Snapshot.Fp8Gemm.Traffic.Observed

/-!
# Physical words reached before any agreement on the tile

All offsets are relative to the dynamic array. This table describes
the word, its width or credit, and its destination. It deliberately
forgets the generation of a slot. For asynchronous copies keep the
signal, descriptor, destination and mask together.
-/

namespace Lachesis.Gemm.Traffic

open Flow

def slots (r offset depth stride a : Nat) : Bool :=
  (List.range depth).any fun k => a == base r (offset + stride*k)

theorem in_slots {r offset depth stride a : Nat} :
    slots r offset depth stride a ↔ ∃ k < depth, a = base r (offset + stride*k) := by
  simp [slots]

/-- What each word of a CTA of rank `r` expects. A leader's empty words count its own pair's return, a follower's both. -/
def count (r off : Nat) : Nat :=
  if off < 64 then 1 else if off < 128 then r%2+1 else if off < 160 then 32
  else if off < 192 then 128 else if off < 208 then 32 else if off < 224 then 1
  else if off < 240 then 800 else if off < 272 then 1 else if off < 304 then 256 else 32

/-- Order by physical word. Paired arrays are interleaved in the text.
The register-transfer check verifies both directions of this map. -/
def initializers : List Nat :=
  [73,77,81,85,89,93,97,101,75,79,83,87,91,95,99,103,
   127,132,136,140,130,134,138,142,158,160,177,182,180,184,
   201,206,210,214,204,208,212,216,233,237,235,239,248]

def startPC (off : Nat) := initializers[off/8]?.getD 0

def initAt (p r a n : Nat) : Bool :=
  let off := 8 * initializers.idxOf p
  p == startPC off && decide (off ≤ 336) && a == base r off && n == count r off

def credit (p : Nat) := [567,782,876,1153].contains p

def postAt (p r a n tx : Nat) : Bool :=
  n == 1 && (
    (credit p && slots 0 224 2 8 a && tx == 0) ||
    (p == 419 && slots r 304 2 8 a && tx == 0) ||
    ((p == 447 || p == 503) && slots r 0 8 8 a && tx == 49152) ||
    (p == 736 && slots 0 320 2 8 a && tx == 0) ||
    ((p == 1065 || p == 1078) && a == base (r ^^^ 1) 336 && tx == 0) ||
    (p == 1740 && slots (r/2*2) 272 4 8 a && tx == 0))

def queryAt (p r a : Nat) : Bool :=
  if [550,764,859,1136].contains p then slots r 208 2 8 a
  else if [741,797,806].contains p then slots r 224 2 8 a
  else if p == 417 then slots r 320 2 8 a
  else if p == 732 then slots r 304 2 8 a
  else if p == 1071 then a == base r 336
  else if p == 900 then slots r 0 8 8 a
  else if p == 1401 then slots r 240 4 8 a
  else if p < 739 then slots r 64 8 8 a
  else slots r 272 4 8 a

def descriptor (off : Nat) := Front.paramGeneric + 262144 + off

/-- The pair's other rank. -/
def mate (r : Nat) := r + 1 - 2*(r%2)

/-- Only a leader issues the copies at 475 and 532. -/
def second (p : Nat) := p == 475 || p == 532

/-- The half of `A` that a line sends: a leader sends both, a follower the one its pair's number names. -/
def half (p r : Nat) := if second p then 1 else if r%2 = 0 then 0 else r/2

/-- A copy lands in the peer's memory, or in both leaders', and completes on the word of the issuer's leader or on the same
word of the other pair's. -/
def copyAt (p r : Nat) : List Nat → Bool
  | [a,d,m,c] => (List.range 8).any fun k =>
    a == base (mate r) (33792 + 16384*k + 8192*half p r) && d == descriptor 128 && m == base (r/2*2) (8*k) &&
    c == if r%2 = 0 then 2^(r+1) else 5
  | [a,d,m] => (List.range 8).any fun k =>
    a == base (mate r) (164864 + 8192*k) && d == descriptor 384 && m == base (r/2*2) (8*k)
  | _ => false

/-- The lines of the copies: `A`, whose mask names its receivers, or `B`. -/
def leftPC (p : Nat) := [470,475,527,532].contains p
def rightPC (p : Nat) := p == 483 || p == 538

/-- The predicated map and the stores use lane-dependent addressing,
which will be checked separately. -/
def profile (p r : Nat) : Line → List Nat → Bool
  | (_,.mbInit ..), [a,n] => initAt p r a n
  | (none,.arrive ..), [a,n,tx] => postAt p r a n tx
  | (some _,.arrive ..), [_,n,tx] => p == 747 && n == 1 && tx == 16
  | (_,.waitLoop ..), [a] => queryAt p r a
  | (_,.tryCancel ..), [a,m] =>
    p == 752 && (List.range 2).any fun k => a == base r (352+16*k) && m == base r (208+8*k)
  | (_,.commit ..), [a] => (p == 997 && slots r 64 8 8 a) || (p == 1013 && slots r 240 4 8 a)
  | (_,.alloc ..), [a,n] => p == 813 && a == base r 384 && n == 512
  | (_,.cpBulk .cluster (.sp .global) _ _ _ (some _) _ true), ns => if ns.length == 4 then leftPC p && (second p && r%2 == 1 || copyAt p r ns) else rightPC p && copyAt p r ns
  | (_,.bra _), [a] => a == r%2
  | (_,.cpBulk (.sp .global) (.sp .shared) _ _ _ none none false), [d,a] =>
      d == descriptor 1664 && slots r 512 4 8192 a
  | (_,.bar ..), [a,n] => (a == 6 && n == 160) || (a == 1 && n == 128)
  | (_,.ld _ (.sp .shared) w ds _), [a] =>
      if [553,767,862,1139].contains p then w == 16 && ds.length == 1 && slots r 352 2 16 a
      else if p == 818 || p == 1087 then w == 4 && ds.length == 1 && a == base r 384
      else w == 4 && ds.length == 4 && slots r 33280 32 16 a
  | (_,.mapa ..), _ | (_,.st ..), _ => true
  | _, [] => true
  | _, _ => false

def inRange (p : Nat) (l : Line) (ts : List Term) : Bool :=
  ts.isEmpty || match l.2 with
    | .st .. | .mapa .. => true
    | _ => Slice.test cap (.var 0 :: ts) fun ns => profile p ns.head! l ns.tail

theorem inRange.holds {p : Nat} {l : Line} {ts : List Term} {ρ : Valuation}
    (b : Slice.Bounded cap ρ) (h : inRange p l ts) (ne : ts ≠ []) :
    profile p (ρ 0) l (ts.map (Term.eval ρ)) := by
  have k := (Bool.or_eq_true_iff.mp h).resolve_left (fun u => ne (List.isEmpty_iff.mp u))
  obtain ⟨g,i⟩ := l
  dsimp only at k
  split at k
  · rfl
  · rfl
  · have ans := Slice.test.holds k b
    exact ans

end Lachesis.Gemm.Traffic
