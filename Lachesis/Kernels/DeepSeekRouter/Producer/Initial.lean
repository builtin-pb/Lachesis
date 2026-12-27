import Kernels.DeepSeekRouter.Producer.Delivered
import Kernels.DeepSeekRouter.Producer.Words
import Kernels.DeepSeekRouter.Global
import Proofs.Kit.Param
import Kernels.DeepSeekRouter.Producer.InputBits

/-! # The load of a score input

The host may put several arrays in a single allocation. A BF16 lane
reads its own half of a four-byte pair at the actual allocation offset.
-/

namespace Lachesis.Router.History
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
  {x : Arr} {o n i : Nat}

private theorem input_byte (H : History g S A B) (hx : x = .bias ∨ x = .logits)
    (ho : o+4 ≤ x.bytes g A.ℓ) (hi : i < 4) :
    S.prog.init (none,arrayLoc A.ℓ x (o+i)) = .num (A.ℓ.word (x.addr A.ℓ+o) / 256^i % 256) := by
  have hx' : x ∈ [Arr.logits,.bias] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact hx.symm
  obtain ⟨a,ha,lo,up,init⟩ := H.contract.given _ hx'
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  have find : A.ℓ.allocs.find? (fun b => b.base ≤ x.addr A.ℓ+o ∧
      x.addr A.ℓ+o+4 ≤ b.base+b.size) = some a := by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := A.ℓ.allocs) (p := fun b =>
        b.base ≤ x.addr A.ℓ+o ∧ x.addr A.ℓ+o+4 ≤ b.base+b.size)).mpr
        ⟨a,ha,by simp; omega⟩)
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hb)
    have p := List.find?_some hb
    simp only [decide_eq_true_eq] at p
    obtain rfl : k = j := by
      by_contra ne
      rcases H.first_admits.apart k j b a hk hj ne with h|h <;> omega
    exact hb.trans (hk.symm.trans hj)
  let p := x.addr A.ℓ + o - a.base
  have nums : ∀ b < 4, (a.init (p+b)).isSome := by
    intro b hb
    rw [show p+b = x.addr A.ℓ-a.base+(o+b) by unfold p; omega]
    exact init _ (by omega)
  have byte : (a.init (p+i)).map Fin.val = some (A.ℓ.word (x.addr A.ℓ+o) / 256^i % 256) := by
    rw [KLaunch.word,find,Option.map_some,Option.getD_some]
    have h := byte_of_sum (fun b => a.init (p+b)) nums hi
    rw [bits,pow_mul,show 2^8 = 256 from rfl] at h
    exact h
  have mem := (H.accepts.2.1 A (by rw [H.launches];simp)).2.2.2.1 j _ hj
  have ident := (H.contract.device A (by simp)).2.2.2
  rw [mem,ident] at byte
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp byte
  have loc := allocLoc_eq _ hj (show a.base ≤ x.addr A.ℓ+(o+i) by omega)
    (show x.addr A.ℓ+(o+i)+1 ≤ a.base+a.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun k b h => H.first_admits.apart k j b a h hj)
  rw [show x.addr A.ℓ+(o+i)-a.base = p+i by unfold p; omega] at loc
  change S.init j (p+i) = some v at hv
  simp only [arrayLoc,loc,Option.getD_some,Launches.prog,hv,eq]

private theorem sub_byte {d n j w : Nat} (hj : j < n) :
    w.field d n / 256^j % 256 = w / 256^(d+j) % 256 := by
  have power : 256^n = 256^j * 256^(n-j) :=
    (congrArg (fun k => 256^k) (Nat.add_sub_of_le hj.le).symm).trans (pow_add _ _ _)
  rw [Nat.field,power,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),
    Nat.div_div_eq_div_mul,pow_add]

theorem Fresh.input (fresh : H.Fresh) {t : S.Thread} {e : H.E} {v : Val} {d k : Nat}
    (ht : t.1.val = 0) (hx : x = .bias ∨ x = .logits) (ho : o+4 ≤ x.bytes g A.ℓ)
    (hd : d+n ≤ 4)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨arrayBytes (S:=S) A.ℓ t x (o+d) n,.read .weak .ret v⟩)) :
    v = .num ((A.ℓ.word (x.addr A.ℓ + o)).field d n) := by
  have hr : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  have bound : o+d+n ≤ x.bytes g A.ℓ := by omega
  have fp := H.array_fp bound ev
  have len : (spanBytes A.ℓ x (o+d) n).length = n := by simp [spanBytes]
  have bytes := fun l h => H.global_bits (o:=o+d) (x:=x) (n:=n) (l:=l) h
  obtain ⟨y,hy,eq⟩ := rv_of_inits H.ok hr fp ((A.ℓ.word (x.addr A.ℓ + o)).field d n)
    (fun _ _ => fresh ht hx bound ev) (by
      intro j l z w hj hw
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [len] at lt
      simp only [spanBytes,List.getElem?_map,List.getElem?_range lt,Option.map_some,
        Option.some.injEq] at hj
      subst l
      rw [H.graph.initial_value hw,Nat.add_assoc,sub_byte (d:=d) lt]
      exact input_byte H hx ho (by omega)) bytes
  have small := H.ok.rv_num_lt hr hy
  rw [fp,width_sum bytes,len,pow_mul] at small
  change y < 256^n at small
  rw [len,Nat.mod_eq_of_lt small,Nat.field,Nat.mod_mod] at eq
  rw [eq] at hy
  simpa [rv,acc?,ev,Op.rv?,Nat.field] using hy

end Lachesis.Router.History
