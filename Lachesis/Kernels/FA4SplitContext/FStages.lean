import Kernels.FA4SplitContext.FRotate
import Kernels.FA4SplitContext.FInspect

/-! # K/V ring addresses for the load and matrix warps

The low two bits represent the loader's r837 or the matrix warp's
r1360. Two further bits retain r1462 through the inner matrix loop.
All reset, increment and wrap instructions are checked in the text.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record}

namespace Stage
private def u (x : Nat) := x%4
private def v (x : Nat) := x/4
private def inc (w : Nat → Nat) (x : Nat) := (w x+1)%4
private def plus (w : Nat → Nat) (x : Nat) := w x+1
private def flag (w : Nat → Nat) (x : Nat) := if w x = 3 then 1 else 0

private def reg (r i j : Nat) (w : Nat → Nat) : Live := ⟨r,i+1,j+1,w⟩
private def sh (r i j : Nat) (w : Nat → Nat) : Live := reg r i j (fun x => 8*w x)
private def addr (r i j b : Nat) (w : Nat → Nat) : Live :=
  reg r i j (fun x => (1024 + b) + 8*w x)
private def tile (r i j : Nat) (w : Nat → Nat) : Live :=
  reg r i j (fun x => 1024 + 24576*w x)

def stages : List Live :=
  [reg 37 30 2159 (fun _ => 1024),reg 837 957 1323 u,reg 850 972 977 (fun _ => 0),
   sh 898 1040 1041 u,addr 899 1041 1044 0 u,addr 900 1042 1043 64 u,
   addr 902 1044 1086 32 u,tile 909 1051 1086 u,
   reg 973 1127 1129 (plus u),reg 974 1128 1129 (flag u),reg 975 1129 1206 (inc u),
   sh 1015 1179 1180 (inc u),addr 1016 1180 1183 0 (inc u),addr 1017 1181 1182 64 (inc u),
   addr 1019 1183 1204 32 (inc u),tile 1026 1190 1204 (inc u),
   reg 1037 1206 1208 (plus (inc u)),reg 1038 1207 1208 (flag (inc u)),
   sh 1044 1216 1217 u,addr 1045 1217 1220 0 u,addr 1046 1218 1219 64 u,
   addr 1048 1220 1263 32 u,tile 1055 1227 1263 u,
   reg 1086 1264 1266 (plus u),reg 1087 1265 1266 (flag u),reg 1088 1266 1295 (inc u),
   sh 1091 1269 1270 (inc u),addr 1092 1270 1273 0 (inc u),addr 1093 1271 1272 64 (inc u),
   addr 1095 1273 1294 32 (inc u),tile 1102 1280 1294 (inc u),
   reg 1113 1295 1297 (plus (inc u)),reg 1114 1296 1297 (flag (inc u)),
   sh 1128 1319 1320 u,addr 1129 1320 1321 0 u,addr 1130 1321 1322 64 u,
   reg 1132 1323 1325 (plus u),reg 1133 1324 1325 (flag u),reg 1134 1325 1332 (inc u),
   sh 1137 1328 1329 (inc u),addr 1138 1329 1330 0 (inc u),addr 1139 1330 1331 64 (inc u),
   reg 1141 1332 1334 (plus (inc u)),reg 1142 1333 1334 (flag (inc u)),
   reg 1143 1334 1341 (inc (inc u)),sh 1146 1337 1338 (inc (inc u)),
   addr 1147 1338 1339 0 (inc (inc u)),addr 1148 1339 1340 64 (inc (inc u)),
   reg 1150 1341 1343 (plus (inc (inc u))),reg 1151 1342 1343 (flag (inc (inc u))),
   reg 1152 1343 1346 (inc (inc (inc u))), sh 1155 1346 1347 (inc (inc (inc u))),
   addr 1156 1347 1348 0 (inc (inc (inc u))),addr 1157 1348 1349 64 (inc (inc (inc u))),
   reg 1358 1576 1578 (fun _ => 0),reg 1360 1578 2158 u,
   sh 1390 1609 1610 u,addr 1391 1610 1790 0 u,addr 1392 1611 1612 32 u,
   reg 1460 1791 1793 (plus u),reg 1461 1792 1793 (flag u),reg 1462 1793 2145 v,
   sh 1470 1803 1804 v,addr 1471 1804 1965 0 v,addr 1472 1805 1806 32 v,
   reg 1499 1839 1841 (plus v),reg 1500 1840 1841 (flag v),reg 1501 1841 2052 (inc v),
   sh 1504 1844 1845 (inc v),addr 1505 1845 2051 0 (inc v),addr 1506 1846 1847 32 (inc v),
   reg 1589 2052 2054 (plus (inc v)),reg 1590 2053 2054 (flag (inc v)),
   sh 1599 2071 2072 v,addr 1600 2072 2144 0 v,addr 1601 2073 2074 32 v,
   reg 1655 2145 2147 (plus v),reg 1656 2146 2147 (flag v)]

def changes := [957,977,1208,1297,1578,1793,2054,2147]
def go (pc x : Nat) : Nat := match pc with
  | 1208 | 1297 => inc (inc u) x
  | 1793 => u x + 4 * inc u x
  | 2054 => u x + 4 * inc (inc v) x
  | 2147 => inc v x
  | _ => 0

set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

private theorem normal :
    (List.range 5309).all (fun pc => changes.contains pc ||
      Live.check stages pc (lineAt pc).2) = true := by decide +kernel

private theorem births :
    (List.range 16).all (fun x => stages.all (fun d => Nat.ble d.hi 5309 &&
      (changes.contains (d.lo - 1) || Live.birth stages x d))) = true := by decide +kernel

private theorem updates :
    changes.all (fun pc => (List.range 16).all (fun x =>
      Live.rotates stages pc x (go pc x))) = true := by decide +kernel

def Index (s : State) := ∃ x < 16, Live.Known stages x s

theorem advance (H : History c S p f a) (ht : t.1.val = 1)
    (b : body s.pc) (k : Index s) (step : Next (S.prog.env t) s r z) : Index z := by
  have lt := (decoded_step H ht step).1
  have range : 31 ≤ s.pc ∧ s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at b
    omega
  obtain ⟨x,hx,k⟩ := k
  have data := List.all_eq_true.mp births x (List.mem_range.mpr hx)
  have cap (d) (hd : d ∈ stages) : d.hi ≤ 5309 :=
    Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp data d hd)).1
  by_cases h : changes.contains s.pc
  · have update := List.all_eq_true.mp (List.all_eq_true.mp updates s.pc (by simpa using h))
      x (List.mem_range.mpr hx)
    exact ⟨_,Live.rotate H ht update cap range.1 k step⟩
  have ok := List.all_eq_true.mp normal s.pc (List.mem_range.mpr range.2)
  refine ⟨x,hx,Live.keep H ht ((Bool.or_eq_true_iff.mp ok).resolve_left h) ?_ b k step⟩
  intro d hd
  refine ⟨cap _ hd,fun lo => ?_⟩
  apply (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp data d hd)).2).resolve_left
  rwa [lo,Nat.add_sub_cancel]

end Stage
end Lachesis.FA4SplitContext.Tile
