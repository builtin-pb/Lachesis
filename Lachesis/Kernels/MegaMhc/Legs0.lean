import Kernels.MegaMhc.Heads

/-! # The legs before the roles part, and the last ones -/

namespace Lachesis.MegaMhc
open Front Flow

def entry : List (Nat × Term) := [(0, .var 0), (1, .var 1), (2, .var 2)]

/-! The wait of a call that has calls before it, and each role's first lines. -/
record legWait := path 0 true [] [] 4186 entry [0]
record leg0e := path 0 true [] [] 0 entry [192]
record leg0n := path 0 false [] [] 0 entry [192]
record leg1e := path 1 true [] [] 0 entry [192]
record leg1n := path 1 false [] [] 0 entry [192]
record leg2e := path 2 true [] [] 0 entry [192]
record leg2n := path 2 false [] [] 0 entry [192]
record leg3 := path 3 true [] [] 0 entry [192]
record leg4 := path 4 true [] [] 0 entry [192]

/-! The preparing loops: whether the thread sets out a tile's count, and how many groups it registers, for Mix and then for Norm. -/
record legMix0 := path 4 true [] [(193, true)] 192 ready [266]
record legMix1 := path 4 true [(204, .lit 0)] [(193, false), (228, true)] 192 ready [266]
record legMixR0 := path 4 true [] [(267, true)] 266 ready [328]
record legMixR1 := path 4 true [(278, .lit 0)] [(267, false), (299, true)] 266 ready [328]
record legMixR2 := path 4 true [(278, .lit 1)] [(267, false), (299, true)] 266 ready [328]
record legMixR3 := path 4 true [(278, .lit 2)] [(267, false), (299, true)] 266 ready [328]
record legNorm0 := path 4 true [] [(333, true)] 328 ready [402]
record legNorm1 := path 4 true [(344, .lit 0)] [(333, false), (366, true)] 328 ready [402]
record legNormR0 := path 4 true [] [(403, true)] 402 ready4 [462]
record legNormR1 := path 4 true [(414, .lit 0)] [(403, false), (433, true)] 402 ready4 [462]
record legNormR2 := path 4 true [(414, .lit 1)] [(403, false), (433, true)] 402 ready4 [462]
record legNormR3 := path 4 true [(414, .lit 2)] [(403, false), (433, true)] 402 ready4 [462]
record legNormR4 := path 4 true [(414, .lit 3)] [(403, false), (433, false), (461, false)] 402 ready4 [462]

/-! The last lines: the warps that take no part in Norm, warp 3 with its columns, and Norm's, with work or without. -/
record legOut := path 13 true [] [] 3886 headT [4184]
record legOut3 := path 3 true [] [] 3886 headT3 [4184]
record legOutN := path 20 true [] [(3899, true)] 3886 headT [4184]
record legGoN := path 20 true [] [(3899, false)] 3886 headT [3907]
record legNGo := path 20 true [] [] 462 (carry 2) [3886]
record legEnd := path 20 true [] [] 4179 headT [4184]
record legExit := path 13 true [] [] 4184 [] [4185]

end Lachesis.MegaMhc
