import Kernels.MegaMhc.Heads

/-! # A ticket of Norm for partition 0, by lane (0, 1, another) and whether the pair has its second row; `legN0`, `legN1`: a ticket past the last, lane 0 and another -/

namespace Lachesis.MegaMhc
open Front Flow

record legN0 := path 20 true [] [(3909, false), (3917, true)] 3907 headN [4179]
record legN1 := path 20 true [] [(3909, true), (3917, true)] 3907 headN [4179]
record legNB00two := path 20 true [(3922, .lit 0)] [(3909, false), (3917, false), (3978, false), (4142, false)] 3907 headN [3907]
record legNB00one := path 20 true [(3922, .lit 0)] [(3909, false), (3917, false), (3978, false), (4142, true)] 3907 headN [3907]
record legNB01two := path 20 true [(3922, .lit 0)] [(3909, true), (3917, false), (3978, false), (4142, false)] 3907 headN [3907]
record legNB01one := path 20 true [(3922, .lit 0)] [(3909, true), (3917, false), (3978, true), (4142, true)] 3907 headN [3907]
record legNB0two := path 20 true [(3922, .lit 0)] [(3909, true), (3917, false), (3978, true), (4142, false)] 3907 headN [3907]

end Lachesis.MegaMhc
