import Kernels.FA4SplitContext.StreamApplication
import Kernels.FA4SplitContext.Claim

namespace Lachesis.FA4SplitContext

/-- Every data read has a writer. Every completed call partitions the keys
into live pieces and returns attention over the whole request. -/
theorem results : Results texts := results_of_claim claim

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.results
