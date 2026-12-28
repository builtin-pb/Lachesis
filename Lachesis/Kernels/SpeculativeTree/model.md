# Why E-bound-store is needed

In the text without this edit, walk.ptx 71,75,126–128 reads a flattened index, writes it to the path and later uses it in the prediction address. Take B=N=D=2, V=128256, one child 1 per root. Give each child's token all the mass, token 4 for request 0 and token 8 for request 1. Coins zero, thresholds one. Put the four prediction words at P and the disjoint int64 identity index array at P+16. Other buffers can be distant.

Consider the prefix ending at the first prediction stores. Lane 0 reads root index 8, writes path[0]=8 and stores 4 at P+32. Lane 1 reads root index 4, writes path[2]=4 and stores 8 at P+16. Each reads the low four bytes of its index from the other lane's prediction store, the zero upper half from initialization. Other reads take initialized bytes. This is a mixed-size race and both prediction stores miss their specified view.

D-NTA in SURFACE.md explains the gap. Read-from gives two edges, but ordinary register dependencies into the addresses give no return edges in the model's No Thin Air check. No synchronization precedes those stores. This is an argument about the model; it says nothing of hardware. Computing the identity index removes those reads. Since a later parent can still come from a loaded link, the new walk bounds the address as well.
