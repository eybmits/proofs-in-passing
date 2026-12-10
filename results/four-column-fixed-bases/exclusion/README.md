# Excluding the (0,0,1,7) one-edge skeleton

A 14-by-4 rectangle-closure display with 38 labels would pair every cell outside its extremal one-edge skeleton. This directory contains a computer-assisted exclusion of the skeleton with singleton-row multiplicities $(0,0,1,7)$. The search rules out all seven labeled column-multiplicity profiles. Combined with Chen and Chen’s published exclusion of $(0,0,0,8)$, this bounds every singleton multiplicity by six. The global question of 37 versus 38 remains open. [Mathematical notes](mathematical_notes.md) · [Coverage report](type_0017_audit.json) · [Chen and Chen, §5.1](https://arxiv.org/html/2609.11093v2#S5.SS1)

## Audit the archived searches

Run these commands from this directory using Python 3 and a C++17 compiler. The first command builds the solver and writes the search plan to a new directory. The second regenerates the shallow search trees and reconciles the archived runs. Its final field, `complete_skeleton_exclusion`, should be `true`.

~~~sh
python3 reproduce_0017.py --out replay-plan --plan
python3 audit_0017.py ./replay-plan/type_search
~~~

For a complete fresh search, the following command writes independent receipts and a manifest to a new directory. It runs seven jobs serially and requires substantially more time than the receipt audit. [Replay driver](reproduce_0017.py) · [Solver](type_search.cpp)

~~~sh
python3 reproduce_0017.py --out replay
~~~

The original search used disjoint and overlapping subtrees on several workers. A receipt that ends in `status=excluded` exhausts its specified job. A recorded transition to a new root or prefix also proves that the previous sibling finished. The audit combines only such completed intervals. The source snapshots and binary digests identify the historical programs used for the search. [Audit code](audit_0017.py) · [Build provenance](history/source_provenance.json) · [Receipt hashes](receipt_sha256.json)

## Independent closure comparison

The optional cross-check compares the C++ interpreter with the literal Python closure rules from the authors’ reference repository. In 228 deterministic fixtures the implementations agreed on 33 accepted and 195 rejected boards. All 2,933 tip-rule rejections tested also failed direct closure. After checking out the reference code at the linked revision, set the last argument below to its `second_order_zarankiewicz_numbers` directory. [Comparison counts](crosscheck.json) · [Reference implementation](https://github.com/johanlofberg/biquadratics/tree/d194651d7cec36aff84ac7dbbbe6e01431071256/second_order_zarankiewicz_numbers)

~~~sh
c++ -O3 -std=c++17 check_interface.cpp -o check-interface
python3 crosscheck.py ./check-interface ../biquadratics/second_order_zarankiewicz_numbers
~~~
