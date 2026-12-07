# The arXiv research loop

The loop looks for significant open mathematical questions in quantum computing and mathematics. At **08:00, 14:00 and 20:00 Europe/Berlin**, the loop can admit one distinct new problem per Berlin calendar day. The first eligible slot selects the question. Later slots that day continue its proof or review. The paper intake runs once per day. [Selection of 4 December 2026](runs/2026-12-04/problem-selection.md) · [Problem records](problems/)

## Open a session

From a clean checkout of `proofs-in-passing` with Python 3.10+:

```sh
python3 loop/open_run.py --cache ../arxiv-cache
```

The command identifies the current Berlin slot and honors an existing completion record. The first slot opens at 08:00. Earlier invocations exit without opening a previous-day run. Use a fresh checkout if the current one contains unrelated edits.

`python3 loop/open_run.py --check-focus` validates the problem records and previews the route without fetching papers. Add `--at 2026-12-05T08:00:00+01:00` to preview a different time. Both a timestamp replay with `--at` and a focus check leave the problem records unchanged. A real slot opening handles any overdue checkpoint.

## Discover the problem

Start with the exact question. Search recent **and older** arXiv papers, authors’ open-problem sections, survey problem lists and the earlier papers they cite. Track a named conjecture across its original statement, subsequent partial solutions and the strongest known result. Search under equivalent formulations. An interesting new paper can be an entry point to an older, better problem.

The daily pool contains 50–100 distinct papers. `intake.py` draws on six recent quantum and mathematics queries plus rotating archive queries. Cross-listed entries count once. Metadata ranks help choose what to read. Record concrete questions from the primary texts in `runs/YYYY-MM-DD/shortlist.json`. A named conjecture, an author's open question and a subproblem proposed by the researcher each need a precise label. Preserve the daily pool on later slots, and add discoveries from references or problem lists with their source and discovery route. `--include ID` adds a watchlist item at intake; `--offline` replays cached Atom responses. [arXiv API](https://info.arxiv.org/help/api/index.html)

### Decide whether a proof is worth pursuing

Use a short literature review to answer the following before allocating a long proof session, a large search, parallel solvers or Lean formalization.

1. **What exactly is open?** Record a versioned source and passage, the quantifiers, model, target and boundary cases. A derived subproblem must have a concrete implication for the documented parent question.
2. **Could an earlier theorem already answer it?** Check revisions, citing papers, equivalent formulations and adjacent theorems under their actual assumptions. Record the date, search terms, closest primary sources and what each establishes. A negative search alone is weak evidence. Strong evidence combines an explicit open statement with a contemporary search that tried to disprove that assessment.
3. **What changes if it is solved?** Give a consequence relative to the strongest baseline, such as closing a quantitative gap, transferring an algorithm to a new class, establishing a structural theorem used elsewhere or refuting a published conjecture. Explain the implication and cite its premises. An easy verification, famous parent problem or new set of parameter values earns no automatic priority.
4. **Why this problem now?** Compare the strongest alternatives. Rank eligible questions first by the consequence and the quality of the evidence for the gap, then by a credible avenue for progress and independent verification. Have a second reader challenge the leading candidate's openness, importance and relationship to known work. Keep uncertain candidates in discovery. Shelve weaker candidates with reasons. The pilot's numerical rankings remain a historical snapshot.

On a `DISCOVER` route, admit one previously unselected question by saving `problems/<slug>.json` with `status` set to `active` and `selected_on` set to the Berlin date (`YYYY-MM-DD`). Keep `selected_on` fixed throughout the record’s life. Update `checked_on` whenever the literature assessment is refreshed. Include a falsifiable first milestone, a checkpoint and a specific next step. Re-run `--check-focus` after admission. If no question qualifies, record the search findings. A later slot that day can still make the first admission. [Example problem record](problems/three-hole-crossings.json)

## Pursue one selected question

Each scheduled slot with an admitted problem has **60 minutes of active proof and verification work**. This includes a question admitted partway through discovery. Start timing after selection and paper intake, immediately before working on the question. A PROVE-to-REVIEW transition uses the same hour. Parallel work counts once in elapsed time. Each new scheduled slot has its own hour.

Use the slot ID printed by the starter for every block. For example, from the checkout:

```sh
python3 -B loop/proof_time.py 2026-12-04/1400 begin
python3 -B loop/proof_time.py 2026-12-04/1400 status
python3 -B loop/proof_time.py 2026-12-04/1400 stop "Derived both endpoint-order cases; see the working derivation."
```

The timer gives a UTC deadline and stores evidence for completed blocks in `runs/YYYY-MM-DD/HHMM-time.json`. Work to the deadline on substantive proof attempts, counterexamples or independent checks. Save and time-stamp checkpoints as you go, then begin the next block with the remaining allowance. Stop before a break, unrelated task or known wait. After a crash or unattended gap, use `discard "reason"` on the uncertain open block and resume from confirmed time. Recover the ledger on same-slot retries. Exclude idle time and publication administration.

At 60 minutes stop focused work, record the mathematical checkpoint and run `python3 -B loop/proof_time.py SLOT check` to validate the completed hour. Report actual time, including any overrun. Close early on an independently verified solution or when a concrete blocker prevents productive work; give the result or blocker and the actual minutes. A promising lemma is a checkpoint. Keep the question active for a later slot on the same Berlin day when a productive next step remains. Commit the ledger with the slot record.

On `PROVE` or `REVIEW`, recover the day’s selected record, its latest checkpoint and the referenced work. Plan several substantial blocks around the actual obstacle. Start with the definitions and strongest available theorem. Carry a promising argument through to a proved lemma, a precisely located gap or a counterexample to the approach. Then challenge it from another direction. An experiment should distinguish hypotheses, test a reduction or produce an independently checkable witness. Tie the scale of a computation to the decision its result will change.

While a productive next step exists and the session can continue, take it. Record the exact statement reached, attempted ideas, mathematical obstruction, evidence files and next executable step in the problem record and slot log. Preserve reusable derivations and scripts alongside the checkpoint so another session can reproduce them. Use the remaining same-day slots to work on the stated obstacle. Park an exhausted problem with a reason and a condition for revisiting it. At the end of the 20:00 slot, park any unfinished proof or review with its evidence and next step. If that slot was missed, the next real opening parks the earlier record, preserving its checkpoint, before selection for the new Berlin day.

## Review, publish and stop

Move the record to `review` once there is a complete candidate solution. An independent reviewer reconstructs it from the original definitions, tests possible counterexamples and compares its quantifiers with the selected question. Repeat the literature check before claiming a contribution. Run Lean when feasible with pinned versions, inspect axioms and name every formalized statement and every remaining written bridge. If same-day review finds a gap, restore `active` with the exact obligation while a proof slot remains. At day’s end, park the outstanding obligation.

A successful campaign ends when the selected claim or its negation has a checked proof, the significance comparison still holds, and the repository publication is verified. Publish the English overview, small proof PDF and source, runnable evidence and a separate editorial importance score in `results/`. Add its index row, set the problem to `closed`, and record the disposition and result link. Checkpoints, small examples and intermediate lemmas stay with the investigation. A separately important partial theorem can qualify on its own merits after a new selection decision with explicit narrower scope. There is no publication quota.

Write `runs/YYYY-MM-DD/HHMM.md` at the end of the session. Stage only the intended changes and push the record and any result together to `main` in [`eybmits/proofs-in-passing`](https://github.com/eybmits/proofs-in-passing). Confirm the remote commit and artifacts, then finish the session after the first success. If the branch advanced, reconcile the other work and check for duplicate claims before a fast-forward push. If an upload failed, retain the local commit for a safe retry. After the day’s selected problem is `closed` or `parked`, later slots that day report `DONE`. Selection opens again on the next Berlin day.

For the separate importance assessment, 2/10 is a narrow useful corollary, 4/10 a substantial family or sharper bound, 6/10 a recognized problem resolved and 8–10/10 a result with broad consequences. State why the actual theorem warrants its score and report verification separately. [LAIF's scoring practice](https://github.com/ssenge/LAIF#score)
