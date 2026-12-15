# Autonomous mission, long term (from 2026-12-15): an efficient solver with higher-level explanations

Asked by the user on 2026-12-15, before leaving for a long time (a move), in French, verbatim: "Je vais devoir partir
pour une longue durée (déménagement). Je te propose de continuer à travailler sur baguette au fil du temps. Je pourrai
lire et update le repo depuis ailleurs mais je n'aurai plus accès à fata pendant un moment. Vu que le contexte de cette
session, l'orchestrateur est celui qui se fera recompacter plusieurs fois, je compte sur toi pour ne pas perdre de vue
l'objectif de baguette. Un solveur efficace qui fait des explications de plus haut niveau. Donc optimisation du solveur
et exploration sont tes missions à long terme. Pense aussi à bien push régulièrement si tu veux que je puisse donner des
feedback interposés."

The previous mission (2026-12-04, PB explanations and the correct backjump) is done except its step F, and is in
`docs/history/PLAN-AUTONOME-2026-12-04.md` with its findings log. Its "established with the user" section still holds.

## The goal, for every session that reads this after a compaction

baguette is a CP solver whose point is HIGHER-LEVEL EXPLANATIONS: a propagator explains a pruning by the inequality it
rests on (a Hall set, an energy window, a linear row), the conflict analysis is ONE PB analysis that reads those
inequalities with a clause as their degree-1 case, and every answer carries a VeriPB proof the checker accepts. The
two long-term missions, in balance:

1. **Optimisation**: the solver efficient, measured by the number of VERIFIED Challenge answers (solved with proof AND
   accepted by VeriPB within the hour) and by the answers without proof. Series history: D-0378 566 verified, D-0389 577,
   D-0395 589 (665 complete without proof). Levers so far: the proof's cost to write (D-0384, D-0391), its cost to check
   (D-0387's pool, D-0393's hints), the encoding (D-0385, D-0394), memory (D-0394's Vread leak).
2. **Exploration**: explanations of a higher level than clauses, and what they buy. Measured so far under the default:
   richer all_different, element and cumulative rows did not help the search at the 50-term cap (D-0368, D-0377 to
   D-0383); that is a cost to explain (the price of long rows, the cap), not a refutation of the principle (CLAUDE.md, "A
   number holds in the context it was measured in"). Keep exploring: which explanations make the PB analysis learn
   stronger constraints, at what price, on which families.

Neither mission is sacrificed to the other: an optimisation that removes an explanation's strength is not a win, and an
exploration is judged on the same verified count and search measures as everything else.

## How the work runs while the user is away

- `~/.baguette-autonome` exists: CLAUDE.md's "Mode autonome" applies (no question; a default change is an `[AUTONOME]`
  D-record written before the work, with its revert; at most 3 TODO rows added per autonomous run). Every rule of
  CLAUDE.md and of the user's global instructions holds, the node rules above all.
- **The user reads and writes the repo from elsewhere, through GitHub** (remote `github`, git@github.com:ArthurGontierPro/baguetteCP.git).
  - Push `main` to `github` after every gated merge AND after every update of the summary (`### POUR TON RETOUR` in
    WORKLOG.md), so that what the user reads is current.
  - At every wake, `git fetch github` and look for commits that are not ours (`git log main..github/main`). The user's
    feedback goes in `docs/RETOURS.md` (or any commit they push). Merge their commits into main first, read what they
    ask, act on it, and answer in `docs/RETOURS.md` under their entry. Their word overrides this plan.
- **The hourly wake-up** (CronCreate, session-only) expires 7 days after it is created. Recreate it at least every 5 days
  (the date of the last creation is in the log below). If it lapses, nothing wakes the session.
- **Agents**: at most two or three at a time, each with its D-number reserved, its claim, its node (fataepyc-04 and -07
  for campaigns, -06 for gates), a rule for any default change written before its decisive runs. Every merge gated on a
  fresh clone and recorded. A Challenge series after every change that moves the solver or its proof on purpose.
- **The summary for the user** (`### POUR TON RETOUR` in WORKLOG.md) stays current, in French, without project jargon:
  the headline numbers first, then what was done, what runs, the decisions taken alone and their revert, the questions
  waiting for the user.

## Open threads (rolling; add at the bottom, tick with the commit when done)

- [x] D-0397 agent-hints (7c49fdb4): BAGUETTE_HINTS built, off; checks 0.80 on fresh controls but the solve 1.08 to 1.19
      (the sufficiency simulation), so criterion 5 fails. sdn-chain 2 460 s to 69 s.
- [ ] Hints at a price the solve can afford: only the sites with the largest check gain per solve cost (the big-M
      reified rows of sdn-chain and bnn-planner, the learned clauses), or a cheaper sufficiency check (D-0397 section 7).
- [ ] Waiting for the user: send D-0390's VeriPB patch (`bench/tuning/isfam/veripb-hybrid.patch`) to the checker's
      authors? Make BAGUETTE_INVERSE_AMO the default (D-0396: faster on every axis, failed only the +3 verified criterion)?
- [ ] The 15 answers complete with proof whose check reaches the hour (D-0395): groupsplitter 4, mario 3, elitserien 3,
      kidney-exchange 2, code-generator, flowshop-workers, sdn-chain; VeriPB's 64 GB memory deaths (road-cons, table-layout).
- [ ] l2p13 lost under BAGUETTE_ELEMENT_SCALE (four times the nodes without proof, D-0395).
- [ ] The answers complete without proof but not with (665 against 589 + 15 at the hour): profile again on the binary of
      D-0395 (D-0391's method).
- [x] D-0398 agent-explore (db1f0b22): genuine rows 2.6 to 12 % of learned constraints (54 to 82 % of analyses give up at
      the cap), each row used 3 to 7 times a clause's; clauses alone 1.065 times the nodes; uncapping the working row makes
      rows the majority without moving the search. BAGUETTE_PB_LONG_CONFLICT built, off.
- [x] D-0400 (2e0b4b20): the analysis acts only through its rows; with seeds the default does not beat clauses alone;
      74 % of a row's prunings the clause would not make, yet the search does not move. Hypothesis: the model's propagators
      make them a few runs later at the same node; only a cut would steer.
- [ ] D-0400 section 6: the fixpoint test (mask the row, does the node reach the same bound?), reductions that round
      (partial weakening before division), learned rows that combine several constraints; more seeds before reading the 6 %.
- [ ] Exploration: the explanations' strength. Which families' PB analyses give up at the 50-term cap and what a longer or
      reduced row would learn there (D-0379, D-0382); Hall-set and energy reasons under the current default; the sparse
      ladder (M8-bits-encoding-T9); inverse(x, x) posting all_different twice (D-0396 section 7).
- [ ] The solver without proof: speed per node against Chuffed and GCS (the README's comparison), the search on the
      families where baguette trails.

## Log (newest last)

- 2026-12-15 12:51 mission set by the user; the 2026-12-04 plan archived to docs/history/; docs/RETOURS.md created for the user's feedback through GitHub; the hourly wake-up recreated (job 841b51a8, expires about 2026-12-22, recreate by 2026-12-20).
- 2026-12-15 12:52 agent-explore launched (D-0398, wave241-explore from 5518ed7b, fataepyc-04).
- 2026-12-15 13:23 D-0397 merged (7c49fdb4), BAGUETTE_HINTS off (criterion 5: solve 1.08 to 1.19). Gate 258 launched 13:24.
- 2026-12-15 13:25 agent-hints resumed on D-0399 (wave242-hints2 from 33f8db83, fataepyc-07): the hints by site or with a cheaper sufficiency check.
- 2026-12-15 13:43 D-0398 merged (db1f0b22); gate 259 queued behind gate 258.
- 2026-12-15 13:44 agent-explore resumed on D-0400 (wave243-explore2 from 838feef7, fataepyc-04): D-0398 section 8.
- 2026-12-15 13:51 gate 258 green (main 7c49fdb4, new binary 2e8aae7a, artefacts byte-identical, 393/393, 377/377, scaling ok); gate 259 launched 13:51 on db1f0b22.
- 2026-12-15 14:14 D-0400 merged (2e0b4b20); gate 260 queued behind gate 259.
- 2026-12-15 14:15 agent-explore resumed on D-0401 (wave244-explore3 from b955dedc, fataepyc-04): the fixpoint test, then cuts.
- 2026-12-15 14:18 gate 259 green (main db1f0b22, new binary cdd125f1, artefacts byte-identical, 393/393, 377/377, scaling ok); gate 260 launched 14:18 on 2e0b4b20.
