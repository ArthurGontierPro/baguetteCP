# D-0300: the probing pass of root and yield (K = 300)

## (a) Instances off solves in under 20 s, rerun with BAGUETTE_PROBE_STATS=1

| mode | arm | n | share of the run in the pass, median [q1, q3] | pass CPU s, median | probes, median | failed literals, median | yield stop hit |
|---|---|---|---|---|---|---|---|
| no proof | root | 17 | 0.617 [0.413, 0.720] | 2.18 | 4917 | 113 | 0 |
| no proof | yield | 17 | 0.203 [0.059, 0.520] | 0.62 | 580 | 14 | 15 |
| proof | root | 15 | 0.483 [0.238, 0.638] | 2.96 | 4703 | 20 | 0 |
| proof | yield | 15 | 0.184 [0.025, 0.398] | 1.06 | 580 | 14 | 13 |

## (b) The pass alone on the 81 instances (BAGUETTE_NODE_LIMIT=1, no proof)

| arm | n | pass CPU s, median [q1, q3] | probes, median | failed literals, median | budget ended it | yield stop ended it |
|---|---|---|---|---|---|---|
| root | 81 | 1.875 [1.218, 3.680] | 4844 | 69 | 52 | 0 |
| yield | 81 | 0.625 [0.122, 1.833] | 580 | 13 | 15 | 64 |

yield / root per instance, median [q1, q3]: probes 0.426 [0.069, 0.764], failed literals 0.963 [0.150, 1.000] (instances with a failure), pass CPU 0.459 [0.133, 0.848].

