# Topic-level novelty search for f(n)

2026-11-15. A bounded search of forward citations and topic indexes for
the lower bound f(n) >= 2^n + ⌈(2^n - 2n)/(n - 1)⌉ (n >= 2) and for
anything stronger.

Marks: [c] quoted as read at the source named; [c-z] from a zbMATH
Open record; [d] a deduction, shown here.

f(n) is the fewest edges of a spanning subgraph of Q_n with diameter n;
un^-(Q_n) = D0(Q_n) = n 2^(n-1) - f(n).

## Answers

1. **Theorem 1's bound, or any lower bound at least as strong for some
   n >= 4: not found in a bounded search.** The strongest lower bounds on
   f(n) met in any source are the 1995 one and Nenadov, Sawhney, Sudakov
   and Wagner's. The published version of the latter (EJC 27(3) (2020),
   #P3.3, Proposition 10) gives the same bound as arXiv 1910.09868,
   Proposition 4.2 [c].
2. **A lower bound better than the 1995 one, after 2019 or at any time:
   not found in a bounded search.** Of the post-2019 works touching the
   problem, the EJC paper proves 2^n + (2^n - 1)/(2n) - 1 [c]. A 2026
   set of lecture notes restates PatternBoost's account (below) and
   proves nothing. Every other post-2019 hit concerns another quantity.
3. **A value of f(5), or a lower bound on f(5) above 35: not found in a
   bounded search.** The lower bounds found give 35 at n = 5 [d]: the
   1995 bound gives 31 + ⌈31/9⌉ = 35 and the EJC bound
   32 + ⌈31/10⌉ - 1 = 35. The 2026 lecture notes say only "For d = 5,
   the conjectured construction appears optimal" [c], a restatement of
   PatternBoost's "it seems", not a value or a proof.
4. **A statement that the 1995 bound on un^-(Q_n) is not attained, or a
   new exact small-n value: not found in a bounded search.** The only
   small-n values met remain those already known to us: Bass and
   Sudborough's tables (2000, 2003), which print the 1995 upper bound as
   attained (refuted at n = 4 by our checked f(4) = 20), and PatternBoost's d = 6
   construction as restated. No source found notes that the tables are
   wrong.

## Sources read in this search

Status words: read in full / in part / not read.

### Forward citations (OpenAlex `filter=cites:`)

Record ids: the 1995 paper W2067391521 (16 cited-by on its record, 17
listed), the 1992 paper W2065954319 (30 listed), Nenadov et al.
W2981583456 (the EJC record that OpenAlex merges with arXiv 1910.09868;
2 listed), the 1996 paper W4254105230 (13 listed), Bass and Sudborough
2003 W4252973942 (7 listed) and its 2006 World Scientific book version
W2131421992 (3 listed). All titles were read (`src-cites-*`). New to
us and touching the topic:

- **Jasim (2026), "A Proposed Method by Using the Adjacency Matrix to
  Solve the Edges Deletion Problem of Complete Graphs"**, J. Kufa Math.
  Comput. 12(1), DOI 10.31642/jokmc/2018/120101 (cites 1992 and 1995).
  Abstract read on OpenAlex [c]: the "maximum diameter fn(tt) of the
  modified graph G ... which resulted from removing t edges from the
  complete graph Kn". Another quantity. [d] This is very likely the
  "J. Kufa Math. Comput. 12(1) (2025) 1-5" that `reading-1.md` quotes,
  so it was not refetched. Status: read in part (abstract).
- **Bass and Sudborough, "Link-Disjoint Regular Spanning Subnetworks of
  Hypercubes"** (W134272298, no year; cites 1992, 1995 and 1996).
  Abstract read on OpenAlex [c]: the links of Q_n are "divided into k
  disjoint sets ... such that the nodes of Q n and the links of any S
  form a regular spanning subnetwork", built from link-disjoint Hamilton
  cycles. Its only listed copy is a CiteSeerX record: CiteSeerX answered
  404, the Wayback availability API found no snapshot, and the Wayback
  CDX was offline (503). Status: read in part (abstract, truncated).
  Whether it repeats the authors' Table 1 is not known.
- Vacek (2005), "Diameter-invariant graphs", Math. Bohem. 130, open
  (dml.cz). Full text grepped [c]: it lists the 1992 paper as [8] in its
  bibliography, and grep finds no use of [8] in its text; it credits
  "the concept of changing and unchanging of a graphical invariant" to
  Harary [9] (1982). Nothing on Q_n's values. Status: read in part (grep
  of extracted text).
- Gliviak et al. survey (2000), "On radially extremal graphs and
  digraphs, a survey", Math. Bohem. 125, open. Grepped: cites the 1992
  paper as [15], beside [6] and [18], for changing invariants; nothing
  more on hypercubes. Status: read in part (grep).
- "Some diameter notions in lexicographic product of graphs", EJGTA 6(2)
  (2018), open. Grepped [c]: "Graham and Harary studied the diameter
  variability of hypercubes in [4]." Status: read in part (grep).
- "Tree Spanners of Simple Graphs" (Toronto thesis, 2013), open.
  Grepped: cites the 1992 paper in its bibliography only. Status: read
  in part (grep).
- Abstracts only (OpenAlex), all another quantity: Ju-Wang-Chang 2014
  (already read), "Unchanging the diameter of k-ary n-cube networks with
  faulty vertices" (2014; vertex faults), "Changing the diameter of the
  locally twisted cube" (2012), "Changing the Diameter in a Diagonal
  Mesh Network" (2013), "The diameter variability of the Cartesian
  product of graphs" (2013), "Diameter vulnerability of directed cycles
  and directed tori" (2012), "Some diameter notions of Fibonacci cubes"
  (2018), Bass and Sudborough's ICPP pancake paper, "Hypercube subgraphs
  with local detours" (1999), "On k-detour subgraphs of hypercubes"
  (2007; also its zbMATH review [c-z]), "Radius-invariant graphs"
  (2004).
- "On 2-detour subgraphs of the hypercube", Graphs Combin. (2008):
  abstract read on Springer's page [c]: each 2-detour subgraph of Q_n
  "has at least clog2 n · 2 n edges" (superscripts lost in the page's
  metadata). Another quantity (detours), proving the 1996 paper's
  conjecture. Status: read in part (abstract).
- No abstract reachable: Ramras, "Minimum cutsets in hypercubes" (2004;
  cites 1992, 1995 and 1996; Crossref holds no abstract and zbMATH
  withholds the summary), "Some diameter notions of the generalized
  Mycielskian" (2017), "Changing the diameter of graph products" (2001),
  "Bounded edge-connectivity and edge-persistence of Cartesian product
  of graphs" (2009). Status: not read.
- The 2003 paper's 7 citers and the book version's 3 concern
  decompositions and factorizations by title. Nenadov et al.'s 2 citers
  are PatternBoost and a partitions paper.

### Nenadov, Sawhney, Sudakov and Wagner, EJC version

"Bounded Degree Spanners of the Hypercube", Electron. J. Combin. 27(3)
(2020), #P3.3, DOI 10.37236/9074, open (`src-ejc-nssw2020`). Read §5
(page 11) in extracted text [c]:
- "Question 9 (Erdős–Hamburger–Pippert–Weakley [16]). What is the least
  possible number of edges in a graph G ⊂ Qn that has diameter n?"
- "They observed that there is such a graph G ⊂ Qn with 2n + ⌊n/2⌋ − 2
  edges" (the text layer loses the superscripts and the binomial).
- "Proposition 10. If G ⊂ Qn has diameter n then e(G) ⩾ 2n + Θ 2n";
  the proof ends with e(G) ⩾ 2^n + (2^n − 1)/(2n) − 1 (superscripts lost
  in extraction, restored by [d] from the proof's steps: minimum degree
  2, a BFS layer of size at least (2^n − 1)/n, distinct leaves).
- [d] The bound equals arXiv 1910.09868's Proposition 4.2. The published version does not cite the 1995 or 1992
  papers (grep finds no Bouabdallah or Graham in its text), and
  attributes the question to the 1996 paper (its [16]).
Status: read in part (§5 and the grep of the whole).

### PatternBoost's citers (OpenAlex, 65 listed)

All 65 titles read and all OpenAlex abstracts grepped for "hypercube"
and "diameter" (our own listing). Beyond 12 full texts read before, these full
texts were grepped for "diameter", "Graham", "Harary", "Nenadov",
"spanning subgraph" or "hypercube":
- **"Lectures on AI for Mathematics"**, arXiv 2604.11504 (2026), pages
  114-115 [c]: "3. Breakthrough Problem: Minimum Number of Edges in
  Spanning Subgraphs of Hypercubes. This is a 30-year-old problem:
  concerning how many edges must be retained in a d-dimensional
  hypercube so that its spanning subgraph still has diameter d. A
  conjecture estimates that such a subgraph must have at least
  2^d + C(d, d/2) − 2 edges. For d = 5, the conjectured construction
  appears optimal. But when the authors applied PatternBoost to d = 6,
  the method successfully found a construction with only 81 edges ...
  thereby disproving the conjecture." (binomial restored from the
  layout; the text layer prints it on two lines). [d] A restatement of
  PatternBoost, with no proof, value or lower bound. Status: read in
  part (the section).
- "Mathematical exploration and discovery at scale", arXiv 2511.02864
  (the PNAS 2026 paper's preprint): no hit on the problem.
  "Flow-based Extremal Mathematical Structure Discovery" (2601.18005),
  Int2Int (2502.17513), PACE (2610.33690), "A Note on Small Percolating
  Sets on Hypercubes via Generative AI" (2411.19734), "Learning to
  Disprove" (2603.19514), "Autonomous Research Agents" survey
  (2608.05179), "Formal Mathematical Reasoning" (2412.16075), the
  MATRIX-MFO workshop report (EMS Press) and "AI for Mathematics:
  Progress, Challenges, and Prospects" (s-rsa.com): no hit on this
  problem. Status: read in part (grep of extracted text).
- "Mathematics and Machine Creativity" (arXiv 2412.16543 by OpenAlex):
  404 at both arXiv hosts. Not read.

### Other works opened

- "Spanners for some networks derived from hypercubes", SFU thesis
  (2006), open: grepped; multiplicative and additive spanners of
  hypercube variants, citing Liestman and Shermer. Not this problem.
  Status: read in part (grep).
- Madani, "Généralisations d'hypercubes et de (0, 2)-graphes", thesis,
  Grenoble 1 (1994), HAL tel-00344544, a scanned PDF with no text layer.
  Its bibliography pages 119-122 were rendered and read as images
  (`render-hal/`): no Bouabdallah, Delorme, Djelloul, Graham or Harary
  entry between "Berrachedi" and "Biggs" or between "Foldes" and
  "Laborde". Status: read in part (bibliography).
- "The vulnerability of the diameter of enhanced hypercubes", arXiv
  1604.02906: abstract [c]; wide and fault diameters. Another quantity.
- "Pruning Generalized Hypercube Interconnection Networks for Diameter
  Preservation: RedCube" (ICCA 2018), abstract on OpenAlex [c]: a
  "pruning" algorithm for generalized hypercubes, "In some identified
  and specified cases, the network diameter is maintained." No bound on
  Q_n stated in the abstract. Status: read in part (abstract); closed.
- Three thesis abstracts (OpenAlex): Johnston, Oxford 2021; Kao,
  theses.fr 2022; Özkahya, Illinois 2010. None treats this problem.
- **Harary, "Recent results and unsolved problems on hypercube
  theory"**, in Graph theory, combinatorics, and applications, Vol. 2
  (Wiley, 1991) 621-632, Zbl 0840.05092. Summary [c-z]: "Finally
  several new elementary problems on changing and unchanging the
  diameter of a hypercube are given." The body is not online by any
  route tried. Status: read in part (summary). [d] It predates the 1992
  paper and may pose the problem; it cannot hold a post-1995 bound.

## Queries and counts

Counts are as each service reported (OpenAlex `meta.count`, arXiv
`totalResults`, Crossref `total-results`, zbMATH `nr_total_results`,
Stack Exchange items returned). Titles of every returned hit were read;
hits read further are named above.

arXiv API (titles and abstracts, newest first, up to 60 or 100):
- `ti:hypercube AND abs:diameter` (23)
- `abs:"diameter-preserving"` (4)
- `abs:hypercube AND abs:diameter AND abs:deletion` (2)
- `abs:hypercube AND abs:diameter AND abs:removing` (4)
- `abs:"diameter vulnerability"` (0)
- `abs:"diameter variability"` (3)
- `abs:"Graham and Harary"` (0)
- `abs:hypercube AND abs:diameter AND abs:"minimum number of edges"` (1)
- `abs:hypercube AND abs:diameter AND abs:sparse` (2)
- `abs:unchanging AND abs:diameter` (68, all off topic)
- `abs:"spanning subgraph" AND abs:"same diameter"` (0)
- `abs:hypercube AND abs:diameter AND abs:"fewest edges"` (0)
- `abs:cube AND abs:diameter AND abs:"spanning subgraphs"` (0)
- `cat:math.CO AND abs:hypercube AND abs:diameter` (45)
- title lookup "Mathematical exploration and discovery at scale" (1)

OpenAlex `search=` (first 25 by relevance read):
- hypercube spanning subgraph diameter minimum edges (942)
- diameter-preserving spanning subgraph hypercube (538)
- edge deletion preserving diameter hypercube (309)
- unchanging the diameter hypercube (68)
- removable edges hypercube diameter (4363; first 12 read)
- sparse spanning subgraph hypercube same diameter (474; first 12)
- diameter vulnerability hypercube edge deletion (99; first 12)
- suppression aretes diametre hypercube (11; 8 shown)
- maximum number of edges deleted without increasing diameter (27862;
  first 12)
- hypercube diameter spanning subgraph edges lower bound, from 2019
  (470; first 18)
- Graham Harary hypercube diameter conjecture (44; first 10)
- minimum size spanning subgraph same diameter cube, from 2019 (486;
  first 12)
- Hamilton decompositions n/2-factorizations hypercubes (259; a title
  lookup, to find the 2003 record)

Crossref `query.bibliographic=` (no mailto; first 20):
- hypercube spanning subgraph diameter minimum edges (196195)
- edge deletion preserving diameter hypercube (443172)
- removable edges hypercube without increasing diameter: 429 first,
  then 668890 on retry
- diameter vulnerability hypercube edge deletion: 429 first, then
  458703 on retry
- unchanging diameter hypercube spanning subgraph (79056)
- one DOI lookup (Ramras 2004: no abstract)

zbMATH Open API (`document/_search`):
- hypercube diameter deletion (8)
- unchanging diameter (6)
- cube diameter edges deleted (3)
- detour subgraphs hypercube (3)
- hypercube spanning subgraph diameter: 502, then 8 on a reordered
  retry
- hypercube removable edges: 404 (no results)
- `ci:0836.05041` and `ci:822833` (citing-document search): 404 both,
  so the field syntax is probably wrong; zbMATH forward citations were
  not obtained.

HAL API: hypercube AND diamètre AND arêtes (1, Madani 1994); hypercube
AND diameter AND "spanning subgraph" (0).

Stack Exchange API (no key): mathoverflow "hypercube diameter spanning
subgraph" (1), "hypercube remove edges diameter" (0), "hypercube
diameter" (6); math.stackexchange "hypercube diameter spanning
subgraph" (0), "hypercube remove edges diameter" (0), "hypercube delete
edges diameter" (0), "hypercube diameter edges" (5), "Graham Harary
diameter" (0). None treats the problem.

DBLP: see failed routes.

## Failed routes

- DBLP search API: 202 with an Anubis "Making sure you're not a bot!"
  page (3 queries), then 429 (2). Not passed; DBLP was not searched.
- Semantic Scholar: the 1996 paper's citations by DOI, 404 (DOI not
  found); paper search, 429. Not retried further.
- Crossref: 429 twice, both successful on one retry after 20 s.
- Wayback CDX: 503 "Temporarily Offline". Availability API: no snapshot
  for the CiteSeerX PDF of the link-disjoint paper.
- CiteSeerX: 404, so nothing was read from it.
- Cochin University repository (two theses that OpenAlex lists among
  "unchanging the diameter hypercube" hits): connection refused.
- arXiv 2412.16543: 404 at export.arxiv.org and arxiv.org.
- zbMATH API: one 502, one 404, and the citation-field searches above.

`routes-2.log` by HTTP status: 86 answered 200, 3 answered 202, 7
answered 404, 5 answered 429, one 502, one 503, and 2 failed to connect
(000).

## Not verified

- The search is bounded: the queries and citation lists above, not a
  survey. "Not found" means not found here.
- The bodies of the 1992, 1995, 1996 and 1997 papers, Harary's 1991
  survey, Djelloul's thesis, Ramras (2004), Bass and Sudborough's
  link-disjoint paper and 2002 paper, and Jasim and Najim (2024) remain
  unread. Any of them could state a small-n value or a sharper bound.
- OpenAlex's citation lists are incomplete: they hold only the citing
  works OpenAlex has linked. zbMATH's citing-document lists were not
  obtained, and DBLP was not searched.
- Google Scholar and the publishers' "cited by" pages were not used.
- Full texts were checked by grep of extracted text, not read through.
  Superscripts and binomials are lost in extraction; where a formula is
  restored it is marked [d].
- The identity of the 2026 Kufa paper with the one `reading-1.md`
  quotes is inferred from the volume and issue, not checked against its
  text.
- Whether arXiv 1910.09868 v1 and the EJC version differ elsewhere was
  not checked; only the diameter section was compared.
