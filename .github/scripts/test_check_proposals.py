import json
from pathlib import Path
import tempfile
import unittest

from check_proposals import issues


BIND = "- Bind: fo | conditional | P2.mixed | dx != dt | open external inclusion | check | digest | exact | bound | unequal steps | Candidate | P2.lean\n"
BUDGET = """## CI budget
- Baseline: run 123, 8 jobs, 20 runs, 35 runner-minutes
- Evidence: reuse unchanged flux proof, rerun on input changes
- Preflight: compare planned dispatch to limits, reject one extra job
- Push: jobs=1 runs=0 runner-min=2
- Component: jobs=2 runs=4 runner-min=6
- Candidate: jobs=8 runs=20 runner-min=35
- Release: jobs=9 runs=21 runner-min=40
""" + BIND
UNCHANGED = "## CI budget\n- Unchanged CI: spelling only\n"


class ProposalTests(unittest.TestCase):
    def test_heading_must_be_outside_a_code_fence(self):
        with tempfile.TemporaryDirectory() as work:
            proposal = Path(work) / "sample-proposal.md"
            for hidden in ["```markdown\n## Principles compliance\n```", "    ## Principles compliance"]:
                proposal.write_text(hidden + "\n## Block coverage\n- No block impact: clarifies typography in the contributor guide\n" + UNCHANGED)
                self.assertEqual(len(list(issues(proposal))), 1)
            proposal.write_text("## Principles compliance\n## Block coverage\n- No block impact: notes only\n" + UNCHANGED)
            self.assertEqual(list(issues(proposal)), [])

    def test_coverage_requires_exactly_one_disposition_per_case(self):
        with tempfile.TemporaryDirectory() as work:
            for filename in ["wall-proposal.md", "wall-amendment.md", "wall-amendment-2.md"]:
                path = Path(work) / filename
                intro = BUDGET + BIND.replace("fo |", "muscl |") + BIND.replace("fo |", "incompatible |") + "## Principles compliance\n## Block coverage\n"
                inventory = "- Inventory: base, inspect boundary dispatch\n- Cases: fo, muscl, incompatible\n"
                first = "- Cover: fo | wall transfer | replay and reversed normal\n"
                second = "- Cover: muscl | limited trace | replay and changed trace\n"
                excluded = "- Exclude: incompatible | wrong stencil | decode refusal\n"
                path.write_text(intro + inventory + first + second + excluded)
                self.assertEqual(list(issues(path)), [])
                for invalid in ["", "- No block impact: <specific reason>", first + second,
                                inventory + first + excluded, inventory + first + second + excluded + first,
                                inventory + first + second + excluded.replace("wrong stencil", " "),
                                inventory + first + second + excluded.replace("decode refusal", ""),
                                inventory + first + second + excluded + first.replace("fo |", "unknown |"),
                                inventory + first + second + excluded + "- No block impact: bypass",
                                inventory + first + excluded + "```\n" + second + "```"]:
                    path.write_text(intro + invalid)
                    self.assertTrue(list(issues(path)), (filename, invalid))

    def test_historical_edit_and_coverage_adoption(self):
        historical = "# Wall proposal\n\nOriginal design text.\n"
        adopted = historical + ("\n## Principles compliance\n\n## Block coverage\n"
                                "- Inventory: audit wall dispatch\n- Cases: muscl\n"
                                "- Cover: muscl | wall reconstruction | replay\n")
        with tempfile.TemporaryDirectory() as work:
            for name in ("wall-proposal.md", "wall-amendment.md"):
                path = Path(work) / name
                path.write_text(historical + "\nEditorial note.\n")
                self.assertEqual(list(issues(path, historical)), [])
                self.assertTrue(list(issues(path)))
                self.assertTrue(list(issues(path, adopted)))
                path.write_text(adopted.removesuffix("- Cover: muscl | wall reconstruction | replay\n"))
                self.assertTrue(list(issues(path, historical)))
                path.write_text(adopted)
                self.assertEqual(list(issues(path, historical)), [])

    def test_ci_limits_and_historical_budget_adoption(self):
        old = ("## Principles compliance\n## Block coverage\n- Inventory: audit wall dispatch\n"
               "- Cases: fo\n- Cover: fo | wall transfer | replay\n")
        with tempfile.TemporaryDirectory() as work:
            for name in ("wall-proposal.md", "wall-amendment-2.md"):
                path = Path(work) / name
                for bad in ("", UNCHANGED, BUDGET.replace(BIND, ""), BUDGET + BIND,
                            BUDGET.replace("conditional", "certified"), BUDGET * 2, "```\n" + BUDGET + "```\n",
                            BUDGET.replace("jobs=2", "jobs=-1"), BUDGET.replace("runs=4", "runs=N"),
                            BUDGET.replace("jobs=2", "jobs=0"), BUDGET.replace("runner-min=6", "runner-min=0"),
                            BUDGET.replace("jobs=8 runs=20 runner-min=35", "jobs=0 runs=0 runner-min=0"),
                            BUDGET.replace("Candidate", "Push"), BUDGET.replace("Evidence:", "Missing:"),
                            BUDGET.replace("run 123", "<placeholder>")):
                    path.write_text(old + bad)
                    self.assertTrue(list(issues(path)), bad)
                path.write_text(old + BUDGET)
                self.assertEqual(list(issues(path)), [])
                self.assertEqual(list(issues(path, old)), [])
                path.write_text(old)
                self.assertEqual(list(issues(path, old)), [])
                self.assertTrue(list(issues(path, old + BUDGET)))

    def test_every_result_requires_principles(self):
        with tempfile.TemporaryDirectory() as work:
            result_map = Path(work) / "sample-results.json"
            results = [{"principles": [3]}, {"principles": []}, {"id": "missing"}]
            result_map.write_text(json.dumps({"results": results}))
            self.assertEqual(len(list(issues(result_map))), 2)
            result_map.write_text(json.dumps({"results": results[:1]}))
            self.assertEqual(list(issues(result_map)), [])


if __name__ == "__main__":
    unittest.main()
