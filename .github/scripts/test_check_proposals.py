import json
from pathlib import Path
import tempfile
import unittest

from check_proposals import issues


class ProposalTests(unittest.TestCase):
    def test_heading_must_be_outside_a_code_fence(self):
        with tempfile.TemporaryDirectory() as work:
            proposal = Path(work) / "sample-proposal.md"
            proposal.write_text("```markdown\n## Principles compliance\n```\n")
            self.assertEqual(len(list(issues(proposal))), 1)
            proposal.write_text("## Principles compliance\n")
            self.assertEqual(list(issues(proposal)), [])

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
