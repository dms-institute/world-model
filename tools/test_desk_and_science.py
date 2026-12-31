import json
import shutil
import tempfile
import unittest
from pathlib import Path

from fel import Environment, FLError, check_proof, contradict
from gate import Gate
from verify_pr import verify
from wmfs import Checker, compare
from wmfs_desk import build_desk, compute_metrics, render_html, replaces


class TestReplaces(unittest.TestCase):
    def test_only_an_equal_or_stronger_claim_replaces(self):
        informal = {"form": "informal", "checked": None}
        fel = {"form": "fel", "checked": None}
        proved = {"form": "fel", "checked": {"verifier": "fel-0.1", "ref": "proofs/x.json"}}
        self.assertTrue(replaces(fel, informal))
        self.assertTrue(replaces(proved, fel))
        self.assertFalse(replaces(informal, fel))
        self.assertFalse(replaces(fel, proved))
        self.assertFalse(replaces(informal, proved))


class TestScienceFEL(unittest.TestCase):
    def env_from(self, texts_and_meta):
        defs = []
        for idx, item in enumerate(texts_and_meta):
            rec = {
                "id": f"sha256:{idx:064x}",
                "kind": "definition",
                "subkind": item.get("subkind", "word"),
                "term": item["term"],
                "slots": item.get("slots", []),
                "supersedes": None,
                "owner": "test",
                "author": "test",
                "at": "2026-12-07T00:00:00Z",
                "form": "fel",
                "text": item["text"],
            }
            if "lean" in item:
                rec["lean"] = item["lean"]
            defs.append(rec)
        env = Environment(defs)
        self.assertEqual(env.errors, {})
        return env, defs

    def test_scientific_notation_and_rc_time_constant(self):
        env, defs = self.env_from([
            {"term": "neuron", "text": "A neuron is a kind of object."},
            {"term": "n1", "text": "A neuron named n1."},
            {"term": "resistance_of", "text": "The resistance of a neuron N is a resistance.", "slots": [{"name": "N", "type": "neuron"}]},
            {"term": "capacitance_of", "text": "The capacitance of a neuron N is a capacitance.", "slots": [{"name": "N", "type": "neuron"}]},
            {"term": "tau_of", "text": "The time_constant of a neuron N is a time.", "slots": [{"name": "N", "type": "neuron"}]},
        ])
        p1 = "The resistance of n1 is 1.0e2 Mohm."
        p2 = "The capacitance of n1 is 2.0e2 pF."
        p3 = "The time_constant of n1 is the product of the resistance of n1 and the capacitance of n1."
        goal = "The time_constant of n1 is 20 ms."
        premises = {"p1": env.parse(p1).ast, "p2": env.parse(p2).ast, "p3": env.parse(p3).ast}
        proof = {
            "steps": [
                {"rule": "premise", "record": "p1", "statement": p1},
                {"rule": "premise", "record": "p2", "statement": p2},
                {"rule": "premise", "record": "p3", "statement": p3},
                {"rule": "compute", "from": [1, 2, 3], "statement": goal},
            ]
        }
        check_proof(env, proof, env.parse(goal).ast, premises, {d["id"]: d for d in defs})

    def test_strict_inequalities_and_contradiction(self):
        env, defs = self.env_from([
            {"term": "signal", "text": "A signal is a kind of object."},
            {"term": "s1", "text": "A signal named s1."},
            {"term": "rate_of", "text": "The bit_rate of a signal S is an information_rate.", "slots": [{"name": "S", "type": "signal"}]},
        ])
        p1 = "The bit_rate of s1 is greater than 10 Mbps."
        p2 = "The bit_rate of s1 is at most 10 Mbps."
        self.assertTrue(contradict([env.parse(p1).ast, env.parse(p2).ast]))

        # Non-strict >= 10 Mbps must NOT prove strict > 10 Mbps.
        ge_stmt = "The bit_rate of s1 is at least 10 Mbps."
        premises = {"p1": env.parse(ge_stmt).ast}
        bad_proof = {
            "steps": [
                {"rule": "premise", "record": "p1", "statement": ge_stmt},
                {"rule": "compute", "from": [1], "statement": p1},
            ]
        }
        with self.assertRaises(FLError):
            check_proof(env, bad_proof, env.parse(p1).ast, premises, {d["id"]: d for d in defs})

        # Strict > 10 Mbps DOES prove > 5 Mbps and >= 10 Mbps.
        premises_gt = {"p1": env.parse(p1).ast}
        good_proof = {
            "steps": [
                {"rule": "premise", "record": "p1", "statement": p1},
                {"rule": "compute", "from": [1], "statement": "The bit_rate of s1 is greater than 5000 kbps."},
            ]
        }
        check_proof(
            env, good_proof,
            env.parse("The bit_rate of s1 is greater than 5000 kbps.").ast,
            premises_gt, {d["id"]: d for d in defs},
        )

    def test_cross_unit_compare(self):
        self.assertEqual(
            compare({"quantity": "tau", "value": "20", "unit": "ms", "uncertainty": "1"},
                    {"quantity": "tau", "min": "0.015", "max": "0.025", "unit": "s"}),
            "inside",
        )
        self.assertEqual(
            compare({"quantity": "erasure_energy", "value": "2.95", "unit": "zJ", "uncertainty": "0.05"},
                    {"quantity": "erasure_energy", "min": "2.8e-21", "max": None, "unit": "J"}),
            "inside",
        )
        self.assertEqual(
            compare({"quantity": "speed", "value": "35000", "unit": "km/s"},
                    {"quantity": "speed", "min": None, "max": "3e7", "unit": "m/s"}),
            "outside",
        )
        # Incompatible dimensions still return None.
        self.assertIsNone(
            compare({"quantity": "v", "value": "5", "unit": "mV"},
                    {"quantity": "v", "min": "1", "max": "10", "unit": "mA"}),
        )


class TestGateDeskAndPR(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="wmfs-test-"))
        self.wm = self.tmp / "Test_WM"
        (self.wm / "definitions").mkdir(parents=True)
        (self.wm / "wmfs.json").write_text(json.dumps({"format": "0.2", "name": "Test Science WM", "owner": "gate-bot"}) + "\n")
        (self.wm / "hypotheses.jsonl").write_text("")
        (self.wm / "observations.jsonl").write_text("")
        (self.wm / "archived-ids.txt").write_text("")

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_gate_regime_conditions_desk_and_pr_verify(self):
        gate = Gate(self.wm, author="agent-alpha", definitions_file="definitions/physics.jsonl")
        proposals = [
            {"kind": "definition", "term": "particle", "text": "A particle is a kind of object."},
            {"kind": "definition", "term": "p1", "text": "A particle named p1."},
            {"kind": "definition", "term": "speed_of", "text": "The speed of a particle P is a velocity.", "slots": [{"name": "P", "type": "particle"}]},
            {
                "kind": "definition", "term": "non_relativistic_regime", "subkind": "assumption",
                "text": "The speed of p1 is at most 3e7 m_per_s.",
                "regime": [{"quantity": "speed", "min": "0", "max": "3e7", "unit": "m/s"}],
            },
            {
                "kind": "observation", "form": "fel", "text": "The speed of p1 is 1000 m_per_s.",
                "measured": {"quantity": "speed", "value": "1", "unit": "km/s", "uncertainty": "0.1"},
                "conditions": "vacuum beamline at 300 K",
            },
            {
                "kind": "hypothesis", "form": "fel", "text": "The speed of p1 is less than 2000 m_per_s.",
                "from": ["#4"],
                "prediction": {"quantity": "speed", "min": "0", "max": "2000", "unit": "m/s"},
                "proof": {
                    "steps": [
                        {"rule": "premise", "record": "#4", "statement": "The speed of p1 is 1000 m_per_s."},
                        {"rule": "compute", "from": [1], "statement": "The speed of p1 is less than 2000 m_per_s."},
                    ]
                },
            },
        ]
        all_records, problems = gate.add(proposals)
        self.assertEqual(problems, [])
        obs_id = all_records[4]["id"]
        hyp_id = all_records[5]["id"]

        # Snapshot base before second contributor adds computed evidence
        base_copy = self.tmp / "Base_WM"
        shutil.copytree(self.wm, base_copy)
        ev_records, problems = Gate(self.wm, author="agent-beta").add([{
            "kind": "hypothesis", "form": "informal",
            "text": "Measured speed (1 km/s +/- 0.1) lies inside [0, 2000] m/s.",
            "from": [obs_id],
            "evidence": {"observation": obs_id, "hypothesis": hyp_id, "relation": "supports", "method": "computed"},
        }])
        self.assertEqual(problems, [])

        res, code = verify(self.wm, base=base_copy)
        self.assertEqual(code, 0)
        self.assertTrue(res["accepted"])
        self.assertEqual(res["delta"]["predictions_scored"], 1)

        checker = Checker(self.wm)
        rep = checker.run()
        self.assertIsNotNone(rep)
        metrics = compute_metrics(checker, report=rep)
        desk = build_desk(checker, report=rep)
        self.assertEqual(metrics["totals"]["verified_claims"], 1)
        self.assertEqual(metrics["totals"]["predictions_supported"], 1)
        html_out = render_html(desk, metrics)
        self.assertIn("Test Science WM", html_out)

        # Mutating an existing line must fail PR verification with E_HISTORY.
        hpath = self.wm / "hypotheses.jsonl"
        hpath.write_text(hpath.read_text()[:-5] + "xxxx\n")
        bad_res, bad_code = verify(self.wm, base=base_copy)
        self.assertEqual(bad_code, 1)
        self.assertFalse(bad_res["accepted"])

    def test_points_spam_resistance_and_retroactive_origin_bonus(self):
        # Spammer adds 3 unused definitions -> must earn 0 points
        _, problems = Gate(self.wm, author="spammer-human").add([
            {"kind": "definition", "term": "junk_a", "text": "A junk_a is a kind of object."},
            {"kind": "definition", "term": "junk_b", "text": "A junk_b is a kind of object."},
            {"kind": "definition", "term": "junk_c", "text": "A junk_c is a kind of object."},
        ])
        self.assertEqual(problems, [])

        # Human proposes a plain-English idea (0 pts upfront)
        idea_added, problems = Gate(self.wm, author="david").add([
            {"kind": "definition", "term": "concept_space", "text": "A concept_space is a kind of object."},
            {"kind": "hypothesis", "form": "informal", "from": ["#0"],
             "text": "Geometric cognition: intelligence and creativity act as flows on concept_space.",
             "prediction": {"quantity": "flow_gain", "min": "0.1", "max": None, "unit": "ratio"}},
        ])
        self.assertEqual(problems, [])
        idea_id = idea_added[1]["id"]

        # Before any agent tests the idea, david has 0 pts and spammer-human has 0 pts
        c0 = Checker(self.wm)
        m0 = compute_metrics(c0)
        by_a0 = {l["author"]: l for l in m0["leaderboard"]}
        self.assertEqual(by_a0["spammer-human"]["points"], 0)
        self.assertEqual(by_a0["david"]["points"], 0)
        self.assertEqual(by_a0["david"]["role"], "human")

        # An AI agent empirically scores david's prediction -> agent gets +15 pts, david gets +25 retroactive origin pts!
        base_copy = Path(self.tmp) / "before_agent"
        shutil.copytree(self.wm, base_copy)
        obs_added, problems = Gate(self.wm, author="claude-opus").add([
            {"kind": "observation", "form": "informal",
             "text": "Ablation benchmark measured flow_gain = 0.25.",
             "measured": {"quantity": "flow_gain", "value": "0.25", "unit": "ratio"}},
            {"kind": "hypothesis", "form": "informal", "from": ["#0"],
             "text": "Measured flow_gain 0.25 >= 0.1 supports the prediction.",
             "evidence": {"observation": "#0", "hypothesis": idea_id, "relation": "supports", "method": "computed"}},
        ])
        self.assertEqual(problems, [])

        res, code = verify(self.wm, base=base_copy)
        self.assertEqual(code, 0)
        self.assertEqual(res["delta"]["points_by_author"]["claude-opus"], 15)
        self.assertEqual(res["delta"]["points_by_author"]["david"], 25)

        c1 = Checker(self.wm)
        m1 = compute_metrics(c1)
        by_a1 = {l["author"]: l for l in m1["leaderboard"]}
        self.assertEqual(by_a1["david"]["points"], 25)
        self.assertEqual(by_a1["david"]["origin_points"], 25)
        self.assertEqual(by_a1["claude-opus"]["points"], 15)
        self.assertEqual(by_a1["claude-opus"]["role"], "agent")
        self.assertEqual(by_a1["spammer-human"]["points"], 0)


if __name__ == "__main__":
    unittest.main()
