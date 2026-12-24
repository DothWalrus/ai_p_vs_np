"""Checks relevant to errors that could invalidate the exhaustive search."""
import unittest
try:
    from .formula_size import (evaluate, khrapchenko_holds, minimal_formulas,
                               variable_table)
except ImportError:  # Direct execution and unittest discovery from research/.
    from formula_size import (evaluate, khrapchenko_holds, minimal_formulas,
                              variable_table)


def brute_force_sizes(n, limit):
    """Independent oracle: enumerate every formula tree up to `limit` leaves."""
    mask = (1 << (1 << n)) - 1
    by_size = {1: set()}
    for i in range(n):
        by_size[1] |= {variable_table(n, i), mask ^ variable_table(n, i)}
    for size in range(2, limit + 1):
        by_size[size] = set()
        for a in range(1, size):
            for f in by_size[a]:
                for g in by_size[size - a]:
                    by_size[size] |= {f & g, f | g}
    least = {}
    for size in range(1, limit + 1):
        for table in by_size[size]:
            least.setdefault(table, size)
    return least


class Checks(unittest.TestCase):
    def test_variable_tables(self):
        self.assertEqual(variable_table(2, 0), 0b1010)
        self.assertEqual(variable_table(2, 1), 0b1100)

    def test_two_variables_by_hand(self):
        best = minimal_formulas(2)
        self.assertEqual(len(best), 14)
        self.assertEqual(best[0b1000][0], 2)  # x0 AND x1
        self.assertEqual(best[0b0110][0], 4)  # x0 XOR x1
        self.assertEqual(best[0b1001][0], 4)  # equivalence

    def test_matches_unpruned_enumeration(self):
        # The oracle keeps every function at every size, with no pruning.
        for n, limit in ((1, 3), (2, 5), (3, 5)):
            best = minimal_formulas(n)
            oracle = brute_force_sizes(n, limit)
            mask = (1 << (1 << n)) - 1
            for table, (size, _) in best.items():
                if size <= limit:
                    self.assertEqual(oracle[table], size)
                else:
                    self.assertNotIn(table, oracle)
            self.assertLessEqual(set(oracle) - {0, mask}, set(best))

    def test_witnesses_and_count(self):
        best = minimal_formulas(3)
        self.assertEqual(len(best), 254)
        for table, (size, witness) in best.items():
            self.assertEqual(evaluate(witness, 3), (table, size))

    def test_khrapchenko_check_can_fail(self):
        # Two-variable parity needs 4 leaves; the check must reject 3.
        self.assertTrue(khrapchenko_holds(0b0110, 2, 4))
        self.assertFalse(khrapchenko_holds(0b0110, 2, 3))

    def test_rejects_unsupported_sizes(self):
        for n in (0, 4):
            with self.assertRaises(ValueError):
                minimal_formulas(n)


if __name__ == "__main__":
    unittest.main()
