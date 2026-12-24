import unittest
from check_axiom_report import check


class AxiomReportTests(unittest.TestCase):
    def test_standard_foundations(self):
        self.assertTrue(check("'PvsNpCertificates.card_boolean_functions' depends on axioms: "
                              "[propext, Classical.choice, Quot.sound]"))

    def test_axiom_free(self):
        self.assertTrue(check("'PvsNpCertificates.card_boolean_functions' does not depend on any axioms"))

    def test_rejects_holes_and_new_axioms(self):
        for name in ('sorryAx', 'P_ne_NP', 'Lean.ofReduceBool'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                check("'PvsNpCertificates.card_boolean_functions' depends on axioms: [" + name + "]")

    def test_rejects_missing_or_wrong_theorem(self):
        for text in ('', 'Build completed successfully',
                     "'FakePvsNpCertificates.card_boolean_functions' depends on axioms: [propext]"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                check(text)

    def test_named_declaration(self):
        name = 'PvsNpCertificates.exists_undescribed_function'
        self.assertTrue(check(f"'{name}' depends on axioms: [propext, Quot.sound]", name))

    def test_named_declaration_cannot_match_a_different_name(self):
        text = "'Other.PvsNpCertificates.exists_undescribed_function' depends on axioms: [propext]"
        with self.assertRaises(ValueError):
            check(text, 'PvsNpCertificates.exists_undescribed_function')

    def test_duplicate_report_with_hidden_hole_is_rejected(self):
        name = 'PvsNpCertificates.exists_undescribed_function'
        text = (f"'{name}' depends on axioms: [propext]\n"
                f"'{name}' depends on axioms: [sorryAx]")
        with self.assertRaises(ValueError):
            check(text, name)


if __name__ == '__main__':
    unittest.main()
