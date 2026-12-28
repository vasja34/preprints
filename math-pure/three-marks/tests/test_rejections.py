from pathlib import Path


def test_rejection_records_match_six_actual_mutations():
    """Each negative example must be recognized and independently necessary."""
    import ast
    import sys
    import pytest
    checks = Path(__file__).resolve().parent/"lean"
    sys.path.insert(0, str(checks))
    try:
        from verify import check_controls
    finally:
        sys.path.pop(0)
    syntax = ast.parse((checks/"negative_tests.py").read_text())
    data, = [ast.literal_eval(n.value) for n in ast.walk(syntax) if isinstance(n,ast.Assign)
             and any(isinstance(t,ast.Name) and t.id=="tests" for t in n.targets)]
    messages = [f"Rejected {name} for the intended type mismatch." for name,*_ in data]
    assert len(set(messages))==6
    fixed = ["Rejected an unknown warning, an article warning and a proof admission.",
             "Rejected 25 source patterns, four incorrect axiom lists and a malformed entry.",
             "Positive control passed. All bad cases were rejected.",
             "Rejected six altered mathematical statements."]
    fixed.extend(f"Rejected {name} for the intended reason"
                 for name in ("Clean","Dependent","Unused","Admitted","Native","Runtime","Part"))
    check_controls("\n".join(fixed+messages))
    for index in range(len(messages)):
        with pytest.raises(ValueError,match="Missing control completion record"):
            check_controls("\n".join(fixed+messages[:index]+messages[index+1:]))


def test_build_locations_and_absent_axioms():
    """The build prefixes diagnostics. Inspection logs use the bare Lean line."""
    import sys
    import pytest
    saved = sys.path[:]
    sys.path.insert(0, str(Path(__file__).resolve().parent/"lean"))
    try:
        from verify import axiom_reports, axiom_check
    finally:
        sys.path[:] = saved
    plain = "'S.plain' does not depend on any axioms"
    for lead in ("", "info: S.lean:22:0: ", "info: S/All.lean:12:0: "):
        assert axiom_reports(lead+plain)==[("S.plain","none")]
    for lead in ("text ", "error: S.lean:23:4: ", "info: X.lean:-1:0: "):
        assert axiom_reports(lead+plain)==[]
    with pytest.raises(ValueError, match="Missing reports"):
        axiom_check("Build completed successfully.")
    with pytest.raises(ValueError, match="Unapproved axiom"):
        axiom_reports("info: S.lean:22:0: 'S.bad' depends on axioms: [bad]")
