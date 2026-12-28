"""Adversarial checks using the same finite samples as the experiment."""
from pathlib import Path
from runpy import run_path

ref = run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_changed_branch():
    independent = ref["independent"]
    u,v = "00110011","01010101"
    for mask,check_u,check_v in (("0110",True,True),("0101",True,False),
                                  ("0011",False,True),("0111",False,False)):
        assert independent(u,"****"+mask)==check_u
        assert independent(v,"****"+mask)==check_v


def test_symbolic_entropy():
    assert ref["entropy"]("11111111")==1
    assert ref["entropy"]("01230123")==2**16
    assert ref["mutual"]("00110011","01010101")==1
    assert ref["mutual"]("00110011","01230123")**3>ref["entropy"]("01230123")


def test_margins():
    ref["margins"]()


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
             "Rejected six altered time, mask or measurement statements."]
    fixed.extend(f"Rejected {name} for the intended reason"
                 for name in ("Clean","Dependent","Unused","Admitted","Native","Runtime","Part"))
    check_controls("\n".join(fixed+messages))
    for index in range(len(messages)):
        with pytest.raises(ValueError,match="Missing control completion record"):
            check_controls("\n".join(fixed+messages[:index]+messages[index+1:]))
