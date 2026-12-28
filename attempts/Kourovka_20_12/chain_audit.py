"""Independent verifier for implication witnesses in noncommutative groups.

This file and prior_audit.py use only the standard library. All internal
words here are byte strings. No operation calls the discovery code.
"""

if not __debug__:
    raise RuntimeError("assertions required")

from prior_audit import F, image, inv, pivot, relator


def byte(i):
    assert type(i) is int and 0 < abs(i) <= 5
    return bytes([F + i])


def encode(values):
    return b"".join(byte(i) for i in values)


def elementary(word, a, b):
    # The inverse transformation fixes b and sends a to a * b^{-1}.
    assert abs(a) != abs(b)
    x, y = byte(a), byte(b)
    change = {x: x + y, inv(x): inv(y) + inv(x)}
    return relator(b"".join(change.get(w, w) for w in map(bytes, zip(word))))


def klein_relation(a, b, equation, have):
    # Write the value as a^u b^v by reading from right to left.
    # The relation inverting b fixes its sign according to the parity of u.
    x, y = byte(a), byte(b)
    assert abs(a) != abs(b)
    assert relator(x + y + inv(x) + y) in have
    assert relator(equation) in have
    u, v = 0, 0
    for letter in equation[::-1]:
        t = bytes([letter])
        if t in (x, inv(x)):
            u += 1 if t == x else -1
        else:
            assert t in (y, inv(y))
            sign = 1 if t == y else -1
            v += -sign if u % 2 else sign
    assert u != 0 or v != 0
    return relator(y)


def chain(hypotheses, conclusion, witness):
    have = {relator(w) for w in hypotheses} | {b""}
    goal = relator(conclusion)
    for name, *data in witness:
        if name == "eliminate":
            (source,) = data
            w = encode(source)
            assert w in have and pivot(w)
            have = {image(w, r) for r in have}
            goal = image(w, goal)
        elif name == "basis":
            a, b = data
            have = {elementary(r, a, b) for r in have}
            goal = elementary(goal, a, b)
        elif name == "join":
            first, second = map(encode, data)
            assert relator(first) in have and relator(second) in have
            have.add(relator(second + inv(first)))
        elif name == "inversion":
            a, b, source = data
            have.add(klein_relation(a, b, encode(source), have))
        else:
            raise ValueError(name)
    assert goal in have


def controls():
    # The third equation expresses b^2 a^-2 = 1. With aba^-1 = b^-1
    # this forces b to have finite order.
    a, b = byte(1), byte(2)
    rel = a + b + inv(a) + b
    square = b + b + inv(a) + inv(a)
    chain([rel, square], b, [["inversion", 1, 2, [2, 2, -1, -1]]])
    bad = [
        ([rel], b, [["inversion", 1, 2, [1, 2, -1, 2]]]),
        ([square], b, [["inversion", 1, 2, [2, 2, -1, -1]]]),
        ([], b, [["basis", 2, -2]]),
        ([a], b, [["join", [1], [2]]]),
        ([a], b, [["eliminate", [-2]]]),
        ([], b, [["unknown"]]),
    ]
    for test in bad:
        try:
            chain(*test)
        except (ValueError, AssertionError):
            continue
        raise RuntimeError("corrupt derivation accepted")
    print("PASS derivation controls with six negative tests")


if __name__ == "__main__":
    controls()
