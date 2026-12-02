"""Rational controls for stage-local reconstruction and SSP composition."""

from fractions import Fraction as Q

from md_muscl_oracle import advance, face_records, limited_factors
from lr_periodic_seam_oracle import grid, recover, trace
from periodic_mesh_oracle import polygon_moments, scale


def combine(a, u, b, v):
    return {i: a * u[i] + b * v[i] for i in u}


def check():
    polygons, centers, rows = grid(2, Q(1, 2))
    faces = face_records(polygons, centers, rows)
    volumes = {i: polygon_moments(polygon)[0] for i, polygon in enumerate(polygons)}
    initial = dict(enumerate(map(Q, (1, 3, 2, 7))))
    velocity, dt = (1, -1), Q(1, 8)

    def gradient_and_factor(u):
        gradients = {i: recover(centers, rows, u, i) for i in u}
        return gradients, limited_factors(u, gradients, faces)

    def euler(u, mode, frozen_factors=None):
        if mode == "first":
            traces = {f: (u[k], u[j]) for f, (((k, _), (j, _)), _) in faces.items()}
        else:
            gradients = {i: recover(centers, rows, u, i) for i in u}
            if mode == "bj":
                factors = limited_factors(u, gradients, faces) if frozen_factors is None else frozen_factors
                gradients = {i: scale(gradients[i], factors[i]) for i in u}
            traces = {f: trace(u, gradients, slots) for f, (slots, _) in faces.items()}
        return advance(u, volumes, faces, traces, velocity, dt)

    def stages(u, step):
        # Write the two SSP formulas as explicit sequences of stage inputs.
        u1 = step(u)
        u2 = step(u1)
        w = combine(Q(3, 4), u, Q(1, 4), u2)
        return u1, u2, w, combine(Q(1, 2), u, Q(1, 2), u2), combine(Q(1, 3), u, Q(2, 3), step(w))

    expected = {
        "first": (
            (2, Q(13, 4), Q(29, 8), Q(33, 8)),
            (Q(31, 16), 3, Q(173, 64), Q(343, 64)),
            (Q(1415, 768), Q(2417, 768), Q(1169, 384), Q(1907, 384)),
        ),
        "none": (
            (Q(3, 2), 5, Q(3, 2), 5),
            (Q(5, 4), 4, Q(7, 4), 6),
            (Q(4, 3), Q(13, 3), Q(5, 3), Q(17, 3)),
        ),
        "bj": (
            (Q(67, 40), Q(33, 8), Q(16, 5), 4),
            (Q(1333, 640), Q(31591, 10240), Q(757, 320), Q(55977, 10240)),
            (Q(747570041762437, 444059380776960), Q(19333431103, 5353144320),
             Q(58107805411, 20386529280), Q(397689, 81920)),
        ),
    }
    constant = dict.fromkeys(initial, Q(9))
    for mode, answers in expected.items():
        u1, u2, w, rk2, rk3 = result = stages(initial, lambda u: euler(u, mode))
        assert tuple(tuple(x.values()) for x in (u1, rk2, rk3)) == answers
        assert all(sum(volumes[i] * stage[i] for i in initial) == Q(13, 4) for stage in result)
        assert all(stage == constant for stage in stages(constant, lambda u: euler(u, mode)))

    _, factors0 = gradient_and_factor(initial)
    u1, u2, w, rk2, rk3 = stages(initial, lambda u: euler(u, "bj"))
    _, factors1 = gradient_and_factor(u1)
    _, factors_w = gradient_and_factor(w)
    assert tuple(factors0.values()) == (0, 1, Q(2, 5), 0)
    assert tuple(factors1.values()) == (0, 0, 1, Q(5, 16))
    assert tuple(factors_w.values()) == (0, Q(30743, 32673), Q(26272, 82953), 0)
    assert tuple(u2.values()) == (Q(1013, 320), Q(16231, 5120), Q(437, 160), Q(20137, 5120))
    assert tuple(w.values()) == (Q(1973, 1280), Q(62311, 20480), Q(1397, 640), Q(127657, 20480))
    _, _, _, stale_rk2, stale_rk3 = stages(initial, lambda u: euler(u, "bj", factors0))
    assert rk2 != stale_rk2 and rk3 != stale_rk3


if __name__ == "__main__":
    check()
    print("Periodic scalar MUSCL execution and SSP rational oracle passed")
