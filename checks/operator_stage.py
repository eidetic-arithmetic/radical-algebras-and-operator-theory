"""Exact finite checks of the two-ended construction and two-letter encoding."""
from itertools import product
from pathlib import Path
import sys
from sympy import Matrix, Rational, eye, zeros, diag, kronecker_product
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tools.operator_stage import (columns, tuple_vector, inverse_on_image,
                                  annihilator, Step)


def span_test(family):
    r = columns([tuple_vector(x) for x in family])
    proj = r*inverse_on_image(r)
    def contains(x):
        u = tuple_vector(x)
        return u == proj*u
    return contains


def full_step(name,s):
    m,p,d = s.m,s.p,s.d
    aa = s.inputs[0].cols
    bb = s.tests[0].cols
    r1 = [s.oldminus*x for x in s.inputs]
    r2 = [zeros(m,aa).col_join(x) for x in s.plus.enlarged]
    ss1 = [x.col_join(zeros(p,bb)) for x in s.minus.enlarged]
    ss2 = [s.oldplus*y for y in s.tests]
    r, ss = r1+r2, ss1+ss2
    assert columns(r).rank() == aa*len(r)
    assert columns(ss).rank() == bb*len(ss)
    for x,y,c in product(r,ss,s.labels):
        assert ((y.T*s.metric*x)*c).trace() == 0
    assert s.metric.is_positive_definite
    b = span_test(r)
    bstar = span_test(ss)
    bad_adjoint = 0
    for a in s.acts:
        z = zeros(d)
        left = s.lift(a,z)
        right = s.lift(z,a)
        for op in (left,right):
            adj = s.adjoint(op)
            for x in r:
                assert b(op*x)
            for y in ss:
                assert bstar(adj*y)
                if not bstar(op.T*y):
                    bad_adjoint += 1
        j = s.oldminus+s.oldplus
        assert (left+right)*j == j*a and (left+right).T*j == j*a.T
        assert s.lift(a,a)**2 == s.lift(a*a,a*a)
        for side,t in [(s.minus,a.T),(s.plus,a)]:
            q = side.compressed(t)
            g = side.weight
            assert (g - 256*q.T*g*q).is_positive_semidefinite
    worst = 0
    space = annihilator(s.relations,d)
    for t in space:
        op = s.as_operator(s.cross(t))
        adj = s.adjoint(op)
        assert op**2 == zeros(m+p)
        assert s.oldplus.T*op*s.oldminus == t
        for x in r1:
            assert b(op*x)
        for y in ss2:
            assert bstar(adj*y)
            if not bstar(op.T*y):
                bad_adjoint += 1
        err = op-s.oldplus*t*s.oldminus.T
        hs2 = (s.adjoint(err)*err).trace()
        assert 0 <= hs2 < Rational(1,64)
        worst = max(worst,hs2)
        if s.acts:
            a = s.acts[0]
            u = s.lift(a,a)
            # A product with a cross term on either side must still
            # carry both spaces as required.
            assert u**2 == zeros(m+p)
            for q in (u*op,op*u,u*op*u):
                assert all(b(q*x) for x in r1)
                assert all(bstar(s.adjoint(q)*y) for y in ss2)
                assert u*q*u == zeros(m+p)
    print(name, "old",d,"new",p+m,"input and test dimensions",len(r),len(ss),
          "cross basis",len(space),"largest squared weighted HS error",worst)
    print("Incorrect ordinary transpose fails",bad_adjoint,"test placements")
    if s.acts:
        assert bad_adjoint > 0


def examples():
    x,y = eye(4)[:,:2], eye(4)[:,2:]
    full_step("Line",Step([x],[y],[eye(2)],[x*y.T]))
    c = Matrix([[0,0,1],[1,0,0],[0,1,0]])
    full_step("Pencil",Step([eye(3)],[c],[eye(3),diag(0,1,2)]))
    # Two occurrences of the input line with different vectors.
    full_step("Repeated",Step([x,y],[columns([y[:,1],x[:,0]])],[eye(2)]))
    try:
        Step([x],[y],[eye(2)],[eye(4)])
    except ValueError as exc:
        assert "nilpotent" in str(exc)
    else:
        raise AssertionError("accepted a non-nilpotent generator")


def generator_blocks():
    # A finite piece of the countable graph with three extra labels.
    indices = [("v",j) for j in range(6)] + [(kind,j) for kind in ("u","w") for j in range(5)]
    n = len(indices)
    def unit(i,j):
        m = zeros(n)
        m[i,j] = 1
        return m
    a,b = zeros(2*n),zeros(2*n)
    arrows = {}
    def assign(src,dst,label):
        j,i = indices.index(src),indices.index(dst)
        g = a if src[0] == 'v' else b
        g[2*i:2*i+2,2*j:2*j+2] = label
        assert (j,i) not in arrows
        arrows[i,j] = label
    for k in range(5):
        v,u,w,t = ("v",k),("u",k),("w",k),("v",k+1)
        for f,g in ((v,u),(u,t),(t,w),(w,v)):
            assign(f,g,eye(2))
    labels = [Matrix([[0,1],[0,0]]),Matrix([[0,0],[1,0]]),Matrix([[1,1],[2,2]])]
    for k,x in enumerate(labels):
        assign(("v",k),("u",k+2),x)
    e = eye(2*n)
    r = Rational(1,64)
    s = (e+r*a)*(e+r*b)
    inv = (e-r*b)*(e-r*a)
    assert inv*s == e
    for (i,j),x in arrows.items():
        p = s*kronecker_product(unit(j,j),eye(2))*inv
        isolate = zeros(2*n)
        for z,w in product((1,-1), repeat=2):
            sign = e+(z-1)*kronecker_product(unit(j,j),eye(2))
            sign += (w-1)*kronecker_product(unit(i,i),eye(2))
            isolate += z*w*sign*p*sign/4
        assert isolate == r*kronecker_product(unit(i,j),x)
    # Multiplication by the elementary-matrix commutator.
    for x,y in product(labels,repeat=2):
        op = kronecker_product(unit(0,1),x)
        t = kronecker_product(unit(1,2),y)
        assert (e+op)*(e+t)*(e-op)*(e-t) == e+kronecker_product(unit(0,2),x*y)
    print("Extracted",len(arrows),"directed labels and checked",
          len(labels)**2,"elementary commutators")


def pencils():
    j = Matrix([[0,1],[0,0]])
    a = diag(j,j)
    b = Matrix([[0,1,0,0],[0,0,1,0],[0,0,0,0],[0,0,0,0]])
    for x,y in product(range(-4,5), repeat=2):
        assert (x*eye(4)+y*a).rank() == (x*eye(4)+y*b).rank()
    assert not (a**2).rank() and (b**2).rank() == 1
    print("Pencil ranks agree on the 81 integer tests, squared ranks 0 and 1")


if __name__ == "__main__":
    examples()
    generator_blocks()
    pencils()

