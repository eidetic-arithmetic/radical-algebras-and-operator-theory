"""Exact finite extension of a one-sort specification over the rationals.

Input and test tuples are matrices with one vector per column. A basis of
coefficient matrices specifies which contractions must vanish. The old
space has its Euclidean metric. The two new padding metrics are explicit.
This constructs one step for finite experiments, not the infinite limit.
"""
from sympy import Matrix, Rational, eye, zeros, diag, kronecker_product


def columns(matrices):
    return Matrix.hstack(*matrices)


def tuple_vector(x):
    return x.T.reshape(x.rows*x.cols, 1)


def inverse_on_image(x):
    if not x.cols:
        return zeros(0,x.rows)
    return (x.T*x).inv()*x.T


def weight(operators, size, delta):
    """Metric with norm <= delta for each of the listed nilpotent actions."""
    g = eye(size)
    layer = g
    if not operators:
        return g
    for _ in range(size+1):
        layer = sum((a.T*layer*a for a in operators), zeros(size))/delta**2
        if layer == zeros(size):
            return g
        g += layer
    raise ValueError("actions are not jointly nilpotent")


def annihilator(generators, n):
    """Basis for all t with tr(t z)=0 for each generator z."""
    rows = Matrix.vstack(*(z.T.reshape(1,n*n) for z in generators))
    return tuple(x.reshape(n,n) for x in rows.nullspace())


class End:
    def __init__(self, old, restrictions, acts, delta, eta):
        d, n = old[0].shape
        self.d, self.n, self.eta = d, n, eta
        self.domain = columns(old)
        if self.domain.rank() != self.domain.cols:
            raise ValueError("dependent components")
        self.left = inverse_on_image(self.domain)
        constraints = columns([tuple_vector(x) for x in old+restrictions])
        basis = constraints.T.nullspace()
        self.w = columns(basis) if basis else zeros(d*n,0)
        self.dim = dim = self.w.cols
        self.project = inverse_on_image(self.w)
        b = [self.compressed(a) for a in acts]
        self.weight = weight(b,dim,delta)
        self.metric = diag(eye(d),kronecker_product(eye(n),self.weight))
        self.inverse = self.metric.inv()
        self.old = [x.col_join(zeros(n*dim,n)) for x in old]
        self.enlarged = list(self.old)
        for j in range(dim):
            x = self.w[:,j].reshape(n,d).T
            self.enlarged.append(x.col_join(eta*kronecker_product(eye(n),eye(dim)[:,j])))

    def compressed(self,a):
        return self.project*kronecker_product(eye(self.n),a)*self.w

    def lift(self,a):
        return diag(a,kronecker_product(eye(self.n),self.compressed(a)))

    def adjoint(self,a):
        return self.inverse*a.T*self.metric

    def correction(self,t):
        # Send each component of one old tuple into its own occurrence
        # of the padding space, with the common quotient coordinates.
        images = []
        for x in self.old:
            v = self.project*tuple_vector(t*x[:self.d,:])
            images.append(kronecker_product(eye(self.n),v))
        return self.eta*columns(images)*self.left


class Step:
    def __init__(self, inputs, tests, coefficients, acts=(),
                 delta=Rational(1,16), eta=Rational(1,1024)):
        self.inputs = list(inputs)
        self.tests = list(tests)
        self.labels = list(coefficients)
        self.acts = list(acts)
        self.d = d = self.inputs[0].rows
        if not 0 < delta < 1 or eta <= 0:
            raise ValueError("positive padding and a norm reduction in (0,1) required")
        weight(self.acts,d,delta)
        self.relations = [x*c*y.T for x in self.inputs for y in self.tests for c in self.labels]
        inputs, tests, coefficients, acts = self.inputs, self.tests, self.labels, self.acts
        for z in self.relations:
            if z.trace() or any((a*z).trace() for a in acts):
                raise ValueError("inconsistent specification")
        for space, action in [(inputs,acts),(tests,[a.T for a in acts])]:
            r = columns([tuple_vector(x) for x in space])
            for a in action:
                for x in space:
                    if r.row_join(tuple_vector(a*x)).rank() != r.cols:
                        raise ValueError("unstable tuple space")
        self.plus = End(self.inputs,[y*c.T for y in tests for c in coefficients],
                        acts,delta,eta)
        self.minus = End(self.tests,[x*c for x in inputs for c in coefficients],
                         [a.T for a in acts],delta,eta)
        self.p, self.m = self.plus.metric.rows, self.minus.metric.rows
        self.metric = diag(self.minus.metric,self.plus.metric)
        self.inverse = diag(self.minus.inverse,self.plus.inverse)
        self.oldminus = eye(self.m+self.p)[:,:d]
        self.oldplus = eye(self.m+self.p)[:,self.m:self.m+d]

    def lift(self,minus,plus):
        return diag(self.minus.adjoint(self.minus.lift(minus.T)),self.plus.lift(plus))

    def cross(self,t):
        """Return the lower off-diagonal block, from the minus to the plus end."""
        if any((t*z).trace() for z in self.relations):
            raise ValueError("cross term violates a specified equation")
        v = self.plus.correction(t)
        u_star = self.minus.correction(t.T)
        # The minus padding has the new metric.
        u = u_star.T*self.minus.metric[self.d:,self.d:]
        return t.row_join(u).col_join(v.row_join(zeros(v.rows,u.cols)))

    def as_operator(self,l):
        return zeros(self.m,self.m+self.p).col_join(l.row_join(zeros(self.p)))

    def adjoint(self,a):
        return self.inverse*a.T*self.metric

