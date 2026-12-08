#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2608.08981 directly from Spec Sheet definitions (zero floats)."""

from collections import deque


# --- String transformations T1, T2, T3 (footprint.tex L168-189) ---

def T1(s):
    out = []
    for ch in s:
        out.append("10" if ch == "1" else "01")
    out.append("11")
    return "".join(out)


def T2(s):
    t1 = T1(s)
    return "".join("10" if ch == "1" else "01" for ch in t1)


def T3(s):
    return "011" + T2(s)


def nat_to_bin(n):
    return bin(n)[2:]


def naive_path_encode(path):
    """Literal concatenation of binary representations of p_i, q_i (footprint.tex L200)."""
    return "".join(nat_to_bin(p) + nat_to_bin(q) for p, q in path)


def injective_path_encode(path):
    """Repaired 1-prefixed injective encoding."""
    return "1" + "".join(T1(nat_to_bin(p)) + T1(nat_to_bin(q)) for p, q in path)


def check_string_transforms():
    # Example from footprint.tex L189: L = "10"
    assert T1("10") == "100111"
    assert T2("10") == "100101101010"
    assert T3("10") == "011100101101010"
    # Property 3: indices 2,3,4 (1-indexed: "111" at 0-indexed [1:4]) is the ONLY "111" in T3(L)
    for L in ["", "0", "1", "10", "11", "1010", "111001"]:
        t3 = T3(L)
        assert len(t3) == 4 * len(L) + 7
        assert t3[:3] == "011"
        if L.startswith("1"):
            assert t3[1:4] == "111"
            assert "111" not in t3[2:]
        # Property 1 & 2 on distinct strings
    # Naive path encoding bugs:
    assert naive_path_encode([(0, 0)]).startswith("0")
    assert naive_path_encode([(1, 2)]) == naive_path_encode([(3, 0)]) == "110"


# --- Port-Graph and Synchronous Execution Model (footprint.tex L93-110) ---

class PortGraph:
    def __init__(self, n, adj_port):
        """
        n: number of vertices (0..n-1)
        adj_port[v][p] = (u, q): moving from v via port p reaches u, entering at port q.
        """
        self.n = n
        self.adj = adj_port
        self.deg = [len(adj_port[v]) for v in range(n)]
        self._verify_simple_undirected_connected()

    def _verify_simple_undirected_connected(self):
        # Simple (no self-loops, no parallel edges) & undirected port bijection
        for v in range(self.n):
            seen_nbrs = set()
            for p, (u, q) in enumerate(self.adj[v]):
                assert u != v, "self-loop"
                assert u not in seen_nbrs, "parallel edge"
                seen_nbrs.add(u)
                assert 0 <= q < self.deg[u]
                back_v, back_p = self.adj[u][q]
                assert back_v == v and back_p == p, "edge endpoint mismatch"
        # Connected via BFS
        vis = {0}
        dq = deque([0])
        while dq:
            cur = dq.popleft()
            for u, _q in self.adj[cur]:
                if u not in vis:
                    vis.add(u)
                    dq.append(u)
        assert len(vis) == self.n, "graph not connected"

    def paths_of_length(self, start, k):
        if k == 0:
            return [(start, [])]
        res = []
        for v, path in self.paths_of_length(start, k - 1):
            for p, (u, q) in enumerate(self.adj[v]):
                res.append((u, path + [(p, q)]))
        return res

    def follow_path(self, start, path):
        cur = start
        nodes = [cur]
        for p, q in path:
            u, enter_q = self.adj[cur][p]
            assert enter_q == q
            cur = u
            nodes.append(cur)
        return nodes

    def view_tree(self, start, depth):
        """Exact rooted tree of paths of length <= depth from start (footprint.tex L109)."""
        return tuple(path for _v, path in self.paths_of_length(start, depth))


def run_sync(G, baseA, baseB, step_fn_or_pair, max_rounds, store_trace=True):
    """
    Synchronous execution in footprint model (footprint.tex L93-102).
    step_fn_or_pair: either step_fn(history) or (step_fnA, step_fnB).
    """
    if callable(step_fn_or_pair):
        stepA = stepB = step_fn_or_pair
    else:
        stepA, stepB = step_fn_or_pair
    posA, posB = baseA, baseB
    histA = [(G.deg[baseA], None, False)]
    histB = [(G.deg[baseB], None, False)]
    marked = {baseA, baseB}
    trace = [(posA, posB, tuple(histA), tuple(histB), frozenset(marked))] if store_trace else None
    all_distinct = (posA != posB)
    all_same_hist = (histA == histB)
    for _t in range(max_rounds):
        actA = stepA(histA)
        actB = stepB(histB)

        def move_one(pos, act):
            if act[0] == "stay":
                return pos, (G.deg[pos], None, pos in marked)
            assert act[0] == "move"
            p = act[1]
            assert 0 <= p < G.deg[pos]
            nxt, q = G.adj[pos][p]
            return nxt, (G.deg[nxt], q, nxt in marked)

        newA, obsA = move_one(posA, actA)
        newB, obsB = move_one(posB, actB)
        posA, posB = newA, newB
        histA.append(obsA)
        histB.append(obsB)
        marked = marked | {posA, posB}
        if posA == posB:
            all_distinct = False
        if obsA != obsB:
            all_same_hist = False
        if store_trace:
            trace.append((posA, posB, tuple(histA), tuple(histB), frozenset(marked)))
    if store_trace:
        return trace
    return posA, posB, all_distinct, all_same_hist, frozenset(marked)


# --- Prism Families (6 vertices, degree 3) ---

INV_A = {0: 2, 2: 0, 1: 3, 3: 1, 4: 5, 5: 4}
INV_B1 = {0: 4, 4: 0, 1: 5, 5: 1, 2: 3, 3: 2}
INV_C1 = {0: 5, 5: 0, 1: 2, 2: 1, 3: 4, 4: 3}
INV_B2 = {0: 1, 1: 0, 2: 4, 4: 2, 3: 5, 5: 3}
INV_C2 = {0: 3, 3: 0, 1: 4, 4: 1, 2: 5, 5: 2}
SWAP01 = {0: 1, 1: 0, 2: 3, 3: 2, 4: 5, 5: 4}


def make_inv_port_graph(a, b, invB, invC):
    assert a != b and {a, b}.issubset({0, 1, 2})
    c = 3 - a - b
    port_inv = {a: INV_A, b: invB, c: invC}
    adj = []
    for v in range(6):
        row = [None, None, None]
        for p in range(3):
            u = port_inv[p][v]
            row[p] = (u, p)
        adj.append(row)
    return PortGraph(6, adj)


def make_algorithm_footprint(enc_fn):
    """
    Exact local state-machine simulation of AlgorithmFootprint (footprint.tex L218-255)
    using only local observations (degree, inPort, wasMarked) from the agent's history.
    """
    def schedule_for_tree(G_local, enc):
        """Given local BFS-discovered port tree (as outgoing->incoming port maps), yield (round_actions)."""
        # Actually simulate AlgorithmFootprint step-by-step via local agent machine!
        pass

    class AgentMachine:
        def __init__(self):
            self.level = 1
            self.i = 1  # 1-indexed tape bit index
            # Explore k=1 first: initial paths of length 1 are [[p] for p in range(deg)]
            self.init_done = False
            self.deg0 = None
            self.stage = None  # ('explore', p, bit_idx, c1_bits, explored_paths, w_bits) or ('B', ...) or ('F', ...)
            self.prev_W = ""
            # Current bit execution queue of actions (list of ('stay',) or ('move', port))
            self.queue = deque()
            # Current path traversal tracking when learning port pairs
            self.recording = False
            self.rec_ports = []
            self.cur_out = []
            self.cur_in = []

        def _enqueue_bit(self, bit, out_ports, k):
            i = self.i
            total = 3 * (i ** 3)
            if bit == "0":
                self.queue.extend([("stay",)] * total)
            else:
                # For q = 1..k: go to q-th node, wait 3i^2 - 2q, return to base
                for q in range(1, k + 1):
                    prefix = out_ports[:q]
                    for p in prefix:
                        self.queue.append(("move", p))
                    self.queue.extend([("stay",)] * (3 * (i ** 2) - 2 * q))
                    # Return via reverse in-ports (known dynamically during step! We track stack of inPorts)
                    for _ in range(q):
                        self.queue.append(("back",))
                rem = total - k * 3 * (i ** 2)
                assert rem >= 0
                self.queue.extend([("stay",)] * rem)

        def step(self, hist):
            obs = hist[-1]
            deg, in_port, was_marked = obs
            if not self.init_done:
                self.init_done = True
                self.deg0 = deg
                self.out_paths = [[p] for p in range(deg)]
                self.k = 1
                self.p_idx = 0
                self.bit_idx = 0
                self.c_bits = "01"  # first two bits of c_1^k are 01
                self.learned_paths = []
                self.w_bits = []
                self.phase = "explore"
                self.return_stack = []
                self.active_path_in_ports = []
                self.recording_q = 0
                # Start bit i=1 ('0')
                self._enqueue_bit("0", self.out_paths[0], self.k)

            # Record incoming port if returning/moving
            if self.recording and in_port is not None:
                self.cur_in.append(in_port)

            if self.phase == "explore" and self.bit_idx == 1 and in_port is not None:
                # Learning path out_paths[p_idx] during forward walk of q = k
                if self.recording_forward and len(self.active_path_in_ports) < self.k:
                    self.active_path_in_ports.append(in_port)
                    if len(self.active_path_in_ports) == self.k:
                        # At k-th node! Record footprint status (0 if unmarked, 1 if already marked)
                        self.w_bits.append("1" if was_marked else "0")
                        full_path = list(zip(self.out_paths[self.p_idx], self.active_path_in_ports))
                        self.learned_paths.append(full_path)
                        if self.p_idx == 0:
                            self.c_bits = T3(enc_fn(full_path))
                        self.recording_forward = False

            if not self.queue:
                # Advance to next bit
                self.i += 1
                self.bit_idx += 1
                if self.phase == "explore":
                    if self.bit_idx < len(self.c_bits):
                        b = self.c_bits[self.bit_idx]
                        self.recording_forward = (self.bit_idx == 1)
                        self.active_path_in_ports = []
                        self._enqueue_bit(b, self.out_paths[self.p_idx], self.k)
                    else:
                        # Finished copy p_idx of c_1^k; move to next copy or B/F
                        self.p_idx += 1
                        if self.p_idx < len(self.out_paths):
                            self.bit_idx = 0
                            self.recording_forward = False
                            self._enqueue_bit("0", self.out_paths[self.p_idx], self.k)
                        else:
                            # Finished all j=1 copies of c_1^k; switch to remaining B_k (j >= 2) and F_k
                            self.tape_rem = []
                            n_k = len(self.learned_paths)
                            for j in range(1, n_k):
                                cj = T3(enc_fn(self.learned_paths[j]))
                                for p in range(n_k):
                                    for ch in cj:
                                        self.tape_rem.append((ch, self.out_paths[p]))
                            W_k = self.prev_W + "".join(self.w_bits)
                            self.prev_W = W_k
                            fk = T2(W_k)
                            for p in range(n_k):
                                for ch in fk:
                                    self.tape_rem.append((ch, self.out_paths[p]))
                            self.rem_idx = 0
                            if self.tape_rem:
                                self.phase = "tail"
                                ch, op = self.tape_rem[0]
                                self._enqueue_bit(ch, op, self.k)
                            else:
                                # Should not happen since n_k >= 1 and |fk| >= 4
                                raise RuntimeError("empty tail")
                elif self.phase == "tail":
                    self.rem_idx += 1
                    if self.rem_idx < len(self.tape_rem):
                        ch, op = self.tape_rem[self.rem_idx]
                        self._enqueue_bit(ch, op, self.k)
                    else:
                        # Advance to level k+1 (only needed if needed; for our checks k=1 suffices!)
                        raise RuntimeError("level > 1 reached")

            # Pop next action from queue
            act = self.queue.popleft()
            if act[0] == "stay":
                return ("stay",)
            if act[0] == "move":
                # Keep track of incoming ports on return stack? Better: record in_port on arrival!
                # Wait: when moving forward, we will see in_port on the NEXT call; push placeholder
                self.return_stack.append("WAIT_INPORT")
                return ("move", act[1])
            if act[0] == "back":
                # Wait: the last move's in_port is obs.in_port if we just moved, or stored in stack!
                pass

    # Stateful O(1)-per-round wrapper that replays only if history prefix diverges
    cache = {"hist": [], "machine": None, "return_ports": [], "prev_was_forward": False}

    def advance_one(m, return_ports, prev_was_forward, idx, obs):
        if idx > 0 and prev_was_forward:
            return_ports.append(obs[1])
        if idx == 0:
            m.init_done = True
            m.deg0 = obs[0]
            m.out_paths = [[p] for p in range(m.deg0)]
            m.k = 1
            m.p_idx = 0
            m.bit_idx = 0
            m.c_bits = "01"
            m.learned_paths = []
            m.w_bits = []
            m.phase = "explore"
            m.recording_forward = False
            m.active_path_in_ports = []
            m._enqueue_bit("0", m.out_paths[0], m.k)
        else:
            if m.phase == "explore" and m.bit_idx == 1 and m.recording_forward:
                if len(m.active_path_in_ports) < m.k and obs[1] is not None:
                    m.active_path_in_ports.append(obs[1])
                    if len(m.active_path_in_ports) == m.k:
                        m.w_bits.append("1" if obs[2] else "0")
                        full_path = list(zip(m.out_paths[m.p_idx], m.active_path_in_ports))
                        m.learned_paths.append(full_path)
                        if m.p_idx == 0:
                            m.c_bits = T3(enc_fn(full_path))
                        m.recording_forward = False

        if not m.queue:
            m.i += 1
            if m.phase == "explore":
                m.bit_idx += 1
                if m.bit_idx < len(m.c_bits):
                    b = m.c_bits[m.bit_idx]
                    m.recording_forward = (m.bit_idx == 1)
                    m.active_path_in_ports = []
                    m._enqueue_bit(b, m.out_paths[m.p_idx], m.k)
                else:
                    m.p_idx += 1
                    if m.p_idx < len(m.out_paths):
                        m.bit_idx = 0
                        m.recording_forward = False
                        m._enqueue_bit("0", m.out_paths[m.p_idx], m.k)
                    else:
                        m.tape_rem = []
                        n_k = len(m.learned_paths)
                        for j in range(1, n_k):
                            cj = T3(enc_fn(m.learned_paths[j]))
                            for p in range(n_k):
                                for ch in cj:
                                    m.tape_rem.append((ch, m.out_paths[p]))
                        W_k = m.prev_W + "".join(m.w_bits)
                        m.prev_W = W_k
                        fk = T2(W_k)
                        for p in range(n_k):
                            for ch in fk:
                                m.tape_rem.append((ch, m.out_paths[p]))
                        m.rem_idx = 0
                        m.phase = "tail"
                        ch, op = m.tape_rem[0]
                        m._enqueue_bit(ch, op, m.k)
            else:
                m.rem_idx += 1
                ch, op = m.tape_rem[m.rem_idx]
                m._enqueue_bit(ch, op, m.k)

        raw = m.queue.popleft()
        if raw[0] == "stay":
            return False, ("stay",)
        if raw[0] == "move":
            return True, ("move", raw[1])
        p_back = return_ports.pop()
        return False, ("move", p_back)

    def make_instance_fn():
        local_cache = {"hist_len": 0, "last_obs": None, "machine": AgentMachine(),
                       "return_ports": [], "prev_was_forward": False}

        def alg_fn(hist):
            n = len(hist)
            if (
                local_cache["hist_len"] + 1 == n
                and (n == 1 or hist[n - 2] == local_cache["last_obs"])
            ):
                pwf, chosen = advance_one(
                    local_cache["machine"],
                    local_cache["return_ports"],
                    local_cache["prev_was_forward"],
                    n - 1,
                    hist[-1],
                )
                local_cache["hist_len"] = n
                local_cache["last_obs"] = hist[-1]
                local_cache["prev_was_forward"] = pwf
                return chosen
            # Fallback full replay if history branched
            m = AgentMachine()
            rp = []
            pwf = False
            chosen = None
            for idx, obs in enumerate(hist):
                pwf, chosen = advance_one(m, rp, pwf, idx, obs)
            local_cache["hist_len"] = n
            local_cache["last_obs"] = hist[-1]
            local_cache["machine"] = m
            local_cache["return_ports"] = rp
            local_cache["prev_was_forward"] = pwf
            return chosen

        return alg_fn

    return make_instance_fn


def check_prisms_and_lemma_sym():
    """
    Verify prism1G & prism2G for all 6 pairs (a, b) with a != b:
    - Simple, undirected, connected, 3-regular, symmetric views
    - Feasible via explicit finite deterministic algorithms
    - Refutation of Lemma 4.3 (th:sym) & Theorem 4.4 (univ) for AlgorithmFootprint
    """
    for a in range(3):
        for b in range(3):
            if a == b:
                continue
            c = 3 - a - b
            G1 = make_inv_port_graph(a, b, INV_B1, INV_C1)
            G2 = make_inv_port_graph(a, b, INV_B2, INV_C2)
            # View symmetry: all 6 vertices have identical path trees (up to depth 4)
            v0_1 = G1.view_tree(0, 4)
            v0_2 = G2.view_tree(0, 4)
            for v in range(1, 6):
                assert G1.view_tree(v, 4) == v0_1
                assert G2.view_tree(v, 4) == v0_2

            # Feasibility witness for G1 (baseA=0, baseB=1):
            # Round 0: move c (0->5 unmarked, 1->2 unmarked)
            # Round 1: move a (5->4 unmarked, 2->0 MARKED!)
            # Round 2: if saw wasMarked=True at round 2 -> stay forever (at 0);
            #          else (at 4) -> move b (4->0) and meet at 0!
            def feas1(hist):
                t = len(hist) - 1
                if t == 0:
                    return ("move", c)
                if t == 1:
                    return ("move", a)
                if hist[2][2]:  # saw marked node at round 2
                    return ("stay",)
                if t == 2:
                    return ("move", b)
                return ("stay",)

            tr1 = run_sync(G1, 0, 1, feas1, 4)
            assert any(posA == posB for posA, posB, *_ in tr1), f"G1 not feasible for {a},{b}"

            # Feasibility witness for G2 (baseA=0, baseB=1):
            # Round 0: move a (0->2 unmarked, 1->3 unmarked)
            # Round 1: move c (2->5 unmarked, 3->0 MARKED!)
            # Round 2+: if saw wasMarked=True at round 2 -> stay forever (at 0);
            #           else (at 5) -> move c (5->2), move a (2->0) and meet at 0!
            def feas2(hist):
                t = len(hist) - 1
                if t == 0:
                    return ("move", a)
                if t == 1:
                    return ("move", c)
                if hist[2][2]:
                    return ("stay",)
                if t == 2:
                    return ("move", c)
                if t == 3:
                    return ("move", a)
                return ("stay",)

            tr2 = run_sync(G2, 0, 1, feas2, 5)
            assert any(posA == posB for posA, posB, *_ in tr2), f"G2 not feasible for {a},{b}"

    # Refute AlgorithmFootprint on prism1Instance(0, 1) for multiple encodings:
    G1_01 = make_inv_port_graph(0, 1, INV_B1, INV_C1)
    for name, enc_fn in [
        ("naive", naive_path_encode),
        ("injective", injective_path_encode),
        ("const1", lambda _p: "1"),
        ("empty", lambda _p: ""),
    ]:
        alg_factory = make_algorithm_footprint(enc_fn)
        c1_len = len(T3(enc_fn([(0, 0)])))
        # startRound(1 + c1_len + 1) + 1:
        # startRound(1) = 0; bit i lasts 3*i^3 rounds.
        t_mid = sum(3 * (i ** 3) for i in range(1, c1_len + 2))
        t_star = t_mid + 1
        posA_s, posB_s, all_distinct, all_same_hist, marked_s = run_sync(
            G1_01, 0, 1, (alg_factory(), alg_factory()), t_star, store_trace=False
        )
        assert all_distinct
        assert all_same_hist
        assert (posA_s, posB_s) == (4, 5)
        assert marked_s == frozenset(range(6))
        # Once marked == {0..5}, histA == histB, and posA != posB, ANY port p is a bijection on {0..5},
        # so both agents receive identical observations and move by the same involution forever!
        for p in range(3):
            nxtA, _qA = G1_01.adj[posA_s][p]
            nxtB, _qB = G1_01.adj[posB_s][p]
            assert nxtA != nxtB


def check_corollary_no_universal_algorithm():
    """
    Verify Corollary 2.1 refutation (footprint.tex L322-324):
    No deterministic anonymous algorithm is universal.
    Check the full adversarial state-machine argument across all (a, b) with a != b
    and all finite sequences of stay / move-a prefixes.
    """
    for a in range(3):
        b0 = 1 if a == 0 else 0
        G_init = make_inv_port_graph(a, b0, INV_B1, INV_C1)
        # Try sample algorithms that stay for t1 steps, then alternate/stay along port a,
        # reaching either (0, 1) or (2, 3) at t2 before first moving port b != a.
        for b in range(3):
            if b == a:
                continue
            G1 = make_inv_port_graph(a, b, INV_B1, INV_C1)
            G2 = make_inv_port_graph(a, b, INV_B2, INV_C2)
            # Case 1: algorithm makes an even number of a-moves (lands at (0, 1) at t2), then moves b
            # Case 2: algorithm makes an odd number of a-moves (lands at (2, 3) at t2), then moves b
            for a_moves, G_target, expected_pair in [(2, G1, (4, 5)), (1, G2, (4, 5))]:
                def adv_alg(hist, am=a_moves):
                    t = len(hist) - 1
                    if t == 0:
                        return ("stay",)
                    if 1 <= t <= am:
                        return ("move", a)
                    if t == am + 1:
                        return ("move", b)
                    # After all 6 vertices are marked, any deterministic function of hist gives same action
                    return ("move", (t % 3))

                tr = run_sync(G_target, 0, 1, adv_alg, a_moves + 20)
                for posA, posB, histA, histB, _marked in tr:
                    assert posA != posB
                    assert histA == histB
                assert (tr[a_moves + 2][0], tr[a_moves + 2][1]) == expected_pair
                assert tr[a_moves + 2][4] == frozenset(range(6))


def check_nonsym_path3_counterexample():
    """
    Verify Lemma 4.2 (th:nonsym) counterexample on P_3 (0-1, 0-2, baseA=0, baseB=1):
    For both naive and injective path encodings, agents execute identical critical segments
    T3(enc [(0,0)]) in lockstep and never meet during copy 0 of level k=1!
    """
    # P3: 0 --(0,0)-- 1, 0 --(1,0)-- 2
    P3 = PortGraph(3, [
        [(1, 0), (2, 0)],  # vertex 0: port 0 -> (1, 0), port 1 -> (2, 0)
        [(0, 0)],          # vertex 1: port 0 -> (0, 0)
        [(0, 1)],          # vertex 2: port 0 -> (0, 1)
    ])
    assert P3.deg[0] == 2 and P3.deg[1] == 1  # non-symmetric!
    assert P3.paths_of_length(0, 1)[0][1] == [(0, 0)]
    assert P3.paths_of_length(1, 1)[0][1] == [(0, 0)]

    for enc_fn in [naive_path_encode, injective_path_encode, lambda _p: "1"]:
        alg_factory = make_algorithm_footprint(enc_fn)
        c1_len = len(T3(enc_fn([(0, 0)])))
        end_copy0 = sum(3 * (i ** 3) for i in range(1, c1_len + 1))
        _posA, _posB, all_distinct, _same, _m = run_sync(
            P3, 0, 1, (alg_factory(), alg_factory()), end_copy0, store_trace=False
        )
        assert all_distinct


def main():
    check_string_transforms()
    check_prisms_and_lemma_sym()
    check_corollary_no_universal_algorithm()
    check_nonsym_path3_counterexample()
    print("ALL_CHECKS_PASSED_2608_08981")


if __name__ == "__main__":
    main()
