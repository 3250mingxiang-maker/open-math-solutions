// Check positive-hint text LRAT proofs of UNSAT for the plain DIMACS files
// written by contacts.py.  Deletions are optional inferences and ignored.
// Optionally list the original clauses used by the final contradiction.
#include <charconv>
#include <climits>
#include <cstddef>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;

static void check(bool ok, const char* problem) {
    if (!ok) throw std::runtime_error(problem);
}

// Only whitespace, decimal integers and the explicit deletion token occur.
struct Tokens {
    const char *p, *end;
    explicit Tokens(const std::string &s) : p(s.data()), end(s.data()+s.size()) {}
    void space() {
        while (p != end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
    }
    bool done() { space(); return p == end; }
    int number() {
        space();
        int n;
        auto r = std::from_chars(p, end, n);
        check(r.ec == std::errc{} && n != INT_MIN, "bad or missing integer");
        p = r.ptr;
        check(p == end || *p == ' ' || *p == '\t' || *p == '\r', "invalid separator");
        return n;
    }
    bool deletion() {
        space();
        if (p == end || *p != 'd') return false;
        ++p;
        return true;
    }
    Clause literals(int vars) {
        Clause c;
        for (int l; (l = number()) != 0; ) {
            check(std::abs(l) <= vars, "variable out of range");
            c.push_back(l);
        }
        return c;
    }
};

int main(int argc, char** argv) try {
    check(argc == 3 || argc == 4, "usage: check_rup input.cnf proof.lrat [core.txt]");
    std::ifstream src(argv[1]), proof(argv[2]);
    check(src.is_open() && proof.is_open(), "missing input or proof");
    std::string line;
    check(bool(std::getline(src, line)) && line.compare(0,6,"p cnf ")==0, "DIMACS header");
    Tokens header(line);
    header.p += 6;
    const int vars = header.number(), m = header.number();
    check(header.done() && vars > 0 && vars <= 1000000 && m > 0 && m < 10000000, "dimensions");
    std::vector<Clause> clauses(1), antecedents;
    clauses.reserve(m+1);
    for (int j = 1; j <= m; ++j) {
        check(bool(std::getline(src, line)), "truncated DIMACS");
        Tokens t(line);
        clauses.push_back(t.literals(vars));
        check(t.done(), "extra data after clause");
    }
    check(!std::getline(src, line) && src.eof(), "extra DIMACS rows");
    std::vector<int> value(vars+1);
    std::vector<int> trail;
    const auto mark = [&](int literal) {
        int &x = value[std::abs(literal)];
        if (!x) trail.push_back(std::abs(literal));
        check(!x || x == literal, "inconsistent assignment");
        x = literal;
    };
    bool empty = false;
    int previous = m;
    long long visits = 0;
    while (std::getline(proof, line)) {
        Tokens t(line);
        int id = t.number();
        if (t.deletion()) {
            while (int j = t.number()) check(0 < j && j <= previous, "deletion index");
            check(t.done(), "deletion suffix");
            continue;
        }
        check(!empty, "unexpected lemma after contradiction");
        check(id > previous && id < 50000000 && id-previous <= 1000, "clause order");
        previous = id;
        Clause lemma = t.literals(vars);
        for (int l : lemma) mark(-l);
        bool conflict = false;
        Clause reasons;
        while (int j = t.number()) {
            check(j > 0 && std::size_t(j) < clauses.size(), "non-RUP or forward hint");
            const auto &c = clauses[j];
            check(!c.empty(), "missing antecedent");
            if (conflict) continue;
            ++visits;
            if (argc == 4) reasons.push_back(j);
            int unit = 0;
            for (int l : c) {
                int x = value[std::abs(l)];
                check(x != l, "satisfied antecedent");
                if (x == 0) {
                    check(!unit || unit == l, "non-unit antecedent");
                    unit = l;
                }
            }
            if (unit) mark(unit);
            else conflict = true;
        }
        check(t.done() && conflict, "no unit contradiction");
        for (int x : trail) value[x] = 0;
        trail.clear();
        empty = lemma.empty();
        clauses.resize(id);
        clauses.push_back(std::move(lemma));
        if (argc == 4) {
            antecedents.resize(id-m-1);
            antecedents.push_back(std::move(reasons));
        }
    }
    check(proof.eof() && empty, "proof lacks final empty clause");
    if (argc == 4) {
        std::vector<bool> used(previous+1);
        used[previous] = true;
        for (int i = previous; i > m; --i) {
            if (used[i]) for (int j : antecedents[i-m-1]) used[j] = true;
        }
        std::ofstream out(argv[3]);
        int count = 0;
        for (int i = 1; i <= m; ++i) if (used[i]) {
            out << i << '\n';
            ++count;
        }
        out.close();
        check(bool(out) && count, "core write failed");
        std::cout << "core " << count << " ";
    }
    std::cout << "PASS RUP " << vars << " variables " << m << " clauses "
              << visits << " hints\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "REJECT " << e.what() << "\n";
    return 1;
}
