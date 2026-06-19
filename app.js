/**
 * Proof Explorer v2.0 - Interactive Theorem Prover Engine
 * Implements first-order term parsing, pattern matching, substitution,
 * dynamic subgoal tree management, and automated BFS/DFS proof search.
 */

// ==========================================================================
// 1. Term Tokenizer & AST Parser
// ==========================================================================

function tokenize(str) {
  // Tokenize word characters, numbers, operators, parentheses, commas
  return str.match(/[a-zA-Z_][a-zA-Z0-9_]*|[0-9]+|[\+\-\*\/\(\),]/g) || [];
}

/**
 * Recusive Descent Parser for math expressions.
 * Grammar:
 *   Expr    -> MulExpr (('+' | '-') MulExpr)*
 *   MulExpr -> Primary (('*' | '/') Primary)*
 *   Primary -> '(' Expr ')' | Name '(' Args? ')' | Name
 *   Args    -> Expr (',' Expr)*
 */
function parseExpression(tokens) {
  let index = 0;

  function parseAdd() {
    let left = parseMul();
    while (index < tokens.length && (tokens[index] === '+' || tokens[index] === '-')) {
      let op = tokens[index++];
      let right = parseMul();
      left = { type: "op", op: op, left: left, right: right };
    }
    return left;
  }

  function parseMul() {
    let left = parsePrimary();
    while (index < tokens.length && (tokens[index] === '*' || tokens[index] === '/')) {
      let op = tokens[index++];
      let right = parsePrimary();
      left = { type: "op", op: op, left: left, right: right };
    }
    return left;
  }

  function parsePrimary() {
    if (index >= tokens.length) return null;
    let token = tokens[index++];

    if (token === '(') {
      let expr = parseAdd();
      if (index < tokens.length && tokens[index] === ')') {
        index++; // consume ')'
      }
      return expr;
    }

    // Check if it is a predicate/function call like Even(x)
    if (index < tokens.length && tokens[index] === '(') {
      index++; // consume '('
      let args = [];
      if (index < tokens.length && tokens[index] !== ')') {
        args.push(parseAdd());
        while (index < tokens.length && tokens[index] === ',') {
          index++; // consume ','
          args.push(parseAdd());
        }
      }
      if (index < tokens.length && tokens[index] === ')') {
        index++; // consume ')'
      }
      return { type: "pred", name: token, args: args };
    }

    // Atom (var or constant)
    return { type: "atom", name: token };
  }

  try {
    const ast = parseAdd();
    return ast;
  } catch (err) {
    console.error("Parse error", err);
    return null;
  }
}

function stringify(node) {
  if (!node) return "";
  if (node.type === "atom") return node.name;
  if (node.type === "op") {
    return `${stringify(node.left)} ${node.op} ${stringify(node.right)}`;
  }
  if (node.type === "pred") {
    return `${node.name}(${node.args.map(stringify).join(", ")})`;
  }
  return "";
}

// ==========================================================================
// 2. First-Order Pattern Matcher & Substituter
// ==========================================================================

/**
 * Matches a pattern (containing variables) against a concrete expression.
 * Returns a bindings map (e.g. { x: "a", y: "b" }) if successful, or null.
 */
function match(pat, expr, variables, bindings = {}) {
  if (!pat || !expr) return null;

  // If pat is a variable, bind it
  if (pat.type === "atom" && variables.includes(pat.name)) {
    const varName = pat.name;
    const exprStr = stringify(expr);
    if (bindings[varName] !== undefined) {
      return bindings[varName] === exprStr ? bindings : null;
    } else {
      let newBindings = { ...bindings };
      newBindings[varName] = exprStr;
      return newBindings;
    }
  }

  // If both are atoms, they must be identical
  if (pat.type === "atom" && expr.type === "atom") {
    return pat.name === expr.name ? bindings : null;
  }

  // If both are operators, operators and child terms must match
  if (pat.type === "op" && expr.type === "op") {
    if (pat.op !== expr.op) return null;
    let b1 = match(pat.left, expr.left, variables, bindings);
    if (!b1) return null;
    return match(pat.right, expr.right, variables, b1);
  }

  // If both are predicates, names and args must match
  if (pat.type === "pred" && expr.type === "pred") {
    if (pat.name !== expr.name) return null;
    if (pat.args.length !== expr.args.length) return null;
    let currentBindings = bindings;
    for (let i = 0; i < pat.args.length; i++) {
      currentBindings = match(pat.args[i], expr.args[i], variables, currentBindings);
      if (!currentBindings) return null;
    }
    return currentBindings;
  }

  return null;
}

/**
 * Substitutes variables in an AST using a bindings map.
 */
function substitute(node, variables, bindings) {
  if (!node) return null;
  if (node.type === "atom") {
    if (variables.includes(node.name) && bindings[node.name] !== undefined) {
      return parseExpression(tokenize(bindings[node.name]));
    }
    return { ...node };
  }
  if (node.type === "op") {
    return {
      type: "op",
      op: node.op,
      left: substitute(node.left, variables, bindings),
      right: substitute(node.right, variables, bindings)
    };
  }
  if (node.type === "pred") {
    return {
      type: "pred",
      name: node.name,
      args: node.args.map(arg => substitute(arg, variables, bindings))
    };
  }
  return node;
}

// ==========================================================================
// 3. Theorem Library (Knowledge Base)
// ==========================================================================

const INITIAL_THEOREMS = [
  {
    id: "thm_even_add",
    name: "Even Addition",
    premises: ["Even(x)", "Even(y)"],
    conclusion: "Even(x + y)",
    variables: ["x", "y"]
  },
  {
    id: "thm_odd_add",
    name: "Odd Addition",
    premises: ["Odd(x)", "Odd(y)"],
    conclusion: "Even(x + y)",
    variables: ["x", "y"]
  },
  {
    id: "thm_even_mul_l",
    name: "Even Mul Left",
    premises: ["Even(x)"],
    conclusion: "Even(x * y)",
    variables: ["x", "y"]
  },
  {
    id: "thm_even_mul_r",
    name: "Even Mul Right",
    premises: ["Even(y)"],
    conclusion: "Even(x * y)",
    variables: ["x", "y"]
  },
  {
    id: "thm_odd_even_add",
    name: "Odd-Even Add",
    premises: ["Odd(x)", "Even(y)"],
    conclusion: "Odd(x + y)",
    variables: ["x", "y"]
  },
  {
    id: "thm_square_even",
    name: "Square Even",
    premises: ["Even(x * x)"],
    conclusion: "Even(x)",
    variables: ["x"]
  },
  {
    id: "axiom_even_two",
    name: "Axiom: Even 2",
    premises: [],
    conclusion: "Even(2)",
    variables: []
  },
  {
    id: "axiom_even_zero",
    name: "Axiom: Even 0",
    premises: [],
    conclusion: "Even(0)",
    variables: []
  }
];

// ==========================================================================
// 4. Lean Mathlib Knowledge Base
// ==========================================================================

const MATHLIB_DB = {
  theorems: [
    {
      id: "fermat_little",
      name: "Fermat's Little Theorem",
      nameKo: "페르마의 소정리",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "ZMod.units_pow_card_sub_one_eq_one",
      description: "소수 p에 대해 p로 나누어지지 않는 정수 a는 a^(p-1) ≡ 1 (mod p)를 만족한다.",
      statement: "∀ p : ℕ [hp : Fact p.Prime] (a : ZMod p) (ha : a ≠ 0), a ^ (p - 1) = 1",
      dependencies: ["lagrange_theorem", "group_order_divides", "zmod_prime_field", "fintype_card"],
      proofTree: {
        id: "root",
        label: "Fermat's Little Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "소수 p에 대해 a^(p-1) ≡ 1 (mod p) 임을 증명한다.",
        preGoal: "⊢ ∀ (a : ZMod p), a ≠ 0 → a ^ (p-1) = 1",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem ZMod.units_pow_card_sub_one_eq_one ...",
        children: [
          {
            id: "n1",
            label: "Units of ZMod p",
            tactic: "have : IsUnit a",
            level: 1,
            explanation: "a ≠ 0이므로, 소수 체 ZMod p에서 a는 가역원(unit)임을 보인다.",
            preGoal: "ha : a ≠ 0 ⊢ IsUnit a",
            postGoal: "⊢ a ^ (p-1) = 1",
            leanCode: "have ha_unit : IsUnit a := ZMod.isUnit_of_ne_zero a ha",
            children: [
              {
                id: "n1_1",
                label: "ZMod p is a Field",
                tactic: "exact ZMod.instField",
                level: 2,
                explanation: "소수 p에 대해 ZMod p는 체(field)이므로, 0이 아닌 모든 원소는 역원이 존재한다.",
                preGoal: "⊢ Field (ZMod p)",
                postGoal: "Field (ZMod p) ✓",
                leanCode: "exact ZMod.instField p",
                children: []
              },
              {
                id: "n1_2",
                label: "isUnit_of_ne_zero",
                tactic: "apply ZMod.isUnit_of_ne_zero",
                level: 3,
                explanation: "체에서 a ≠ 0 이면 IsUnit a (역원 존재)가 성립한다는 보조정리를 적용한다.",
                preGoal: "⊢ IsUnit a",
                postGoal: "goals accomplished ✓",
                leanCode: "exact ZMod.isUnit_of_ne_zero a ha",
                children: []
              }
            ]
          },
          {
            id: "n2",
            label: "Lagrange's Theorem",
            tactic: "apply lagrange",
            level: 1,
            explanation: "유한군의 원소 g의 위수(order)는 군의 크기(cardinality)를 나눈다는 라그랑주 정리를 적용한다.",
            preGoal: "ha_unit : IsUnit a ⊢ orderOf a ∣ (ZMod p)ˣ.card",
            postGoal: "⊢ a ^ (ZMod p)ˣ.card = 1",
            leanCode: "have h_ord := orderOf_dvd_card (a.unitOfNeZero ha)",
            children: [
              {
                id: "n2_1",
                label: "Finite Group Structure",
                tactic: "infer_instance",
                level: 2,
                explanation: "(ZMod p)ˣ 는 유한군(Finite Group)임을 타입 시스템이 자동으로 추론한다.",
                preGoal: "⊢ Fintype (ZMod p)ˣ",
                postGoal: "Fintype (ZMod p)ˣ ✓",
                leanCode: "haveI : Fintype (ZMod p)ˣ := inferInstance",
                children: []
              },
              {
                id: "n2_2",
                label: "Order divides cardinality",
                tactic: "exact orderOf_dvd_card",
                level: 2,
                explanation: "유한군의 임의 원소의 위수(order)는 군의 크기(cardinality)를 반드시 나눈다.",
                preGoal: "⊢ orderOf u ∣ Fintype.card Gˣ",
                postGoal: "goals accomplished ✓",
                leanCode: "exact orderOf_dvd_card",
                children: []
              }
            ]
          },
          {
            id: "n3",
            label: "Card(ZMod p)ˣ = p - 1",
            tactic: "simp [ZMod.card_units_eq_totient]",
            level: 1,
            explanation: "소수 p에서 가역원 집합 (ZMod p)ˣ의 원소 개수가 p-1임을 오일러 토티언트 함수를 이용해 계산한다.",
            preGoal: "⊢ (ZMod p)ˣ.card = p - 1",
            postGoal: "goals accomplished ✓",
            leanCode: "simp [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]",
            children: []
          },
          {
            id: "n4",
            label: "pow_orderOf_eq_one → pow_card",
            tactic: "rw [← h_ord]; exact pow_orderOf_eq_one",
            level: 1,
            explanation: "order(a)가 p-1을 나누므로, a^(p-1) = (a^order(a))^k = 1^k = 1 임을 유도한다.",
            preGoal: "h_ord : orderOf a ∣ p-1 ⊢ a^(p-1) = 1",
            postGoal: "goals accomplished ✓",
            leanCode: "exact pow_eq_one_of_orderOf_dvd h_ord",
            children: [
              {
                id: "n4_1",
                label: "pow_orderOf_eq_one",
                tactic: "exact pow_orderOf_eq_one a",
                level: 3,
                explanation: "군의 원소 g에 대해 g^(orderOf g) = 1이라는 위수의 정의적 성질을 적용한다.",
                preGoal: "⊢ a ^ orderOf a = 1",
                postGoal: "goals accomplished ✓",
                leanCode: "exact pow_orderOf_eq_one a",
                children: []
              }
            ]
          }
        ]
      }
    },
    {
      id: "lagrange_theorem",
      name: "Lagrange's Theorem",
      nameKo: "라그랑주 정리",
      category: "Group Theory",
      categoryKo: "군론",
      lean_name: "Subgroup.card_dvd_card",
      description: "유한군 G의 부분군 H의 크기(위수)는 G의 크기를 나눈다.",
      statement: "∀ (G : Type*) [Group G] [Fintype G] (H : Subgroup G), H.card ∣ Fintype.card G",
      dependencies: ["coset_partition", "orbit_stabilizer", "fintype_card"],
      proofTree: {
        id: "root",
        label: "Lagrange's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "유한군 G의 부분군 H에 대해 |H| ∣ |G|를 증명한다.",
        preGoal: "⊢ H.card ∣ Fintype.card G",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem Subgroup.card_dvd_card ...",
        children: [
          {
            id: "n1",
            label: "Left Coset Partition",
            tactic: "have := coset_partition",
            level: 1,
            explanation: "G는 H의 좌잉여류(left cosets)들로 분할(partition)된다. 각 잉여류는 서로 크기가 같다.",
            preGoal: "⊢ G는 H의 좌잉여류로 분할됨",
            postGoal: "partition ✓",
            leanCode: "have h_part := H.leftCosetsEquiv",
            children: [
              {
                id: "n1_1",
                label: "Cosets are disjoint",
                tactic: "exact Subgroup.disjoint_cosets",
                level: 2,
                explanation: "서로 다른 두 좌잉여류는 반드시 서로소(disjoint)임을 증명한다.",
                preGoal: "⊢ ∀ a b, a ∈ G → b ∈ G → aH ∩ bH ≠ ∅ → aH = bH",
                postGoal: "goals accomplished ✓",
                leanCode: "exact Subgroup.cosets_disjoint_or_equal H",
                children: []
              },
              {
                id: "n1_2",
                label: "Each coset has |H| elements",
                tactic: "exact card_leftCoset_eq",
                level: 2,
                explanation: "각각의 좌잉여류 aH는 H와 같은 크기를 가진다. (a * · 는 전단사 함수이기 때문)",
                preGoal: "⊢ ∀ a, Fintype.card (leftCoset a H) = H.card",
                postGoal: "goals accomplished ✓",
                leanCode: "exact Subgroup.card_leftCoset H",
                children: []
              }
            ]
          },
          {
            id: "n2",
            label: "Index calculation",
            tactic: "use H.index",
            level: 1,
            explanation: "G의 H에 대한 지표(index) [G:H]를 H의 좌잉여류 수로 정의하면, |G| = [G:H] × |H|가 성립한다.",
            preGoal: "⊢ ∃ k, Fintype.card G = k * H.card",
            postGoal: "goals accomplished ✓",
            leanCode: "exact Subgroup.card_mul_index H",
            children: []
          }
        ]
      }
    },
    {
      id: "group_order_divides",
      name: "Order Divides Group Order",
      nameKo: "원소 위수 분할 정리",
      category: "Group Theory",
      categoryKo: "군론",
      lean_name: "orderOf_dvd_card",
      description: "유한군에서 임의의 원소 g의 위수(order)는 군의 크기를 나눈다.",
      statement: "∀ {G : Type*} [Group G] [Fintype G] (g : G), orderOf g ∣ Fintype.card G",
      dependencies: ["lagrange_theorem", "cyclic_subgroup"],
      proofTree: {
        id: "root",
        label: "orderOf g ∣ card G",
        tactic: "theorem",
        level: 1,
        explanation: "g가 생성하는 순환 부분군 ⟨g⟩의 크기가 orderOf g이며, 라그랑주 정리로 증명한다.",
        preGoal: "⊢ orderOf g ∣ Fintype.card G",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem orderOf_dvd_card [Fintype G] (g : G) : orderOf g ∣ Fintype.card G",
        children: [
          {
            id: "n1",
            label: "Cyclic Subgroup ⟨g⟩",
            tactic: "let H := Subgroup.zpowers g",
            level: 1,
            explanation: "g로 생성되는 순환 부분군 H = ⟨g⟩ = {g^n | n ∈ ℤ}를 구성한다.",
            preGoal: "g : G ⊢ ∃ H : Subgroup G, H.card = orderOf g",
            postGoal: "H := Subgroup.zpowers g ✓",
            leanCode: "let H := Subgroup.zpowers g",
            children: []
          },
          {
            id: "n2",
            label: "card(⟨g⟩) = orderOf g",
            tactic: "rw [Subgroup.card_zpowers]",
            level: 1,
            explanation: "순환 부분군 ⟨g⟩의 크기는 정확히 g의 위수(orderOf g)와 같다.",
            preGoal: "⊢ H.card = orderOf g",
            postGoal: "goals accomplished ✓",
            leanCode: "rw [Subgroup.card_zpowers g]",
            children: []
          },
          {
            id: "n3",
            label: "Apply Lagrange",
            tactic: "exact Subgroup.card_dvd_card H",
            level: 1,
            explanation: "라그랑주 정리를 적용하여 |⟨g⟩| = orderOf g 가 |G|를 나눔을 결론짓는다.",
            preGoal: "⊢ orderOf g ∣ Fintype.card G",
            postGoal: "goals accomplished ✓",
            leanCode: "exact Subgroup.card_dvd_card (Subgroup.zpowers g)",
            children: []
          }
        ]
      }
    },
    {
      id: "eulers_theorem",
      name: "Euler's Totient Theorem",
      nameKo: "오일러의 토티언트 정리",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "Nat.ModEq.pow_totient",
      description: "gcd(a, n) = 1이면, a^φ(n) ≡ 1 (mod n) 이다.",
      statement: "∀ (a n : ℕ), Nat.Coprime a n → a ^ n.totient ≡ 1 [MOD n]",
      dependencies: ["lagrange_theorem", "units_zmod", "totient_def"],
      proofTree: {
        id: "root",
        label: "Euler's Totient Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "gcd(a,n)=1인 정수 a에 대해 a^φ(n) ≡ 1 (mod n)을 증명한다.",
        preGoal: "⊢ a ^ n.totient ≡ 1 [MOD n]",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem Nat.ModEq.pow_totient ...",
        children: [
          {
            id: "n1",
            label: "Lift to (ZMod n)ˣ",
            tactic: "lift a to (ZMod n)ˣ",
            level: 1,
            explanation: "gcd(a,n)=1이므로 a는 ZMod n의 가역원(unit)으로 승격될 수 있다.",
            preGoal: "h : Nat.Coprime a n ⊢ (a : ZMod n)ˣ 존재",
            postGoal: "u : (ZMod n)ˣ ✓",
            leanCode: "obtain ⟨u, hu⟩ := ZMod.unitOfCoprime a h",
            children: []
          },
          {
            id: "n2",
            label: "card((ZMod n)ˣ) = φ(n)",
            tactic: "rw [ZMod.card_units_eq_totient]",
            level: 1,
            explanation: "(ZMod n)ˣ 의 원소 개수는 오일러 토티언트 φ(n)과 같다.",
            preGoal: "⊢ Fintype.card (ZMod n)ˣ = n.totient",
            postGoal: "goals accomplished ✓",
            leanCode: "rw [ZMod.card_units_eq_totient n]",
            children: []
          },
          {
            id: "n3",
            label: "Apply Lagrange via orderOf",
            tactic: "exact pow_card_eq_one u",
            level: 1,
            explanation: "라그랑주 정리에 의해 u^|G| = 1 이므로, u^φ(n) = 1 임이 성립한다.",
            preGoal: "⊢ u ^ φ(n) = 1",
            postGoal: "goals accomplished ✓",
            leanCode: "exact pow_card_eq_one u",
            children: []
          }
        ]
      }
    },
    {
      id: "chinese_remainder",
      name: "Chinese Remainder Theorem",
      nameKo: "중국인의 나머지 정리",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "ZMod.chineseRemainder",
      description: "gcd(m,n)=1이면, 방정식 x≡a(mod m), x≡b(mod n)는 mod mn에서 유일한 해를 가진다.",
      statement: "∀ (m n : ℕ) (h : Nat.Coprime m n), ZMod (m * n) ≃+* ZMod m × ZMod n",
      dependencies: ["ring_isomorphism", "coprime_def", "fintype_card"],
      proofTree: {
        id: "root",
        label: "Chinese Remainder Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "Z/mnZ ≅ Z/mZ × Z/nZ 인 환 동형사상을 구성한다.",
        preGoal: "h : Nat.Coprime m n ⊢ ZMod (m*n) ≃+* ZMod m × ZMod n",
        postGoal: "goals accomplished ✓",
        leanCode: "def ZMod.chineseRemainder (h : Nat.Coprime m n) : ZMod (m * n) ≃+* ZMod m × ZMod n",
        children: [
          {
            id: "n1",
            label: "Define ring hom φ",
            tactic: "refine RingHom.ofBijective ?_ ?_",
            level: 1,
            explanation: "φ: Z/mnZ → Z/mZ × Z/nZ 를 φ(x) = (x mod m, x mod n)으로 정의한다.",
            preGoal: "⊢ ∃ φ : ZMod(m*n) →+* ZMod m × ZMod n, Bijective φ",
            postGoal: "φ defined ✓",
            leanCode: "let φ := ZMod.castHom (dvd_mul_right m n) (ZMod m) ×ᵣ ZMod.castHom (dvd_mul_left n m) (ZMod n)",
            children: []
          },
          {
            id: "n2",
            label: "φ is injective",
            tactic: "exact φ.injective",
            level: 1,
            explanation: "gcd(m,n)=1이므로 x ≡ 0(mod m), x ≡ 0(mod n)이면 x ≡ 0(mod mn).",
            preGoal: "⊢ Function.Injective φ",
            postGoal: "goals accomplished ✓",
            leanCode: "exact chineseRemainder_injective h",
            children: []
          },
          {
            id: "n3",
            label: "φ is surjective",
            tactic: "exact φ.surjective",
            level: 1,
            explanation: "크기 비교: |Z/mnZ| = mn = m*n = |Z/mZ × Z/nZ|. 단사이면 전사.",
            preGoal: "⊢ Function.Surjective φ",
            postGoal: "goals accomplished ✓",
            leanCode: "exact Fintype.bijective_iff_injective.mp (chineseRemainder_injective h)",
            children: []
          }
        ]
      }
    },
    {
      id: "cauchy_theorem",
      name: "Cauchy's Theorem",
      nameKo: "코시 정리 (군론)",
      category: "Group Theory",
      categoryKo: "군론",
      lean_name: "exists_prime_orderOf_dvd_card",
      description: "유한군 G의 크기가 소수 p로 나누어지면, G에는 위수 p인 원소가 존재한다.",
      statement: "∀ {G : Type*} [Group G] [Fintype G] (p : ℕ) [hp : Fact p.Prime], p ∣ Fintype.card G → ∃ g : G, orderOf g = p",
      dependencies: ["lagrange_theorem", "sylow_theorem", "prime_def"],
      proofTree: {
        id: "root",
        label: "Cauchy's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "p | |G|이면, G에 위수 p인 원소가 존재한다. 실로 정리로 증명 가능하다.",
        preGoal: "hp : p.Prime  h : p ∣ Fintype.card G ⊢ ∃ g : G, orderOf g = p",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem exists_prime_orderOf_dvd_card ...",
        children: [
          {
            id: "n1",
            label: "Sylow p-subgroup exists",
            tactic: "obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime p G",
            level: 1,
            explanation: "실로 정리(Sylow's Theorem)에 의해, p^k | |G|이면 크기 p^k인 부분군이 존재한다.",
            preGoal: "h : p ∣ Fintype.card G ⊢ ∃ P : Sylow p G, True",
            postGoal: "P : Sylow p G ✓",
            leanCode: "have P := default (Sylow p G)",
            children: []
          },
          {
            id: "n2",
            label: "Pick non-identity element",
            tactic: "obtain ⟨g, hg⟩ := P.exists_ne_one",
            level: 1,
            explanation: "크기가 p인 부분군에서 단위원이 아닌 원소 g를 선택한다.",
            preGoal: "P : Sylow p G ⊢ ∃ g ∈ P, g ≠ 1",
            postGoal: "g : G, g ≠ 1, g ∈ P ✓",
            leanCode: "obtain ⟨g, hg_mem, hg_ne⟩ := P.exists_ne_one",
            children: []
          },
          {
            id: "n3",
            label: "orderOf g = p",
            tactic: "exact orderOf_eq_prime hg_ne",
            level: 1,
            explanation: "g ≠ 1이고 g ∈ P (|P|=p, p 소수)이므로 orderOf g = p 이다.",
            preGoal: "g ≠ 1, g ∈ P, |P|=p ⊢ orderOf g = p",
            postGoal: "goals accomplished ✓",
            leanCode: "exact orderOf_eq_prime hp.out hg_ne",
            children: []
          }
        ]
      }
    },
    {
      id: "sylow_theorem",
      name: "Sylow's First Theorem",
      nameKo: "실로의 제1정리",
      category: "Group Theory",
      categoryKo: "군론",
      lean_name: "Sylow.exists",
      description: "p^k가 유한군 G의 크기를 나누면, 크기가 p^k인 부분군(Sylow p-subgroup)이 존재한다.",
      statement: "∀ {G : Type*} [Group G] [Fintype G] (p : ℕ) (k : ℕ), p ^ k ∣ Fintype.card G → ∃ H : Subgroup G, H.card = p ^ k",
      dependencies: ["lagrange_theorem", "group_action", "prime_def"],
      proofTree: {
        id: "root",
        label: "Sylow's First Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "p^k | |G|이면 크기 p^k인 부분군 존재를 군 작용으로 증명한다.",
        preGoal: "h : p ^ k ∣ Fintype.card G ⊢ ∃ H : Subgroup G, H.card = p^k",
        postGoal: "goals accomplished ✓",
        leanCode: "instance instNonempty_Sylow : Nonempty (Sylow p G)",
        children: [
          {
            id: "n1",
            label: "G acts on subsets of size p^k",
            tactic: "let X := {S : Finset G | S.card = p^k}",
            level: 1,
            explanation: "G가 크기 p^k인 자신의 부분집합들의 집합 X에 좌변환으로 작용한다고 설정한다.",
            preGoal: "⊢ G는 X에 작용함",
            postGoal: "group action defined ✓",
            leanCode: "let X := {S : Finset G | S.card = p ^ k}; letI := G.actOnFinsets X",
            children: []
          },
          {
            id: "n2",
            label: "Count orbits via p-divisibility",
            tactic: "apply not_dvd_of_orbit",
            level: 1,
            explanation: "p-군 작용의 고정점 정리로, 어떤 궤도의 크기가 p로 나누어지지 않음을 보인다.",
            preGoal: "⊢ ∃ S ∈ X, p ∤ |Orbit(G, S)|",
            postGoal: "S₀ found ✓",
            leanCode: "exact exists_fixed_point_of_prime_pow_dvd h",
            children: []
          },
          {
            id: "n3",
            label: "Stabilizer is Sylow subgroup",
            tactic: "exact stabilizer_is_subgroup",
            level: 1,
            explanation: "S₀의 안정화 부분군(stabilizer) Stab(S₀)이 크기 p^k인 부분군이다.",
            preGoal: "S₀ : X ⊢ Stab(S₀).card = p^k",
            postGoal: "goals accomplished ✓",
            leanCode: "exact stabilizerSylow S₀",
            children: []
          }
        ]
      }
    },
    {
      id: "bezout_theorem",
      name: "Bézout's Theorem",
      nameKo: "베주의 정리",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "Int.gcd_eq_gcd_ab",
      description: "두 정수 a, b에 대해 gcd(a,b) = ax + by를 만족하는 정수 x, y가 존재한다.",
      statement: "∀ (a b : ℤ), ∃ x y : ℤ, a * x + b * y = Int.gcd a b",
      dependencies: ["euclidean_algorithm", "gcd_def"],
      proofTree: {
        id: "root",
        label: "Bézout's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "확장 유클리드 알고리즘으로 ax + by = gcd(a,b)의 정수해 x, y를 구성한다.",
        preGoal: "⊢ ∃ x y : ℤ, a * x + b * y = ↑(Int.gcd a b)",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem Int.gcd_eq_gcd_ab (a b : ℤ) : ...",
        children: [
          {
            id: "n1",
            label: "Extended Euclidean Algorithm",
            tactic: "exact ⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩",
            level: 1,
            explanation: "Lean에서 확장 유클리드 알고리즘은 Int.gcdA, Int.gcdB 함수로 구현되어 있다.",
            preGoal: "⊢ ∃ x y, a*x + b*y = gcd a b",
            postGoal: "goals accomplished ✓",
            leanCode: "⟨Int.gcdA a b, Int.gcdB a b, (Int.gcd_eq_gcd_ab a b).symm⟩",
            children: []
          }
        ]
      }
    },
    {
      id: "infinitely_many_primes",
      name: "Infinitely Many Primes",
      nameKo: "소수는 무한히 많다",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "Nat.infinite_setOf_prime",
      description: "소수는 무한히 많다. (유클리드의 정리)",
      statement: "(setOf Nat.Prime).Infinite",
      dependencies: ["prime_def", "prime_factorization", "bezout_theorem"],
      proofTree: {
        id: "root",
        label: "Infinitely Many Primes",
        tactic: "theorem",
        level: 1,
        explanation: "임의의 유한 소수 집합 S에 대해 S에 속하지 않는 소수를 항상 찾을 수 있음을 증명한다.",
        preGoal: "⊢ (setOf Nat.Prime).Infinite",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem Nat.infinite_setOf_prime : (setOf Nat.Prime).Infinite",
        children: [
          {
            id: "n1",
            label: "Construct N = ∏S + 1",
            tactic: "let N := (∏ p in S, p) + 1",
            level: 1,
            explanation: "유한한 소수 집합 S = {p₁,...,pₖ}에 대해 N = p₁·p₂···pₖ + 1을 만든다.",
            preGoal: "S : Finset ℕ, hS : ∀ p ∈ S, p.Prime ⊢ ∃ q ∉ S, q.Prime",
            postGoal: "N = ∏S + 1 ✓",
            leanCode: "let N := (∏ p in S, p) + 1",
            children: []
          },
          {
            id: "n2",
            label: "N has a prime factor q",
            tactic: "obtain ⟨q, hq, hqN⟩ := N.exists_prime_and_dvd",
            level: 1,
            explanation: "N ≥ 2이므로, N은 소인수 q를 가진다. (모든 자연수 ≥ 2는 소수를 약수로 가진다)",
            preGoal: "⊢ ∃ q : ℕ, q.Prime ∧ q ∣ N",
            postGoal: "q : ℕ, q.Prime, q ∣ N ✓",
            leanCode: "obtain ⟨q, hq_prime, hq_dvd⟩ := (N.exists_prime_and_dvd (by omega))",
            children: []
          },
          {
            id: "n3",
            label: "q ∉ S",
            tactic: "exact q_not_in_S",
            level: 1,
            explanation: "만약 q ∈ S이면, q | ∏S이고 q | N이므로 q | 1이 되어 모순. 따라서 q ∉ S.",
            preGoal: "q ∣ N, q ∣ ∏S ⊢ q ∉ S",
            postGoal: "goals accomplished ✓",
            leanCode: "exact not_mem_of_dvd_prod_add_one hq hq_dvd",
            children: []
          }
        ]
      }
    },
    {
      id: "fundamental_theorem_arithmetic",
      name: "Fundamental Theorem of Arithmetic",
      nameKo: "산술의 기본 정리",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "Nat.factors_unique",
      description: "2 이상의 모든 자연수는 소수들의 곱으로 유일하게 표현된다.",
      statement: "∀ n : ℕ, 2 ≤ n → ∃! (l : List ℕ), l.Sorted (· ≤ ·) ∧ (∀ p ∈ l, p.Prime) ∧ l.prod = n",
      dependencies: ["prime_def", "bezout_theorem", "gcd_def"],
      proofTree: {
        id: "root",
        label: "Fundamental Theorem of Arithmetic",
        tactic: "theorem",
        level: 1,
        explanation: "존재성(existence)과 유일성(uniqueness) 두 부분으로 나누어 증명한다.",
        preGoal: "n : ℕ, hn : 2 ≤ n ⊢ ∃! l, Sorted l ∧ AllPrime l ∧ l.prod = n",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem Nat.factors_unique ...",
        children: [
          {
            id: "n1",
            label: "Existence: Induction on n",
            tactic: "induction n using Nat.strong_induction_on",
            level: 1,
            explanation: "강한 귀납법으로 n이 소수이거나 합성수인 두 경우를 분기하여 분해 존재를 보인다.",
            preGoal: "⊢ ∃ l, AllPrime l ∧ l.prod = n",
            postGoal: "existence ✓",
            leanCode: "induction n using Nat.strong_rec_on with | _ n ih => ...",
            children: [
              {
                id: "n1_1",
                label: "n is prime: base",
                tactic: "exact ⟨[n], ...⟩",
                level: 2,
                explanation: "n이 소수이면, l = [n]이 소인수분해가 된다.",
                preGoal: "hn : n.Prime ⊢ ∃ l, AllPrime l ∧ l.prod = n",
                postGoal: "goals accomplished ✓",
                leanCode: "exact ⟨[n], List.forall_singleton.mpr hn, List.prod_singleton⟩",
                children: []
              },
              {
                id: "n1_2",
                label: "n is composite: recurse",
                tactic: "obtain ⟨a, b, hn_eq, ha, hb⟩ := n.exists_prime_factor_split",
                level: 2,
                explanation: "n = a * b (1 < a, b < n)이면, 귀납 가설로 a, b 각각을 분해하고 합친다.",
                preGoal: "hn : ¬n.Prime ⊢ ∃ l, AllPrime l ∧ l.prod = n",
                postGoal: "goals accomplished ✓",
                leanCode: "exact ⟨la ++ lb, ..., (List.prod_append ..).trans ...⟩",
                children: []
              }
            ]
          },
          {
            id: "n2",
            label: "Uniqueness via prime divisibility",
            tactic: "exact unique_factorization",
            level: 1,
            explanation: "두 소인수분해가 같음은 소수 p | q1···qk이면 p = qi임을 반복 적용해 증명한다.",
            preGoal: "l1 l2 : prime lists, l1.prod = l2.prod ⊢ l1 = l2",
            postGoal: "goals accomplished ✓",
            leanCode: "exact Nat.factors_unique_of_prime_lists ...",
            children: []
          }
        ]
      }
    },
    {
      id: "quadratic_reciprocity",
      name: "Quadratic Reciprocity Law",
      nameKo: "이차상호법칙",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "ZMod.quadratic_reciprocity",
      description: "홀수 소수 p, q (p≠q)에 대해, 르장드르 기호의 관계: (p/q)(q/p) = (-1)^((p-1)/2 · (q-1)/2).",
      statement: "∀ p q : ℕ [hp : Fact p.Prime] [hq : Fact q.Prime], p ≠ 2 → q ≠ 2 → p ≠ q → legendreSym p q * legendreSym q p = (-1) ^ ((p/2) * (q/2))",
      dependencies: ["gauss_lemma", "quadratic_characters", "fermat_little", "zmod_prime_field"],
      proofTree: {
        id: "root",
        label: "Quadratic Reciprocity",
        tactic: "theorem",
        level: 1,
        explanation: "가우스의 보조정리(Gauss Lemma)를 이용해 이차상호법칙을 증명한다.",
        preGoal: "⊢ legendreSym p q * legendreSym q p = (-1)^((p-1)/2*(q-1)/2)",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem ZMod.quadratic_reciprocity ...",
        children: [
          {
            id: "n1",
            label: "Gauss's Lemma",
            tactic: "rw [legendreSym_eq_gauss]",
            level: 1,
            explanation: "가우스 보조정리: (a/p) = (-1)^|{i : 1≤i≤(p-1)/2, {ia/p} > 1/2}|",
            preGoal: "⊢ legendreSym p q = (-1) ^ gaussCount p q",
            postGoal: "legendreSym rewritten ✓",
            leanCode: "rw [legendreSym_eq_neg_one_pow_gaussCount p q]",
            children: []
          },
          {
            id: "n2",
            label: "Count lattice points",
            tactic: "simp [gaussCount_mul_comm]",
            level: 1,
            explanation: "p×q 격자에서 특정 영역의 점 개수를 세면, 두 가우스 지수의 합이 (p-1)/2·(q-1)/2임을 보인다.",
            preGoal: "⊢ gaussCount p q + gaussCount q p = (p/2) * (q/2)",
            postGoal: "goals accomplished ✓",
            leanCode: "exact gauss_count_sum_eq p q hp hq hpq",
            children: []
          }
        ]
      }
    },
    {
      id: "gcd_def",
      name: "GCD and Euclidean Algorithm",
      nameKo: "최대공약수와 유클리드 알고리즘",
      category: "Number Theory",
      categoryKo: "정수론",
      lean_name: "Nat.gcd",
      description: "두 자연수 a, b의 최대공약수(GCD)는 유클리드 알고리즘 gcd(a,b)=gcd(b, a mod b)로 귀납 정의된다.",
      statement: "Nat.gcd 0 b = b; Nat.gcd a b = Nat.gcd (b % a) a",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Euclidean Algorithm (GCD)",
        tactic: "def",
        level: 1,
        explanation: "gcd는 구조적 재귀(structural recursion)로 정의된다.",
        preGoal: "⊢ gcd a b terminates",
        postGoal: "goals accomplished ✓",
        leanCode: "def Nat.gcd : ℕ → ℕ → ℕ | 0, b => b | a+1, b => Nat.gcd (b % (a+1)) (a+1)",
        children: []
      }
    },
    {
      id: "topological_space_def",
      name: "Topological Space Definition",
      nameKo: "위상공간의 정의",
      category: "Topology",
      categoryKo: "위상수학",
      lean_name: "TopologicalSpace",
      description: "집합 X와 X의 부분집합들의 모임 T가 위상의 3가지 공리를 만족하는 구조.",
      statement: "TopologicalSpace (X : Type) (T : Set (Set X)) ↔ ∅ ∈ T ∧ X ∈ T ∧ (∀ s t ∈ T, s ∩ t ∈ T) ∧ (∀ S ⊆ T, ⋃S ∈ T)",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Topological Space Def",
        tactic: "def",
        level: 1,
        explanation: "공집합, 전체집합, 유한 교집합 및 가산/무한 합집합에 대해 닫혀 있는 구조적 정의입니다.",
        preGoal: "⊢ TopologicalSpace X",
        postGoal: "goals accomplished ✓",
        leanCode: "class TopologicalSpace (α : Type u) where\n  IsOpen : Set α → Prop\n  isOpen_univ : IsOpen univ\n  isOpen_inter : ∀ s t, IsOpen s → IsOpen t → IsOpen (s ∩ t)\n  isOpen_sUnion : ∀ s, (∀ t ∈ s, IsOpen t) → IsOpen (⋃₀ s)",
        children: []
      }
    },
    {
      id: "compact_space_def",
      name: "Compact Space Definition",
      nameKo: "콤팩트 공간의 정의",
      category: "Topology",
      categoryKo: "위상수학",
      lean_name: "IsCompact",
      description: "위상공간의 모든 열린 덮개가 유한 부분 덮개를 가질 때의 기하학적 유한성 조건.",
      statement: "IsCompact (s : Set X) ↔ ∀ (F : Set (Set X)), (∀ t ∈ F, IsOpen t) → s ⊆ ⋃F → ∃ (G ⊆ F) [Fintype G], s ⊆ ⋃G",
      dependencies: ["topological_space_def"],
      proofTree: {
        id: "root",
        label: "Compact Space Def",
        tactic: "def",
        level: 1,
        explanation: "임의의 열린 피복(Open Cover)으로부터 항상 유한한 부분 피복을 선택할 수 있는 성질입니다.",
        preGoal: "⊢ IsCompact s",
        postGoal: "goals accomplished ✓",
        leanCode: "def IsCompact (s : Set α) : Prop :=\n  ∀ {f : Filter α}, f.ne_bot → f ≤ principal s → ∃ x ∈ s, ClusterPt x f",
        children: []
      }
    },
    {
      id: "real_topology",
      name: "Topology of Real Numbers",
      nameKo: "실수의 위상적 성질",
      category: "Topology",
      categoryKo: "위상수학",
      lean_name: "Real.instTopologicalSpace",
      description: "실수 집합 ℝ의 표준 위상 공간 및 완비 순서 체 성질.",
      statement: "TopologicalSpace ℝ ∧ ConditionallyCompleteLinearOrder ℝ",
      dependencies: ["topological_space_def"],
      proofTree: {
        id: "root",
        label: "Real Number Topology",
        tactic: "instance",
        level: 1,
        explanation: "실수 ℝ에 열린 구간들을 기저(basis)로 하여 정의한 표준적인 위상 구조입니다.",
        preGoal: "⊢ TopologicalSpace ℝ",
        postGoal: "goals accomplished ✓",
        leanCode: "noncomputable instance : TopologicalSpace ℝ := MetricSpace.toTopologicalSpace",
        children: []
      }
    },
    {
      id: "heine_borel",
      name: "Heine-Borel Theorem",
      nameKo: "하이네-보렐 정리",
      category: "Topology",
      categoryKo: "위상수학",
      lean_name: "Metric.isCompact_iff_isClosed_isBounded",
      description: "유클리드 공간 R^n의 부분집합이 콤팩트한 것은 닫혀 있고 유계인 것과 동치이다.",
      statement: "∀ s : Set (EuclideanSpace ℝ n), IsCompact s ↔ IsClosed s ∧ IsBounded s",
      dependencies: ["compact_space_def", "real_topology"],
      proofTree: {
        id: "root",
        label: "Heine-Borel Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "R^n 공간 내의 부분집합 s에 대해 콤팩트성과 '닫힘 + 유계'의 동치성을 증명합니다.",
        preGoal: "⊢ IsCompact s ↔ IsClosed s ∧ IsBounded s",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem Metric.isCompact_iff_isClosed_isBounded {s : Set α} : IsCompact s ↔ IsClosed s ∧ IsBounded s ...",
        children: [
          {
            id: "n1",
            label: "Compact ➔ Closed/Bounded",
            tactic: "intro h; exact ⟨h.isClosed, h.isBounded⟩",
            level: 2,
            explanation: "콤팩트 집합은 항상 하우스도르프 공간에서 닫힌집합이며, 메트릭 공간에서 유계입니다.",
            preGoal: "h : IsCompact s ⊢ IsClosed s ∧ IsBounded s",
            postGoal: "Closed & Bounded ✓",
            leanCode: "exact ⟨h.isClosed, h.isBounded⟩",
            children: []
          },
          {
            id: "n2",
            label: "Closed/Bounded ➔ Compact",
            tactic: "apply isCompact_of_isClosed_isBounded",
            level: 2,
            explanation: "유계집합은 유한 폐구간들의 곱집합에 포함되므로, 폐구간의 콤팩트성 및 닫힌 부분집합의 성질을 이용해 증명합니다.",
            preGoal: "hc : IsClosed s, hb : IsBounded s ⊢ IsCompact s",
            postGoal: "goals accomplished ✓",
            leanCode: "exact isCompact_of_isClosed_isBounded hc hb",
            children: []
          }
        ]
      }
    },
    {
      id: "tychonoff_theorem",
      name: "Tychonoff's Theorem",
      nameKo: "티호노프 정리",
      category: "Topology",
      categoryKo: "위상수학",
      lean_name: "isCompact_pi_iff",
      description: "임의의 개수의 콤팩트 위상공간들의 곱공간(Product Space)은 콤팩트하다.",
      statement: "(∀ i : I, IsCompact (X i)) → IsCompact (∏ i : I, X i)",
      dependencies: ["compact_space_def"],
      proofTree: {
        id: "root",
        label: "Tychonoff's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "곱위상(Product topology) 하에서 콤팩트 공간들의 곱집합이 콤팩트함을 보입니다.",
        preGoal: "⊢ IsCompact (∏ i, X i)",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem isCompact_univ_pi {f : I → Type*} [∀ i, TopologicalSpace (f i)] {s : ∀ i, Set (f i)} (h : ∀ i, IsCompact (s i)) : IsCompact (pi univ s) ...",
        children: [
          {
            id: "n1",
            label: "Ultrafilter Convergence",
            tactic: "apply convergent_ultrafilter_on_product",
            level: 2,
            explanation: "곱집합 위에 정의된 임의의 울트라필터가 각 성분별 수렴성을 통해 곱공간에서도 수렴함을 보입니다.",
            preGoal: "⊢ ∀ (F : Ultrafilter (∏ i, X i)), Convergence F",
            postGoal: "goals accomplished ✓",
            leanCode: "exact convergent_of_ultrafilter_projection",
            children: []
          }
        ]
      }
    },
    {
      id: "limit_of_sequence",
      name: "Limit of Sequence",
      nameKo: "수열의 극한 정의",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "Filter.Tendsto",
      description: "수열 a_n이 실수 L로 수렴하는 것의 ε-N 극한 정의.",
      statement: "Limit (a : ℕ → ℝ) L ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε",
      dependencies: ["real_topology"],
      proofTree: {
        id: "root",
        label: "Limit of Sequence Def",
        tactic: "def",
        level: 1,
        explanation: "임의의 오차 범위 ε에 대해 특정 항(N) 이후의 모든 항이 L과 ε 이내로 근접하는 성질입니다.",
        preGoal: "⊢ Limit a L",
        postGoal: "goals accomplished ✓",
        leanCode: "def Limit (a : ℕ → ℝ) (L : ℝ) : Prop :=\n  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε",
        children: []
      }
    },
    {
      id: "continuous_function_def",
      name: "Continuous Function Definition",
      nameKo: "연속함수의 정의",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "ContinuousAt",
      description: "임의의 ε > 0에 대해 δ > 0가 존재하여 |x-c| < δ일 때 |f(x)-f(c)| < ε가 만족되는 국소적 연속성.",
      statement: "ContinuousAt f c ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, |x - c| < δ → |f x - f c| < ε",
      dependencies: ["limit_of_sequence"],
      proofTree: {
        id: "root",
        label: "Continuous Function Def",
        tactic: "def",
        level: 1,
        explanation: "정의역의 점 x가 c로 접근할 때 f(x)가 f(c)로 수렴(Tendsto)한다는 입실론-델타 정의입니다.",
        preGoal: "⊢ ContinuousAt f c",
        postGoal: "goals accomplished ✓",
        leanCode: "def ContinuousAt (f : α → β) (x : α) : Prop :=\n  Tendsto f (𝓝 x) (𝓝 (f x))",
        children: []
      }
    },
    {
      id: "derivative_def",
      name: "Derivative Definition",
      nameKo: "도함수의 정의",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "HasDerivAt",
      description: "함수 f의 점 c에서의 미분계수(순간변화율)의 극한 정의.",
      statement: "HasDerivAt f f' c ↔ Limit (λ h, (f (c + h) - f c) / h) f'",
      dependencies: ["limit_of_sequence", "continuous_function_def"],
      proofTree: {
        id: "root",
        label: "Derivative Definition",
        tactic: "def",
        level: 1,
        explanation: "평균변화율의 극한이 존재할 때의 순간변화율 정의입니다.",
        preGoal: "⊢ HasDerivAt f f' c",
        postGoal: "goals accomplished ✓",
        leanCode: "def HasDerivAt (f : ℝ → ℝ) (f' : ℝ) (x : ℝ) : Prop :=\n  HasFDerivAt f (smulRight (1 : ℝ →L[ℝ] ℝ) f') x",
        children: []
      }
    },
    {
      id: "extreme_value_theorem",
      name: "Extreme Value Theorem",
      nameKo: "최대최소 정리",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "IsCompact.exists_forall_ge_and_le",
      description: "콤팩트 위상공간에서 실수로 가는 연속함수는 항상 최댓값과 최솟값을 갖는다.",
      statement: "IsCompact s → ContinuousOn f s → ∃ x y ∈ s, ∀ z ∈ s, f x ≤ f z ∧ f z ≤ f y",
      dependencies: ["compact_space_def", "continuous_function_def"],
      proofTree: {
        id: "root",
        label: "Extreme Value Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "콤팩트성(Compactness)이 연속함수에 의해 보존된다는 성질을 이용해 상한과 하한의 존재를 결론짓습니다.",
        preGoal: "⊢ ∃ x y ∈ s, Max/Min f",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem IsCompact.exists_forall_ge_and_le {s : Set α} (hs : IsCompact s) (hf : ContinuousOn f s) : ∃ x y ∈ s, ...",
        children: [
          {
            id: "n1",
            label: "Image is Compact",
            tactic: "have hc := hs.image hf",
            level: 2,
            explanation: "연속함수 f에 대한 콤팩트 집합 s의 이미지 f(s) 역시 ℝ의 콤팩트 부분집합입니다.",
            preGoal: "⊢ IsCompact (f '' s)",
            postGoal: "f(s) is compact ✓",
            leanCode: "have hc : IsCompact (f '' s) := hs.image hf",
            children: []
          },
          {
            id: "n2",
            label: "Compact ℝ has Max/Min",
            tactic: "exact hc.exists_min_max",
            level: 2,
            explanation: "실수의 닫히고 유계인 비공집합은 반드시 최대원소와 최소원소를 갖습니다(완비성).",
            preGoal: "hc : IsCompact (f '' s) ⊢ ∃ x y ∈ s, f x = inf, f y = sup",
            postGoal: "goals accomplished ✓",
            leanCode: "exact hc.exists_min_max",
            children: []
          }
        ]
      }
    },
    {
      id: "intermediate_value",
      name: "Intermediate Value Theorem",
      nameKo: "사잇값 정리",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "intermediate_value_theorem",
      description: "폐구간에서 연속인 함수 f에 대해 f(a)와 f(b) 사이의 값 u를 만족하는 f(c)=u가 존재한다.",
      statement: "ContinuousOn f (Icc a b) → u ∈ Ioo (f a) (f b) → ∃ c ∈ Icc a b, f c = u",
      dependencies: ["continuous_function_def", "real_topology"],
      proofTree: {
        id: "root",
        label: "Intermediate Value Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "연속성과 실수의 완비성(Supremum property) 혹은 연결성(Connectedness)을 이용해 존재를 유도합니다.",
        preGoal: "⊢ ∃ c ∈ [a,b], f c = u",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem intermediate_value_constant {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hy : u ∈ Ioo (f a) (f b)) : ∃ c ∈ Icc a b, f c = u ...",
        children: [
          {
            id: "n1",
            label: "Connectedness of Icc",
            tactic: "have hconn : IsConnected (Icc a b)",
            level: 2,
            explanation: "실수의 폐구간 [a, b]는 연결 집합(Connected set)입니다.",
            preGoal: "⊢ IsConnected (Icc a b)",
            postGoal: "[a,b] is connected ✓",
            leanCode: "have hconn : IsConnected (Icc a b) := isConnected_Icc",
            children: []
          },
          {
            id: "n2",
            label: "Image is Connected",
            tactic: "have hfconn := hconn.image hf",
            level: 2,
            explanation: "연속함수에 대한 연결 집합의 상은 연결 집합이며, ℝ에서 연결 집합은 구간(Interval)입니다.",
            preGoal: "⊢ IsConnected (f '' (Icc a b))",
            postGoal: "goals accomplished ✓",
            leanCode: "exact isConnected_iff_exist_intermediate.mp hfconn",
            children: []
          }
        ]
      }
    },
    {
      id: "rolles_theorem",
      name: "Rolle's Theorem",
      nameKo: "롤의 정리",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "exists_deriv_eq_zero",
      description: "양 끝점의 함수값이 같은 미분가능한 함수는 도함수가 0이 되는 점을 가진다.",
      statement: "ContinuousOn f (Icc a b) → DifferentiableOn f (Ioo a b) → f a = f b → ∃ c ∈ Ioo a b, HasDerivAt f 0 c",
      dependencies: ["derivative_def", "extreme_value_theorem"],
      proofTree: {
        id: "root",
        label: "Rolle's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "최대최소 정리에 의해 극점이 존재하며, 극점에서의 미분계수가 0이 됨을 보입니다.",
        preGoal: "⊢ ∃ c ∈ (a,b), f' c = 0",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem exists_deriv_eq_zero {f : ℝ → ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn f (Ioo a b)) (heq : f a = f b) : ∃ c ∈ Ioo a b, HasDerivAt f 0 c ...",
        children: [
          {
            id: "n1",
            label: "Extreme Point in (a, b)",
            tactic: "obtain ⟨c, hc⟩ := exists_extreme_interior",
            level: 2,
            explanation: "f가 상수함수이면 임의의 점에서 도함수가 0이고, 비상수함수이면 최대최소 정리에 의해 (a, b) 내부에 극값 c가 존재합니다.",
            preGoal: "⊢ ∃ c ∈ Ioo a b, IsExtremum f c",
            postGoal: "c found ✓",
            leanCode: "obtain ⟨c, hc_mem, hc_ext⟩ := exists_local_extr_of_bounds_equal ...",
            children: []
          },
          {
            id: "n2",
            label: "Extremum Derivative is 0",
            tactic: "exact hc_ext.deriv_eq_zero",
            level: 2,
            explanation: "내부의 극대점 혹은 극소점 c에서 미분가능할 때, 페르마의 정리(Fermat's theorem)에 의해 미분계수는 0이 됩니다.",
            preGoal: "c ∈ Ioo a b, IsExtremum f c ⊢ HasDerivAt f 0 c",
            postGoal: "goals accomplished ✓",
            leanCode: "exact HasDerivAt.eq_zero_of_isLocalExtremum hc_ext (hdiff c hc_mem)",
            children: []
          }
        ]
      }
    },
    {
      id: "mean_value_theorem",
      name: "Mean Value Theorem",
      nameKo: "평균값 정리",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "exists_deriv_eq_slope",
      description: "미분가능한 함수는 두 끝점 사이의 평균변화율과 접선의 기울기가 같은 순간이 존재한다.",
      statement: "ContinuousOn f (Icc a b) → DifferentiableOn f (Ioo a b) → ∃ c ∈ Ioo a b, HasDerivAt f ((f b - f a)/(b - a)) c",
      dependencies: ["rolles_theorem"],
      proofTree: {
        id: "root",
        label: "Mean Value Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "보조함수를 구축하여 롤의 정리로 환원시켜 증명합니다.",
        preGoal: "⊢ ∃ c, f' c = (f b - f a)/(b - a)",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem image_deriv_eq_slope {f : ℝ → ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn f (Ioo a b)) : ∃ c ∈ Ioo a b, HasDerivAt f ((f b - f a)/(b - a)) c ...",
        children: [
          {
            id: "n1",
            label: "Construct auxiliary g",
            tactic: "let g := λ x, f x - ((f b - f a)/(b - a)) * x",
            level: 2,
            explanation: "함수 f와 끝점을 잇는 직선의 차를 나타내는 함수 g(x)를 정의합니다. g(a) = g(b)를 만족하게 설계합니다.",
            preGoal: "⊢ ∃ g, g a = g b ∧ g' c = 0 ↔ f' c = slope",
            postGoal: "g defined ✓",
            leanCode: "let g := λ x, f x - (x - a) * ((f b - f a) / (b - a))",
            children: []
          },
          {
            id: "n2",
            label: "Apply Rolle to g",
            tactic: "exact rolles_theorem g",
            level: 2,
            explanation: "g(a) = f(a) 이고 g(b) = f(a) 로 두 값이 같으므로 g에 롤의 정리를 적용하여 g'(c)=0인 c를 찾습니다.",
            preGoal: "⊢ ∃ c ∈ Ioo a b, g' c = 0",
            postGoal: "goals accomplished ✓",
            leanCode: "exact exists_deriv_eq_zero hab (hcont.sub ...) (hdiff.sub ...) (by ring)",
            children: []
          }
        ]
      }
    },
    {
      id: "taylor_theorem",
      name: "Taylor's Theorem",
      nameKo: "테일러 정리",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "taylor_theorem",
      description: "함수를 특정 점 주변에서 다항식과 나머지 항의 합으로 고차 근사한다.",
      statement: "f x = (∑ k < n, (deriv^[k] f c / k!) * (x-c)^k) + R n x",
      dependencies: ["derivative_def"],
      proofTree: {
        id: "root",
        label: "Taylor's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "n번 미분 가능한 함수 f에 대해 미적분학의 정리와 수학적 귀납법을 적용해 테일러 전개식을 유도합니다.",
        preGoal: "⊢ f x = TaylorPoly c x + R n x",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem taylor_mean_value {f : ℝ → ℝ} {n : ℕ} (h : DifferentiableOn f (Icc c x)) : ∃ ξ ∈ Ioo c x, ...",
        children: [
          {
            id: "n1",
            label: "Inductive Derivation",
            tactic: "induction n",
            level: 2,
            explanation: "n = 1 일 때 평균값 정리로 시작해, 부분적분을 통해 고차 항을 귀납적으로 유도합니다.",
            preGoal: "⊢ n차 테일러 공식 성립",
            postGoal: "goals accomplished ✓",
            leanCode: "induction n with | zero => ... | succ n ih => ...",
            children: []
          }
        ]
      }
    },
    {
      id: "cauchy_schwarz",
      name: "Cauchy-Schwarz Inequality",
      nameKo: "코시-슈바르츠 부등식",
      category: "Analysis",
      categoryKo: "해석학",
      lean_name: "inner_le_norm",
      description: "내적 공간에서 두 벡터의 내적의 크기는 각 벡터의 크기(노름)의 곱보다 작거나 같다.",
      statement: "|inner x y| ≤ ‖x‖ * ‖y‖",
      dependencies: ["vector_space_def"],
      proofTree: {
        id: "root",
        label: "Cauchy-Schwarz",
        tactic: "theorem",
        level: 1,
        explanation: "내적의 양의 반정치성 ‖x - t y‖² ≥ 0 성질을 만족하는 실수 이차함수를 구성하여 판별식을 사용해 증명합니다.",
        preGoal: "⊢ |inner x y| ≤ ‖x‖ * ‖y‖",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem abs_inner_le_norm (x y : E) : |inner x y| ≤ ‖x‖ * ‖y‖ ...",
        children: [
          {
            id: "n1",
            label: "Quadratic Equation Form",
            tactic: "have hq : ∀ t : ℝ, 0 ≤ ‖x - t • y‖^2",
            level: 2,
            explanation: "모든 실수 t에 대해 ‖x - t•y‖² = ‖x‖² - 2t⟨x, y⟩ + t²‖y‖² ≥ 0 이 성립합니다.",
            preGoal: "⊢ ∀ t, t^2 ‖y‖^2 - 2t ⟨x,y⟩ + ‖x‖^2 ≥ 0",
            postGoal: "Quadratic inequality established ✓",
            leanCode: "have hq : ∀ t, 0 ≤ ‖x‖^2 - 2*t*inner x y + t^2 * ‖y‖^2",
            children: []
          },
          {
            id: "n2",
            label: "Discriminant non-positive",
            tactic: "exact discriminant_le_zero hq",
            level: 2,
            explanation: "실수 계수 이차함수가 항상 0 이상이므로, 판별식 D/4 = ⟨x,y⟩² - ‖x‖²‖y‖² ≤ 0 입니다.",
            preGoal: "⊢ ⟨x,y⟩^2 ≤ ‖x‖^2 * ‖y‖^2",
            postGoal: "goals accomplished ✓",
            leanCode: "exact Real.sqrt_le_iff.mp (discriminant_nonpos hq)",
            children: []
          }
        ]
      }
    },
    {
      id: "sigma_algebra_def",
      name: "Sigma Algebra Definition",
      nameKo: "시그마 대수의 정의",
      category: "Measure Theory",
      categoryKo: "측도론",
      lean_name: "MeasurableSpace",
      description: "공집합을 포함하고 여집합 및 가산 합집합(countable union) 연산에 대해 닫혀 있는 부분집합들의 대수 구조.",
      statement: "MeasurableSpace (X : Type) (Σ : Set (Set X)) ↔ ∅ ∈ Σ ∧ (∀ s ∈ Σ, sᶜ ∈ Σ) ∧ (∀ s : ℕ → Set X, (∀ i, s i ∈ Σ) → ⋃ s i ∈ Σ)",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Sigma Algebra Def",
        tactic: "def",
        level: 1,
        explanation: "가산 연산이 필요한 적분과 측도 이론의 근간이 되는 가측 공간(Measurable Space)의 정의입니다.",
        preGoal: "⊢ MeasurableSpace X",
        postGoal: "goals accomplished ✓",
        leanCode: "class MeasurableSpace (α : Type u) where\n  MeasurableSet : Set α → Prop\n  measurableSet_empty : MeasurableSet ∅\n  measurableSet_compl : ∀ s, MeasurableSet s → MeasurableSet sᶜ\n  measurableSet_iUnion : ∀ s : ℕ → Set α, (∀ i, MeasurableSet (s i)) → MeasurableSet (⋃ i, s i)",
        children: []
      }
    },
    {
      id: "measure_def",
      name: "Measure Definition",
      nameKo: "측도의 정의",
      category: "Measure Theory",
      categoryKo: "측도론",
      lean_name: "MeasureTheory.Measure",
      description: "시그마 대수 위에 정의되어 공집합의 크기는 0이고 가산 가법성(countable additivity)을 갖는 비음수 함수.",
      statement: "IsMeasure (μ : Set X → ℝ≥0∞) ↔ μ ∅ = 0 ∧ ∀ s : ℕ → Set X, Pairwise Disjoint s → μ (⋃ s i) = ∑' μ (s i)",
      dependencies: ["sigma_algebra_def"],
      proofTree: {
        id: "root",
        label: "Measure Definition",
        tactic: "def",
        level: 1,
        explanation: "가산개의 서로소인 가측집합의 합집합의 측도가 각각의 측도의 무한급수와 같다는 정의입니다.",
        preGoal: "⊢ IsMeasure μ",
        postGoal: "goals accomplished ✓",
        leanCode: "structure Measure (α : Type u) [MeasurableSpace α] where\n  toOuterMeasure : OuterMeasure α\n  m_closed : ∀ s, MeasurableSet s → toOuterMeasure.caratheodory s",
        children: []
      }
    },
    {
      id: "lebesgue_monotone_convergence",
      name: "Lebesgue Monotone Convergence",
      nameKo: "르베그 단조수렴정리",
      category: "Measure Theory",
      categoryKo: "측도론",
      lean_name: "lintegral_supr_directed",
      description: "음이 아닌 가측함수열이 단조증가하며 수렴하면, 극한함수의 르베그 적분은 각 적분의 극한과 같다.",
      statement: "Monotone f ∧ (∀ n, Measurable (f n)) → ∫⁻ (lim f n) ∂μ = lim (∫⁻ f n ∂μ)",
      dependencies: ["measure_def"],
      proofTree: {
        id: "root",
        label: "Monotone Convergence",
        tactic: "theorem",
        level: 1,
        explanation: "함수가 수렴하는 극한과 르베그 적분의 교환 법칙을 단조증가 함수열 조건에서 증명합니다.",
        preGoal: "⊢ ∫⁻ (supr f) ∂μ = supr (∫⁻ f ∂μ)",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem lintegral_supr_directed {f : ι → α → ℝ≥0∞} (h : Directed (≤) f) : ∫⁻ x, (⨆ i, f i x) ∂μ = ⨆ i, ∫⁻ x, f i x ∂μ ...",
        children: [
          {
            id: "n1",
            label: "Fatou's Lemma application",
            tactic: "exact fatou_lemma",
            level: 2,
            explanation: "파투의 보조정리(∫⁻ liminf f dμ ≤ liminf ∫⁻ f dμ)를 활용하여 한쪽 방향의 부등식을 성립시킵니다.",
            preGoal: "⊢ ∫⁻ (liminf f) ∂μ ≤ liminf (∫⁻ f ∂μ)",
            postGoal: "Inequality 1 established ✓",
            leanCode: "exact lintegral_liminf_le f",
            children: []
          },
          {
            id: "n2",
            label: "Monotonicity Inequality",
            tactic: "exact lintegral_mono",
            level: 2,
            explanation: "f_n ≤ f 임이 보장되므로, 적분의 단조성에 의해 반대쪽 부등식 supr ∫⁻ f_n dμ ≤ ∫⁻ lim f_n dμ 가 성립하여 상등이 유도됩니다.",
            preGoal: "⊢ supr (∫⁻ f n ∂μ) ≤ ∫⁻ (supr f) ∂μ",
            postGoal: "goals accomplished ✓",
            leanCode: "exact supr_lintegral_le_lintegral_supr",
            children: []
          }
        ]
      }
    },
    {
      id: "category_def",
      name: "Category Definition",
      nameKo: "범주의 정의",
      category: "Category Theory",
      categoryKo: "범주론",
      lean_name: "Category",
      description: "대상(Objects)들과 이들 간의 사상(Morphisms)들, 결합법칙 및 항등원 법칙을 만족하는 합성 연산의 구조.",
      statement: "Category C ↔ Mor C ∧ Identity ∧ Associativity",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Category Definition",
        tactic: "def",
        level: 1,
        explanation: "수학적 대상을 관계 중심으로 모델링하는 가장 핵심적인 대수적 정의 구조입니다.",
        preGoal: "⊢ Category C",
        postGoal: "goals accomplished ✓",
        leanCode: "class Category (obj : Type u) where\n  Hom : obj → obj → Type v\n  id : ∀ X, Hom X X\n  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z\n  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f\n  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f\n  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z), comp (comp f g) h = comp f (comp g h)",
        children: []
      }
    },
    {
      id: "functor_def",
      name: "Functor Definition",
      nameKo: "함자의 정의",
      category: "Category Theory",
      categoryKo: "범주론",
      lean_name: "Functor",
      description: "두 범주 사이에서 대상과 사상을 매핑하며, 사상의 합성 및 항등사상을 보존하는 구조.",
      statement: "Functor C D ↔ F_obj (C ➔ D) ∧ F_map (Mor C ➔ Mor D) ∧ Preserves id & ∘",
      dependencies: ["category_def"],
      proofTree: {
        id: "root",
        label: "Functor Definition",
        tactic: "def",
        level: 1,
        explanation: "범주와 범주 사이를 연결해 주는 호모몰피즘(동형/준동형) 사상 구조의 정의입니다.",
        preGoal: "⊢ Functor C D",
        postGoal: "goals accomplished ✓",
        leanCode: "structure Functor (C : Type u₁) [Category C] (D : Type u₂) [Category D] where\n  obj : C → D\n  map : ∀ {X Y}, (X ⟶ Y) → (obj X ⟶ obj Y)\n  map_id : ∀ X, map (𝟙 X) = 𝟙 (obj X)\n  map_comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map f ≫ map g",
        children: []
      }
    },
    {
      id: "yoneda_lemma",
      name: "Yoneda Lemma",
      nameKo: "요네다 보조정리",
      category: "Category Theory",
      categoryKo: "범주론",
      lean_name: "CategoryTheory.yoneda",
      description: "임의의 함자 F와 표현가능 함자(Representable Functor) 사이의 자연 변환(Natural Transformation)들의 모임은 F(A)와 일대일 대응한다.",
      statement: "NatTrans (yoneda.obj A) F ≃ F.obj A",
      dependencies: ["functor_def", "yoneda_isomorphism_mapping", "yoneda_naturality_verification"],
      proofTree: {
        id: "root",
        label: "Yoneda Lemma",
        tactic: "theorem",
        level: 1,
        explanation: "요네다 엠베딩(Yoneda Embedding)을 통해 대상 A의 성질이 Hom 함자들의 관계만으로 완전히 기술됨을 증명합니다.",
        preGoal: "⊢ (yoneda.obj A ⟶ F) ≃ F.obj A",
        postGoal: "goals accomplished ✓",
        leanCode: "def yonedaEquiv (A : C) (F : Cᵒᵖ ⟶ Type v) : (yoneda.obj A ⟶ F) ≃ F.obj A where\n  toFun η := η.app A (𝟙 A)\n  invFun u := { app := λ X f => F.map f.op u } ...",
        children: [
          {
            id: "n1",
            label: "Isomorphism mapping",
            tactic: "refine Equivalent.make ?_ ?_",
            level: 2,
            explanation: "자연변환 η를 받아 η_A(id_A) 로 보내는 사상과 그 역사상(x ↦ [f ↦ F(f)(x)])을 각각 구축합니다.",
            preGoal: "⊢ Bijective (λ η, η.app A id_A)",
            postGoal: "Mappings defined ✓",
            leanCode: "refine Equivalent.make (λ η => η.app A (𝟙 A)) (λ u => { app := λ X f => F.map f.op u })",
            children: []
          },
          {
            id: "n2",
            label: "Naturality Verification",
            tactic: "intro η; ext; exact η.naturality",
            level: 2,
            explanation: "자연변환의 교환조건 다이어그램이 가환함을 이용하여 위 매핑이 동형사상(Isomorphism)임을 확인합니다.",
            preGoal: "⊢ naturality condition holds",
            postGoal: "goals accomplished ✓",
            leanCode: "by { ext, dsimp, simp [← η.naturality] }",
            children: []
          }
        ]
      }
    },
    {
      id: "yoneda_isomorphism_mapping",
      name: "Isomorphism Mapping",
      nameKo: "동형사상 매핑",
      category: "Category Theory",
      categoryKo: "범주론",
      lean_name: "CategoryTheory.yoneda_isomorphism",
      description: "Yoneda Lemma proof에서 사용되는 동형사상 매핑을 정의합니다.",
      statement: "(η : yoneda.obj A ⟶ F) ↔ F.obj A",
      dependencies: ["yoneda_lemma"],
      proofTree: {
        id: "root",
        label: "Isomorphism Mapping",
        tactic: "def",
        level: 1,
        explanation: "자연변환 η를 받아 η_A(id_A) 로 보내는 사상과 그 역상을 구성합니다.",
        preGoal: "⊢ Bijective (λ η, η.app A (𝟙 A))",
        postGoal: "Mappings defined ✓",
        leanCode: "def isoMap (η : yoneda.obj A ⟶ F) : F.obj A := η.app A (𝟙 A)",
        children: []
      }
    },
    {
      id: "yoneda_naturality_verification",
      name: "Naturality Verification",
      nameKo: "자연성 검증",
      category: "Category Theory",
      categoryKo: "범주론",
      lean_name: "CategoryTheory.yoneda_naturality",
      description: "Yoneda Lemma 증명에 사용되는 자연성 조건을 검증합니다.",
      statement: "∀ η, η.naturality",
      dependencies: ["yoneda_isomorphism_mapping"],
      proofTree: {
        id: "root",
        label: "Naturality Verification",
        tactic: "by",
        level: 1,
        explanation: "자연변환 η의 교환조건을 확인합니다.",
        preGoal: "⊢ naturality condition holds",
        postGoal: "goals accomplished ✓",
        leanCode: "by { intro η, ext, exact η.naturality }",
        children: []
      }
    },
    {
      id: "adjoint_functors",
      name: "Adjoint Functors",
      nameKo: "수반 함자",
      category: "Category Theory",
      categoryKo: "범주론",
      lean_name: "CategoryTheory.Adjunction",
      description: "두 함자 F, G 사이에서 가환하고 자연스러운 동형사상 Hom_D(F X, Y) ≅ Hom_C(X, G Y)의 구조.",
      statement: "Mor D (F X) Y ≃ Mor C X (G Y)",
      dependencies: ["functor_def"],
      proofTree: {
        id: "root",
        label: "Adjoint Functors",
        tactic: "def",
        level: 1,
        explanation: "최적화 문제 및 자유 대상(Free object) 구성을 범주론적으로 정의하는 수반 관계의 정의입니다.",
        preGoal: "⊢ Adjunction F G",
        postGoal: "goals accomplished ✓",
        leanCode: "structure Adjunction (F : C ⟶ D) (G : D ⟶ C) where\n  homEquiv : ∀ X Y, (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y)\n  homEquiv_naturality_left : ∀ {X' X Y} (f : X' ⟶ X) (g : F.obj X ⟶ Y), homEquiv X' Y (F.map f ≫ g) = f ≫ homEquiv X Y g",
        children: []
      }
    },
    {
      id: "cantor_theorem",
      name: "Cantor's Theorem",
      nameKo: "칸토어 정리",
      category: "Set Theory & Logic",
      categoryKo: "집합론 및 논리학",
      lean_name: "cantor_cardinality",
      description: "임의의 집합 A의 멱집합의 농도(크기)는 본래 집합의 농도보다 항상 엄격하게 크다.",
      statement: "Card A < Card (PowerSet A)",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Cantor's Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "대각선 논법(Diagonal argument)을 이용하여 임의의 전사함수(Surjective function)의 존재성에 모순을 이끌어 냅니다.",
        preGoal: "⊢ ∀ f : A → Set A, ¬Surjective f",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem cantor (f : α → Set α) : ¬Surjective f ...",
        children: [
          {
            id: "n1",
            label: "Construct Diagonal Set B",
            tactic: "let B := {x : α | x ∉ f x}",
            level: 2,
            explanation: "자기 자신을 원소로 갖지 않는 원소들의 집합 B = {x ∈ A | x ∉ f(x)}를 구성합니다.",
            preGoal: "⊢ ∃ B : Set A, ∀ x, f x ≠ B",
            postGoal: "Diagonal set defined ✓",
            leanCode: "let B := {x | x ∉ f x}",
            children: []
          },
          {
            id: "n2",
            label: "Diagonal Contradiction",
            tactic: "by_contra h; obtain ⟨a, ha⟩ := h B",
            level: 2,
            explanation: "f(a) = B 가 되는 원소 a가 존재한다고 가정하면, a ∈ B ↔ a ∉ f(a) = B 가 되어 논리적 모순이 발생합니다.",
            preGoal: "f a = B ⊢ False",
            postGoal: "goals accomplished ✓",
            leanCode: "have : a ∈ B ↔ a ∉ B := by { dsimp [B], rw [ha] }; exact iff_not_self.mp this",
            children: []
          }
        ]
      }
    },
    {
      id: "zorns_lemma",
      name: "Zorn's Lemma",
      nameKo: "조른의 보조정리",
      category: "Set Theory & Logic",
      categoryKo: "집합론 및 논리학",
      lean_name: "zorn",
      description: "모든 사슬(Chain)이 상계(Upper bound)를 갖는 부분순서집합은 극대원소를 갖는다.",
      statement: "(∀ chain ∈ P, ∃ ub, chain ≤ ub) → ∃ max ∈ P, ∀ x ∈ P, max ≤ x → x = max",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Zorn's Lemma",
        tactic: "theorem",
        level: 1,
        explanation: "선택 공리(Axiom of Choice) 및 초한귀납법(Transfinite induction)을 이용해 부분순서집합 내의 극대원소 존재를 보입니다.",
        preGoal: "⊢ ∃ max ∈ P, IsMaximal max",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem zorn_partialOrder {α : Type*} [PartialOrder α] (h : ∀ c : Set α, IsChain c → ∃ ub, ∀ x ∈ c, x ≤ ub) : ∃ m : α, ∀ x, m ≤ x → x = m ...",
        children: [
          {
            id: "n1",
            label: "Equivalent to AC",
            tactic: "exact axiom_of_choice",
            level: 2,
            explanation: "선택공리를 바탕으로 각 사슬에 극대 방향의 다음 원소를 지정하는 선택 함수를 구축하여 초한 한계까지 사슬을 누적시킵니다.",
            preGoal: "AC ⊢ Zorn's Lemma",
            postGoal: "goals accomplished ✓",
            leanCode: "exact zorn_partialOrder_of_choice",
            children: []
          }
        ]
      }
    },
    {
      id: "godel_incompleteness",
      name: "Gödel's Incompleteness",
      nameKo: "괴델의 불완전성 정리",
      category: "Set Theory & Logic",
      categoryKo: "집합론 및 논리학",
      lean_name: "FirstIncompleteness",
      description: "기본적인 산술 연산을 포함하는 모순 없는 형식 체계에는 참이지만 증명할 수 없는 명제가 존재한다.",
      statement: "Consistent T ∧ RepresentsArithmetic T → ∃ G, T ⊬ G ∧ T ⊬ ¬G",
      dependencies: ["cantor_theorem"],
      proofTree: {
        id: "root",
        label: "Gödel's Incompleteness",
        tactic: "theorem",
        level: 1,
        explanation: "수학적 언어를 수로 매핑하는 괴델 수(Gödel numbering)와 대각선화 기법을 이용해 증명합니다.",
        preGoal: "⊢ ∃ G, T ⊬ G ∧ T ⊬ ¬G",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem first_incompleteness {T : Theory} (h1 : Consistent T) (h2 : Computable T) : ∃ G : Sentence, ¬(T ⊢ G) ∧ ¬(T ⊢ ~G) ...",
        children: [
          {
            id: "n1",
            label: "Gödel Numbering",
            tactic: "def godel_number : Sentence ➔ ℕ",
            level: 2,
            explanation: "형식적 문장들을 자연수로 일대일 코딩하여, '증명 가능성'이라는 메타 수학적 관계를 산술 공식으로 만듭니다.",
            preGoal: "⊢ ∃ coding : Sentence → ℕ, Injective coding",
            postGoal: "Coding defined ✓",
            leanCode: "def g_num : Sentence → ℕ := ...",
            children: []
          },
          {
            id: "n2",
            label: "Diagonalization / Self-Ref",
            tactic: "let G := self_referential_sentence",
            level: 2,
            explanation: "'이 문장은 T에서 증명 불가능하다'는 주장을 스스로 담고 있는 대각선 문장 G를 구성하여 모순을 발생시킵니다.",
            preGoal: "⊢ G ↔ T ⊬ G",
            postGoal: "goals accomplished ✓",
            leanCode: "obtain ⟨G, hG⟩ := diagonal_lemma (not_provable_formula T)",
            children: []
          }
        ]
      }
    },
    {
      id: "vector_space_def",
      name: "Vector Space Definition",
      nameKo: "벡터 공간의 정의",
      category: "Linear Algebra",
      categoryKo: "선형대수학",
      lean_name: "Module",
      description: "체 F 상에서 스칼라 곱(Scalar multiplication) 및 분배법칙을 만족하고 덧셈에 대해 아벨 군인 대수적 공간.",
      statement: "VectorSpace V F ↔ AddCommGroup V ∧ Module F V",
      dependencies: [],
      proofTree: {
        id: "root",
        label: "Vector Space Def",
        tactic: "def",
        level: 1,
        explanation: "선형 결합과 기저, 차원의 연구 기반이 되는 현대 선형대수학의 정의입니다.",
        preGoal: "⊢ VectorSpace V F",
        postGoal: "goals accomplished ✓",
        leanCode: "class Module (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] extends ...",
        children: []
      }
    },
    {
      id: "rank_nullity_theorem",
      name: "Rank-Nullity Theorem",
      nameKo: "차원 정리 / Rank-Nullity 정리",
      category: "Linear Algebra",
      categoryKo: "선형대수학",
      lean_name: "LinearMap.rank_plus_nullity",
      description: "유한 차원 벡터 공간 사이의 선형사상에서 치역의 차원(Rank)과 핵의 차원(Nullity)의 합은 원래 공간의 차원과 같다.",
      statement: "dim (Range f) + dim (Ker f) = dim V",
      dependencies: ["vector_space_def"],
      proofTree: {
        id: "root",
        label: "Rank-Nullity Theorem",
        tactic: "theorem",
        level: 1,
        explanation: "핵(Kernel)의 기저(Basis)를 전체 공간 V로 확장(Basis extension)하여 치역의 기저와의 1:1 관계를 통해 증명합니다.",
        preGoal: "⊢ rank f + nullity f = dim V",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem rank_plus_nullity (f : V →ₗ[F] W) : rank f + nullity f = dim V ...",
        children: [
          {
            id: "n1",
            label: "Basis Extension of Ker",
            tactic: "obtain ⟨B_ker, B_V, h_ext⟩ := extend_basis (basis Ker)",
            level: 2,
            explanation: "Kernel의 기저 {v₁,...,v_k}를 전체공간 V의 기저 {v₁,...,v_k, u₁,...,u_r}로 연장합니다.",
            preGoal: "⊢ ∃ basis of V extending basis of Ker",
            postGoal: "Basis extended ✓",
            leanCode: "let B_V := Ker.basis.extend_to_V",
            children: []
          },
          {
            id: "n2",
            label: "Range basis mapping",
            tactic: "exact basis_range_isomorphic",
            level: 2,
            explanation: "확장된 나머지 기저 벡터들의 선형사상 이미지 {f(u₁),...,f(u_r)}가 치역 Range f의 기저를 이룸을 보임으로써 r + k = n을 증명합니다.",
            preGoal: "⊢ LinearIndependent {f(u_i)} ∧ Span {f(u_i)} = Range f",
            postGoal: "goals accomplished ✓",
            leanCode: "exact range_basis_of_extended_V_basis",
            children: []
          }
        ]
      }
    },
    {
      id: "cayley_hamilton",
      name: "Cayley-Hamilton Theorem",
      nameKo: "케일리-해밀턴 정리",
      category: "Linear Algebra",
      categoryKo: "선형대수학",
      lean_name: "LinearMap.charpoly_self",
      description: "모든 유한 차원 선형 변환은 자신의 특성다항식(Characteristic polynomial)의 근이다.",
      statement: "charpoly T T = 0",
      dependencies: ["vector_space_def"],
      proofTree: {
        id: "root",
        label: "Cayley-Hamilton",
        tactic: "theorem",
        level: 1,
        explanation: "변환 T와 수반 행렬(Adjugate matrix) 행렬식을 사용하여 p(T) = 0 임을 대수적으로 증명합니다.",
        preGoal: "⊢ charpoly T T = 0",
        postGoal: "goals accomplished ✓",
        leanCode: "theorem charpoly_self (T : Endomorphism V) : eval T (charpoly T) = 0 ...",
        children: [
          {
            id: "n1",
            label: "Adjugate identity",
            tactic: "have h_adj := adjugate_property (T - tI)",
            level: 2,
            explanation: "T - tI와 수반행렬 adj(T - tI)의 곱이 행렬식 charpoly(t) * I 가 됨을 이용합니다.",
            preGoal: "⊢ (T - tI) * adj(T - tI) = det(T - tI) * I",
            postGoal: "Adjugate identity established ✓",
            leanCode: "have h_adj := matrix_adjugate_mul_eq",
            children: []
          },
          {
            id: "n2",
            label: "Substitution of T",
            tactic: "exact eval_adjugate_sub_self h_adj",
            level: 2,
            explanation: "다항식 환에 T를 대입(Evaluation)하면 좌변이 (T - T) * adj = 0 이 되어 우변인 p(T) = 0 이 유도됩니다.",
            preGoal: "⊢ eval T (charpoly T) = 0",
            postGoal: "goals accomplished ✓",
            leanCode: "exact eval_matrix_substitution",
            children: []
          }
        ]
      }
    }
  ],

  // Dependency graph edges: {source: depends on target}
  edges: [
    { source: "fermat_little", target: "lagrange_theorem" },
    { source: "fermat_little", target: "group_order_divides" },
    { source: "fermat_little", target: "zmod_prime_field" },
    { source: "fermat_little", target: "fintype_card" },
    { source: "lagrange_theorem", target: "fintype_card" },
    { source: "eulers_theorem", target: "lagrange_theorem" },
    { source: "eulers_theorem", target: "fintype_card" },
    { source: "group_order_divides", target: "lagrange_theorem" },
    { source: "chinese_remainder", target: "fintype_card" },
    { source: "chinese_remainder", target: "bezout_theorem" },
    { source: "chinese_remainder", target: "gcd_def" },
    { source: "cauchy_theorem", target: "lagrange_theorem" },
    { source: "cauchy_theorem", target: "sylow_theorem" },
    { source: "cauchy_theorem", target: "prime_def" },
    { source: "sylow_theorem", target: "lagrange_theorem" },
    { source: "sylow_theorem", target: "prime_def" },
    { source: "bezout_theorem", target: "gcd_def" },
    { source: "infinitely_many_primes", target: "prime_def" },
    { source: "infinitely_many_primes", target: "fundamental_theorem_arithmetic" },
    { source: "fundamental_theorem_arithmetic", target: "prime_def" },
    { source: "fundamental_theorem_arithmetic", target: "bezout_theorem" },
    { source: "fundamental_theorem_arithmetic", target: "gcd_def" },
    { source: "quadratic_reciprocity", target: "fermat_little" },
    { source: "quadratic_reciprocity", target: "zmod_prime_field" },
    { source: "zmod_prime_field", target: "prime_def" },
    { source: "zmod_prime_field", target: "bezout_theorem" },
    { source: "zmod_prime_field", target: "gcd_def" }
  ]
};

// ==========================================================================
// 5. Main Application Controller Class
// ==========================================================================

class ProofExplorerApp {
  constructor() {
    this.theorems = [...INITIAL_THEOREMS];
    this.hypotheses = ["Even(a)", "Even(b)"];
    this.goalStr = "Even(a + b)";
    
    // Dynamic proof tree state
    this.nodes = {}; // Map of nodeId -> ProofNode
    this.rootNodeId = null;
    this.activeNodeId = null;
    this.activeTab = "home";

    // Undo / Step Replay
    this.historyStack = []; // Stack of snapshots of this.nodes for replay
    this.replayIndex = 0;
    this.isPlaying = false;
    this.playTimer = null;

    // Pan / Zoom SVG
    this.panX = 0;
    this.panY = 0;
    this.zoomScale = 1;
    this.isDragging = false;
    this.startX = 0;
    this.startY = 0;
    this.leanFolded = false;

    // Auto Search State
    this.isSearching = false;
    this.searchInterval = null;
    this.searchSteps = [];
    this.searchTimerStart = 0;

    // Concept Definitions State
    this.definitions = [];

    // Mathlib Explorer State
    this.currentMathlibTheoremId = null;
    this.currentDetailLevel = 1;
    this.d3Simulation = null;
    this.centralityData = null;
    this.netPanX = 0;
    this.netPanY = 0;
    this.netZoom = 1;
  }

  init() {
    this.runSelfDiagnostics();
    this.registerEventListeners();
    this.loadDefinitionsList();
    this.loadDefaultInteractiveProof();
    this.loadMathlibHomeLibrary();      // Mathlib home library (Home tab)
    this.populateExplorerSelect();
    this.centralityData = this.computeCentrality();
    this.switchTab("home");
  }

  // Self-diagnostic unit tests at boot (F6 / Validation)
  runSelfDiagnostics() {
    const diagLogs = document.getElementById("diagnostic-logs-list");
    const diagStatus = document.getElementById("diagnostic-status");
    if (!diagLogs) return;

    diagLogs.innerHTML = "";
    let passed = true;

    function logTest(name, result) {
      const entry = document.createElement("div");
      if (result) {
        entry.className = "console-log-entry log-success";
        entry.textContent = `✓ ${name}: PASS`;
      } else {
        entry.className = "console-log-entry log-fail";
        entry.textContent = `✗ ${name}: FAIL`;
        passed = false;
      }
      diagLogs.appendChild(entry);
    }

    try {
      // Test 1: Tokenizer
      const t1 = tokenize("Even(a + b)");
      logTest("Tokenizer", t1.length === 6 && t1[0] === "Even" && t1[2] === "a");

      // Test 2: AST Parser
      const ast1 = parseExpression(tokenize("Even(a + b)"));
      logTest("AST Parser", ast1 !== null && ast1.type === "pred" && ast1.args[0].type === "op");

      // Test 3: AST Stringification
      const s1 = stringify(ast1);
      logTest("Stringifier", s1.replace(/\s+/g, "") === "Even(a+b)");

      // Test 4: Pattern Matcher
      const pat = parseExpression(tokenize("Even(x + y)"));
      const expr = parseExpression(tokenize("Even(a + b)"));
      const bindings = match(pat, expr, ["x", "y"]);
      logTest("Pattern Matcher", bindings !== null && bindings.x === "a" && bindings.y === "b");

      // Test 5: Variable Substituter
      const patSub = parseExpression(tokenize("Even(x)"));
      const subbed = substitute(patSub, ["x"], { x: "a" });
      logTest("Substituter", stringify(subbed) === "Even(a)");
      
      // Test 6: Non-matching terms
      const nonMatch = match(pat, parseExpression(tokenize("Odd(a + b)")), ["x", "y"]);
      logTest("Failure Match Check", nonMatch === null);

    } catch (e) {
      console.error(e);
      logTest("Parser Engine Exception", false);
      passed = false;
    }

    if (passed) {
      diagStatus.className = "badge status-badge solved";
      diagStatus.textContent = "자가 진단 합격 (All Pass)";
    } else {
      diagStatus.className = "badge status-badge failed";
      diagStatus.textContent = "자가 진단 실패 (Fail)";
    }
  }

  getTheoremDefaultConfig(thmId) {
    switch(thmId) {
      case "thm_even_add":
        return { hyp: "Even(a)\nEven(b)", goal: "Even(a + b)" };
      case "thm_odd_add":
        return { hyp: "Odd(a)\nOdd(b)", goal: "Even(a + b)" };
      case "thm_even_mul_l":
        return { hyp: "Even(a)", goal: "Even(a * b)" };
      case "thm_even_mul_r":
        return { hyp: "Even(b)", goal: "Even(a * b)" };
      case "thm_odd_even_add":
        return { hyp: "Odd(a)\nEven(b)", goal: "Odd(a + b)" };
      case "thm_square_even":
        return { hyp: "Even(a * a)", goal: "Even(a)" };
      case "axiom_even_two":
        return { hyp: "", goal: "Even(2)" };
      case "axiom_even_zero":
        return { hyp: "", goal: "Even(0)" };
    }
    // Fallback for custom or generated theorems
    const thm = this.theorems.find(t => t.id === thmId);
    if (thm) {
      return {
        hyp: thm.premises.join("\n"),
        goal: thm.conclusion
      };
    }
    return { hyp: "", goal: "" };
  }

  // Load theorem cards on Home tab
  loadTheoremList() {
    const listContainer = document.getElementById("theorem-library-list");
    if (!listContainer) return;
    listContainer.innerHTML = "";

    this.theorems.forEach(thm => {
      const card = document.createElement("div");
      card.className = "thm-card";
      card.style.height = "160px";

      const premisesStr = thm.premises.length > 0 ? thm.premises.join(" \\land ") : "\\varnothing";
      const stmt = `${premisesStr} \\implies ${thm.conclusion}`;

      card.innerHTML = `
        <div class="thm-header">
          <h3 class="thm-title">${thm.name}</h3>
          <span class="badge">변수: ${thm.variables.join(", ") || "없음"}</span>
        </div>
        <div class="thm-statement">\\(${stmt}\\)</div>
        <div class="thm-footer">
          <button class="btn-card-action">워크스페이스 적용</button>
        </div>
      `;
      card.addEventListener("click", () => {
        const config = this.getTheoremDefaultConfig(thm.id);
        document.getElementById("input-hypotheses").value = config.hyp;
        document.getElementById("input-goal").value = config.goal;
        
        // Automatically start the proof and switch to workspace
        this.initializeProof();
      });
      listContainer.appendChild(card);
    });

    this.triggerKaTeX();
  }

  // Load default theorem configuration
  loadDefaultInteractiveProof() {
    document.getElementById("input-hypotheses").value = "Even(a)\nEven(b)";
    document.getElementById("input-goal").value = "Even(a + b)";
    this.initializeProof();
  }

  // Setup / Initialize a dynamic interactive proof tree
  initializeProof() {
    const hypInput = document.getElementById("input-hypotheses").value;
    const goalInput = document.getElementById("input-goal").value.trim();

    if (!goalInput) {
      alert("증명할 목표(Goal)를 입력해주세요!");
      return;
    }

    // Parse inputs
    this.hypotheses = hypInput.split("\n").map(h => h.trim()).filter(h => h.length > 0);
    this.goalStr = goalInput;

    // Parse Goal to verify syntax
    const parsedGoal = parseExpression(tokenize(this.goalStr));
    if (!parsedGoal) {
      alert("목표 수식의 구문이 올바르지 않습니다. 다시 확인해주세요 (예: Even(a + b))");
      return;
    }

    // Initialize root node
    this.nodes = {};
    const rootId = "node_0";
    this.rootNodeId = rootId;
    this.activeNodeId = rootId;

    this.nodes[rootId] = {
      id: rootId,
      goal: this.goalStr,
      solved: false,
      tacticApplied: null,
      bindings: null,
      children: [],
      parentId: null,
      depth: 0
    };

    // Save initial state to history stack
    this.historyStack = [JSON.stringify(this.nodes)];
    this.replayIndex = 0;

    // Check hypothesis matching for root
    this.evaluateSolvedStates();

    // Reset layout
    this.panX = 0;
    this.panY = 0;
    this.zoomScale = 1.0;
    this.updateSVGTransform();

    // Reset search
    this.resetAutoSearchUI();

    // Render UI
    this.updateWorkspaceUI();
    this.drawProofTree();

    this.logConsole(`[System] 새 증명이 로드되었습니다.`, "log-info");
    this.logConsole(`[가설] ${this.hypotheses.join(", ")}`, "log-info");
    this.logConsole(`[목표] ${this.goalStr}`, "log-info");

    // Switch tab to workspace to show the loaded proof tree
    this.switchTab("workspace");
  }

  // Dynamic Solved state evaluation (Backward chaining propagation)
  evaluateSolvedStates() {
    const self = this;
    const hypASTs = this.hypotheses.map(h => parseExpression(tokenize(h))).filter(x => x !== null);

    function checkNode(nodeId) {
      const node = self.nodes[nodeId];
      if (!node) return false;

      // 1. Check if the goal matches any hypothesis exactly (syntactic equivalence)
      const parsedGoal = parseExpression(tokenize(node.goal));
      const matchesHyp = hypASTs.some(hypAST => {
        // Match concrete to concrete -> bindings should be empty, but they must match
        const bind = match(hypAST, parsedGoal, []);
        return bind !== null;
      });

      if (matchesHyp) {
        node.solved = true;
        return true;
      }

      // 2. If it has children, it is solved if ALL children are solved (AND-node logic)
      if (node.children && node.children.length > 0) {
        const childrenSolved = node.children.every(childId => checkNode(childId));
        node.solved = childrenSolved;
        return childrenSolved;
      }

      // 3. Otherwise, unsolved
      node.solved = false;
      return false;
    }

    if (this.rootNodeId) {
      checkNode(this.rootNodeId);
    }
  }

  // Find all theorems that can match the active node's goal
  getApplicableTheorems(goalStr) {
    const parsedGoal = parseExpression(tokenize(goalStr));
    if (!parsedGoal) return [];

    const results = [];
    this.theorems.forEach(thm => {
      const parsedConclusion = parseExpression(tokenize(thm.conclusion));
      if (!parsedConclusion) return;

      const bindings = match(parsedConclusion, parsedGoal, thm.variables);
      if (bindings !== null) {
        results.push({
          theorem: thm,
          bindings: bindings
        });
      }
    });
    return results;
  }

  // Apply a theorem to the active subgoal (generates dynamic subgoals)
  applyTheorem(thmId, bindings) {
    if (!this.activeNodeId || !this.nodes[this.activeNodeId]) return;
    
    const node = this.nodes[this.activeNodeId];
    const thm = this.theorems.find(t => t.id === thmId);
    if (!thm) return;

    // Overwrite existing subgoals if already applied
    if (node.children && node.children.length > 0) {
      this.deleteSubtree(node.id);
    }

    node.tacticApplied = thm.name;
    node.bindings = bindings;
    node.children = [];

    // Parse premises, substitute bindings, and generate child subgoal nodes
    thm.premises.forEach((prem, idx) => {
      const parsedPrem = parseExpression(tokenize(prem));
      const subbed = substitute(parsedPrem, thm.variables, bindings);
      const childGoalStr = stringify(subbed);

      const childId = `${node.id}_child_${idx}_${Date.now()}`;
      
      this.nodes[childId] = {
        id: childId,
        goal: childGoalStr,
        solved: false,
        tacticApplied: null,
        bindings: null,
        children: [],
        parentId: node.id,
        depth: node.depth + 1
      };
      
      node.children.push(childId);
    });

    // Save history snapshot
    this.saveStateToHistory();

    // Propagate Solved states
    this.evaluateSolvedStates();

    // Set new active node to the first unsolved child, or keep current
    const unsolvedChild = node.children.find(cId => !this.nodes[cId].solved);
    if (unsolvedChild) {
      this.activeNodeId = unsolvedChild;
    } else {
      // Find any unsolved node in the entire tree
      const allUnsolved = Object.values(this.nodes).find(n => !n.solved);
      if (allUnsolved) {
        this.activeNodeId = allUnsolved.id;
      }
    }

    this.updateWorkspaceUI();
    this.drawProofTree();

    const bindingsText = Object.entries(bindings).map(([k, v]) => `${k} ↦ ${v}`).join(", ");
    const bindingsLog = bindingsText ? ` [바인딩: ${bindingsText}]` : "";
    this.logConsole(`[Tactic Apply] '${thm.name}' 정리를 적용했습니다.${bindingsLog}`, "log-success");
  }

  deleteSubtree(nodeId) {
    const node = this.nodes[nodeId];
    if (!node) return;
    if (node.children) {
      node.children.forEach(childId => {
        this.deleteSubtree(childId);
        delete this.nodes[childId];
      });
      node.children = [];
    }
  }

  saveStateToHistory() {
    // Overwrite history entries ahead of replayIndex
    this.historyStack = this.historyStack.slice(0, this.replayIndex + 1);
    this.historyStack.push(JSON.stringify(this.nodes));
    this.replayIndex = this.historyStack.length - 1;
  }

  // Update Left/Center Workspace Panel UI
  updateWorkspaceUI() {
    // 1. Applicable Theorems List (Left Panel)
    const applicableContainer = document.getElementById("ws-applicable-theorems-list");
    if (!applicableContainer) return;
    applicableContainer.innerHTML = "";

    const activeNode = this.nodes[this.activeNodeId];

    if (!activeNode) {
      applicableContainer.innerHTML = "<p class='empty-state'>증명을 로드하면 정리 목록이 활성화됩니다.</p>";
      return;
    }

    if (activeNode.solved) {
      applicableContainer.innerHTML = "<p class='empty-state text-success font-semibold'>이 하위 목표는 이미 해결되었습니다! 다른 노드를 선택해 탐색하세요.</p>";
    } else {
      const applicable = this.getApplicableTheorems(activeNode.goal);
      
      // Separate applicable and non-applicable theorems for UX
      this.theorems.forEach(thm => {
        const appMatch = applicable.find(a => a.theorem.id === thm.id);
        const card = document.createElement("button");
        
        let cardClass = "ws-thm-card-btn";
        if (appMatch) cardClass += " applicable-highlight";

        const premisesStr = thm.premises.length > 0 ? thm.premises.join(" & ") : "Axiom";
        const stmt = `${premisesStr} → ${thm.conclusion}`;
        const applicableBadge = appMatch ? `<span class="badge btn-badge">적용 가능</span>` : `<span class="badge btn-badge">적용 불가</span>`;

        card.className = cardClass;
        card.disabled = !appMatch;
        card.innerHTML = `
          <div class="ws-thm-card-header">
            <span class="ws-thm-card-title">${thm.name}</span>
            ${applicableBadge}
          </div>
          <div class="ws-thm-card-expr">${stmt}</div>
        `;

        if (appMatch) {
          card.addEventListener("click", () => this.applyTheorem(thm.id, appMatch.bindings));
        }

        applicableContainer.appendChild(card);
      });
    }

    // 2. Proof State & Lean Style & Explanation (Center Panel)
    this.renderProofStateViewer();
    this.renderExplanation();
    this.updateReplayUI();
    this.triggerKaTeX();
  }

  renderProofStateViewer() {
    const activeNode = this.nodes[this.activeNodeId];
    if (!activeNode) return;

    // Lean Style (F8)
    const leanPanel = document.getElementById("lean-code-panel");
    let leanHTML = "";

    if (this.nodes[this.rootNodeId] && this.nodes[this.rootNodeId].solved) {
      leanHTML = `<span class="lean-comment">-- Proof complete! Q.E.D.</span>`;
    } else {
      leanHTML += `<span class="lean-comment">-- Active Subgoal: ${activeNode.id}</span>\n\n`;
      
      // Formally display hypotheses (given by initial user config)
      this.hypotheses.forEach((hyp, idx) => {
        leanHTML += `<span class="lean-hyp">h${idx}</span> : ${hyp}\n`;
      });
      
      // Goal
      leanHTML += `\n<span class="lean-goal-symbol">⊢</span> <span class="lean-goal">${activeNode.goal}</span>`;
    }
    leanPanel.innerHTML = leanHTML;

    // Fancy Graphical View (F2)
    const fancyHypList = document.getElementById("fancy-hypotheses-list");
    const fancyGoalItem = document.getElementById("fancy-goal-item");

    fancyHypList.innerHTML = "";
    this.hypotheses.forEach((hyp, idx) => {
      const hypDiv = document.createElement("div");
      hypDiv.className = "fancy-hyp-item";
      hypDiv.innerHTML = `<span class="fancy-hyp-name">h${idx}:</span> <span>\\(${hyp}\\)</span>`;
      fancyHypList.appendChild(hypDiv);
    });

    if (activeNode.solved) {
      fancyGoalItem.className = "fancy-goal-item";
      fancyGoalItem.innerHTML = `<span class="text-success font-semibold">해결됨 (Solved): \\(${activeNode.goal}\\)</span>`;
    } else {
      fancyGoalItem.className = "fancy-goal-item active";
      fancyGoalItem.innerHTML = `\\(${activeNode.goal}\\)`;
    }
  }

  renderExplanation() {
    const expText = document.getElementById("explanation-text");
    const activeNode = this.nodes[this.activeNodeId];
    if (!activeNode) return;

    if (activeNode.solved) {
      expText.textContent = `하위 목표 '${activeNode.goal}'은(는) 초기 가설(${this.hypotheses.join(", ")}) 중 하나와 정확히 매치되거나, 공리에 의해 해결되었습니다.`;
    } else if (activeNode.children && activeNode.children.length > 0) {
      const childGoals = activeNode.children.map(cId => `'${this.nodes[cId].goal}'`).join(", ");
      expText.textContent = `정리 '${activeNode.tacticApplied}'를 적용하여, 목표 '${activeNode.goal}'을(를) ${childGoals} 하위 목표들로 분할했습니다.`;
    } else {
      const applicable = this.getApplicableTheorems(activeNode.goal);
      if (applicable.length > 0) {
        const thmNames = applicable.map(a => `'${a.theorem.name}'`).join(", ");
        expText.textContent = `현재 목표는 '${activeNode.goal}'입니다. 지식 베이스에서 적용 가능한 정리로 ${thmNames}이(가) 있습니다. 정리 이름을 클릭하여 증명을 진행하세요.`;
      } else {
        expText.textContent = `현재 목표는 '${activeNode.goal}'입니다. 지식 베이스의 현재 정리들 중에는 대입 가능한 규칙이 없습니다. 좌측 폼에서 새 정리를 등록하거나 가설 설정을 변경해보세요.`;
      }
    }
  }

  // SVG dynamic proof tree rendering (F3)
  drawProofTree() {
    if (!this.rootNodeId || !this.nodes[this.rootNodeId]) return;

    const svg = document.getElementById("proof-tree-svg");
    const viewport = document.getElementById("svg-viewport");
    viewport.innerHTML = "";

    // 1. Calculate positions using a tree hierarchy layout
    const coords = {};
    const self = this;

    // Helper to calculate subtree width
    function getSubtreeWidth(nodeId) {
      const node = self.nodes[nodeId];
      if (!node || !node.children || node.children.length === 0) {
        return 120; // minimal spacing
      }
      return node.children.reduce((acc, cId) => acc + getSubtreeWidth(cId), 0);
    }

    const verticalSpacing = 95;
    const centerX = svg.clientWidth > 0 ? svg.clientWidth / 2 : 280;

    // Recursive layout calculator
    function layoutNode(nodeId, startX, endX, depth) {
      const node = self.nodes[nodeId];
      if (!node) return;

      const x = (startX + endX) / 2;
      const y = 50 + depth * verticalSpacing;
      coords[nodeId] = { x, y };

      if (node.children && node.children.length > 0) {
        const totalWidth = node.children.reduce((acc, cId) => acc + getSubtreeWidth(cId), 0);
        let currentX = startX;
        
        node.children.forEach(childId => {
          const w = getSubtreeWidth(childId);
          const segmentWidth = (w / totalWidth) * (endX - startX);
          layoutNode(childId, currentX, currentX + segmentWidth, depth + 1);
          currentX += segmentWidth;
        });
      }
    }

    const totalTreeWidth = getSubtreeWidth(this.rootNodeId);
    layoutNode(this.rootNodeId, centerX - totalTreeWidth / 2, centerX + totalTreeWidth / 2, 0);

    // 2. Draw Connection edges/links (Bezier Curves)
    Object.keys(this.nodes).forEach(nodeId => {
      const node = this.nodes[nodeId];
      if (node.children && node.children.length > 0) {
        node.children.forEach(childId => {
          const start = coords[nodeId];
          const end = coords[childId];
          if (!start || !end) return;

          let linkClass = "tree-link";
          if (node.solved && self.nodes[childId].solved) {
            linkClass += " link-solved";
          } else if (self.activeNodeId === childId || self.activeNodeId === nodeId) {
            linkClass += " link-active-path";
          }

          const marker = (node.solved && self.nodes[childId].solved) ? "url(#arrow-solved)" : "url(#arrow)";

          const pathD = `M ${start.x} ${start.y} C ${start.x} ${(start.y + end.y) / 2}, ${end.x} ${(start.y + end.y) / 2}, ${end.x} ${end.y}`;
          
          const pathEl = document.createElementNS("http://www.w3.org/2000/svg", "path");
          pathEl.setAttribute("d", pathD);
          pathEl.setAttribute("class", linkClass);
          pathEl.setAttribute("marker-end", marker);
          viewport.appendChild(pathEl);
        });
      }
    });

    // 3. Draw Nodes
    Object.keys(this.nodes).forEach(nodeId => {
      const node = this.nodes[nodeId];
      const pos = coords[nodeId];
      if (!pos) return;

      const nodeGroup = document.createElementNS("http://www.w3.org/2000/svg", "g");
      nodeGroup.setAttribute("transform", `translate(${pos.x}, ${pos.y})`);
      nodeGroup.setAttribute("style", "cursor: pointer;");
      nodeGroup.addEventListener("click", (e) => {
        e.stopPropagation();
        self.activeNodeId = nodeId;
        self.updateWorkspaceUI();
        self.drawProofTree();
      });

      // Node State
      let stateClass = "node-unexplored";
      const isActive = self.activeNodeId === nodeId;

      if (isActive) {
        stateClass = "node-active";
      } else if (node.solved) {
        stateClass = "node-solved";
      }

      // Pulse ring for active node
      if (isActive) {
        const glow = document.createElementNS("http://www.w3.org/2000/svg", "circle");
        glow.setAttribute("r", "20");
        glow.setAttribute("fill", "url(#node-glow-active)");
        nodeGroup.appendChild(glow);
      }

      const circle = document.createElementNS("http://www.w3.org/2000/svg", "circle");
      circle.setAttribute("r", "12");
      circle.setAttribute("class", `node-circle ${stateClass}`);
      nodeGroup.appendChild(circle);

      // Label (Short Goal string)
      const text = document.createElementNS("http://www.w3.org/2000/svg", "text");
      text.setAttribute("y", "4");
      text.setAttribute("class", "node-text");
      
      // truncate long goals inside circles
      let shortGoal = node.goal;
      if (shortGoal.length > 8) shortGoal = shortGoal.substring(0, 7) + "..";
      text.textContent = shortGoal;
      nodeGroup.appendChild(text);

      // Tooltip/Tactic name above node
      if (node.tacticApplied) {
        const tacticText = document.createElementNS("http://www.w3.org/2000/svg", "text");
        tacticText.setAttribute("x", "16");
        tacticText.setAttribute("y", "3");
        tacticText.setAttribute("text-anchor", "start");
        tacticText.setAttribute("class", "node-tactic-text");
        tacticText.textContent = node.tacticApplied;
        nodeGroup.appendChild(tacticText);
      }

      // Display the full goal formula under the node circle
      const formulaText = document.createElementNS("http://www.w3.org/2000/svg", "text");
      formulaText.setAttribute("y", "26");
      formulaText.setAttribute("class", "node-tactic-text");
      formulaText.setAttribute("style", "fill: #94a3b8; font-size: 8px; font-weight: 500;");
      formulaText.textContent = node.goal;
      nodeGroup.appendChild(formulaText);

      viewport.appendChild(nodeGroup);
    });

    if (this.zoomScale === 1 && this.panX === 0 && this.panY === 0) {
      this.centerTree();
    } else {
      this.updateSVGTransform();
    }
  }

  // Add custom theorem to knowledge base (F6)
  addCustomTheorem() {
    const name = document.getElementById("form-thm-name").value.trim();
    const premisesInput = document.getElementById("form-thm-premises").value.trim();
    const conclusion = document.getElementById("form-thm-conclusion").value.trim();
    const variablesInput = document.getElementById("form-thm-vars").value.trim();

    if (!name || !conclusion) {
      alert("정리 이름과 결론 수식은 반드시 입력해야 합니다!");
      return;
    }

    // Parse formulas to verify syntax
    const parsedConclusion = parseExpression(tokenize(conclusion));
    if (!parsedConclusion) {
      alert("결론 수식 구문이 올바르지 않습니다.");
      return;
    }

    const premises = premisesInput.split(",").map(p => p.trim()).filter(p => p.length > 0);
    let syntaxValid = true;
    premises.forEach(prem => {
      if (!parseExpression(tokenize(prem))) {
        syntaxValid = false;
      }
    });

    if (!syntaxValid) {
      alert("전제조건 수식의 구문이 올바르지 않습니다.");
      return;
    }

    const variables = variablesInput.split(",").map(v => v.trim()).filter(v => v.length > 0);

    const newThm = {
      id: `custom_thm_${Date.now()}`,
      name: name,
      premises: premises,
      conclusion: conclusion,
      variables: variables
    };

    this.theorems.push(newThm);

    // Reset inputs
    document.getElementById("form-thm-name").value = "";
    document.getElementById("form-thm-premises").value = "";
    document.getElementById("form-thm-conclusion").value = "";
    document.getElementById("form-thm-vars").value = "";

    // Reload UI libraries
    this.loadTheoremList();
    this.updateWorkspaceUI();
    if (this.activeTab === "strategy") {
      this.renderStrategyMap();
    }

    this.logConsole(`[Knowledge Base] 새 정리 '${name}'이(가) 등록되었습니다.`, "log-success");
  }

  // Add concept definition and generate theorems (Unfold & Fold)
  addConceptDefinition() {
    const name = document.getElementById("form-def-name").value.trim();
    const signature = document.getElementById("form-def-signature").value.trim();
    const variablesInput = document.getElementById("form-def-vars").value.trim();
    const conditionsInput = document.getElementById("form-def-conditions").value.trim();

    if (!name || !signature || !conditionsInput) {
      alert("개념 이름, 개념 표현식, 정의 조건 목록은 반드시 입력해야 합니다!");
      return;
    }

    // Parse signature to verify syntax and ensure it's a predicate
    const signatureTokens = tokenize(signature);
    const parsedSignature = parseExpression(signatureTokens);
    if (!parsedSignature || parsedSignature.type !== "pred") {
      alert("개념 표현식은 Prime(p)과 같은 서술어(Predicate) 형태여야 합니다.");
      return;
    }

    const conditions = conditionsInput.split(",").map(c => c.trim()).filter(c => c.length > 0);
    if (conditions.length === 0) {
      alert("적어도 하나 이상의 정의 조건이 필요합니다.");
      return;
    }

    let syntaxValid = true;
    conditions.forEach(cond => {
      if (!parseExpression(tokenize(cond))) {
        syntaxValid = false;
      }
    });

    if (!syntaxValid) {
      alert("정의 조건 목록 수식의 구문이 올바르지 않습니다.");
      return;
    }

    const variables = variablesInput.split(",").map(v => v.trim()).filter(v => v.length > 0);
    const defId = `def_${Date.now()}`;
    const conceptName = parsedSignature.name;

    // 1. Generate Unfold/Expand Theorem (Body -> Concept)
    const unfoldThm = {
      id: `thm_unfold_${defId}`,
      name: `Expand Definition: ${conceptName}`,
      premises: conditions,
      conclusion: signature,
      variables: variables,
      conceptId: defId,
      isConceptRule: true
    };

    // 2. Generate Fold/Use Theorems (Concept -> Body elements)
    const foldThms = conditions.map((cond, idx) => {
      return {
        id: `thm_fold_${defId}_${idx}`,
        name: `Use Definition (${conceptName} ⇒ Cond ${idx + 1})`,
        premises: [signature],
        conclusion: cond,
        variables: variables,
        conceptId: defId,
        isConceptRule: true
      };
    });

    // Add generated theorems to knowledge base
    this.theorems.push(unfoldThm, ...foldThms);

    // Save definition
    this.definitions.push({
      id: defId,
      name: name,
      signature: signature,
      variables: variables,
      conditions: conditions,
      theorems: [unfoldThm.id, ...foldThms.map(t => t.id)]
    });

    // Reset inputs
    document.getElementById("form-def-name").value = "";
    document.getElementById("form-def-signature").value = "";
    document.getElementById("form-def-vars").value = "";
    document.getElementById("form-def-conditions").value = "";

    // Reload UI libraries
    this.loadDefinitionsList();
    this.loadTheoremList();
    this.updateWorkspaceUI();
    if (this.activeTab === "strategy") {
      this.renderStrategyMap();
    }

    this.logConsole(`[Knowledge Base] 새 개념 '${name}'이(가) 정의되었으며, 관련 정리 규칙들이 추가되었습니다.`, "log-success");
  }

  // Delete concept definition and its generated theorems
  deleteDefinition(defId) {
    this.definitions = this.definitions.filter(d => d.id !== defId);
    this.theorems = this.theorems.filter(t => t.conceptId !== defId);

    this.loadDefinitionsList();
    this.loadTheoremList();
    this.updateWorkspaceUI();
    if (this.activeTab === "strategy") {
      this.renderStrategyMap();
    }

    this.logConsole(`[Knowledge Base] 개념 정의가 제거되었습니다.`, "log-info");
  }

  // Load dynamically created concept definitions
  loadDefinitionsList() {
    const listContainer = document.getElementById("definitions-list-container");
    if (!listContainer) return;
    listContainer.innerHTML = "";

    if (this.definitions.length === 0) {
      listContainer.innerHTML = "<p class='empty-state'>등록된 개념 정의가 없습니다. 왼쪽 폼에서 첫 번째 수학적 개념을 추가해 보세요.</p>";
      return;
    }

    this.definitions.forEach(def => {
      const card = document.createElement("div");
      card.className = "glass-card definition-card";
      card.style.position = "relative";
      card.style.borderLeft = "4px solid var(--accent-color)";

      // List of generated theorems description
      const thmsListHTML = def.theorems.map(thmId => {
        const thm = this.theorems.find(t => t.id === thmId);
        if (!thm) return "";
        const premStr = thm.premises.length > 0 ? thm.premises.join(" ∧ ") : "Axiom";
        return `<li style="margin-bottom: 4px;">• <strong class="text-accent">${thm.name}</strong>: <code>${premStr} → ${thm.conclusion}</code></li>`;
      }).join("");

      card.innerHTML = `
        <div style="display: flex; justify-content: space-between; align-items: flex-start;">
          <div>
            <h4 style="font-size: 1.05rem; font-weight: 700; color: var(--text-primary); font-family: 'Outfit';">${def.name}</h4>
            <p style="font-family: var(--font-mono); font-size: 0.85rem; color: var(--accent-color); margin-top: 4px; font-weight: 600;">
              ${def.signature} ≔ ${def.conditions.join(" ∧ ")}
            </p>
          </div>
          <button class="btn btn-secondary btn-sm text-fail" id="btn-delete-def-${def.id}" style="padding: 4px 8px; border-color: rgba(239, 68, 68, 0.2); height: auto; border-radius: 6px; display: inline-flex; align-items: center; gap: 4px;">
            <i data-lucide="trash-2"></i> 삭제
          </button>
        </div>
        <div style="margin-top: 12px; font-size: 0.75rem; color: var(--text-secondary); border-top: 1px solid var(--border-color); padding-top: 8px;">
          <p style="font-weight: 600; margin-bottom: 4px;">지식 베이스에 추가된 정리 규칙:</p>
          <ul style="list-style: none; padding-left: 0; display: flex; flex-direction: column; gap: 4px;">
            ${thmsListHTML}
          </ul>
        </div>
      `;

      card.querySelector(`#btn-delete-def-${def.id}`).addEventListener("click", () => {
        this.deleteDefinition(def.id);
      });

      listContainer.appendChild(card);
    });

    lucide.createIcons();
  }

  // Replay Controller (F5)
  updateReplayUI() {
    const totalSteps = this.historyStack.length;
    const currentStep = this.replayIndex + 1;

    document.getElementById("replay-status-text").textContent = 
      `저장된 스냅샷: ${currentStep} / ${totalSteps} 단계`;
    
    const fillPercent = totalSteps > 1 ? (this.replayIndex / (totalSteps - 1)) * 100 : 0;
    document.getElementById("replay-progress-fill").style.width = `${fillPercent}%`;

    document.getElementById("replay-btn-reset").disabled = this.replayIndex === 0;
    document.getElementById("replay-btn-prev").disabled = this.replayIndex === 0;
    document.getElementById("replay-btn-next").disabled = this.replayIndex >= totalSteps - 1;
  }

  replayReset() {
    if (this.playTimer) this.replayPause();
    this.replayIndex = 0;
    this.nodes = JSON.parse(this.historyStack[0]);
    
    // reset active node
    this.activeNodeId = this.rootNodeId;
    this.evaluateSolvedStates();
    this.updateWorkspaceUI();
    this.drawProofTree();
    this.logConsole("[Replay] 증명 초기 상태로 되돌렸습니다.", "log-info");
  }

  replayPrev() {
    if (this.playTimer) this.replayPause();
    if (this.replayIndex > 0) {
      this.replayIndex--;
      this.nodes = JSON.parse(this.historyStack[this.replayIndex]);
      
      // If previous active node doesn't exist, fallback to root
      if (!this.nodes[this.activeNodeId]) this.activeNodeId = this.rootNodeId;
      this.evaluateSolvedStates();
      this.updateWorkspaceUI();
      this.drawProofTree();
    }
  }

  replayNext() {
    if (this.replayIndex < this.historyStack.length - 1) {
      this.replayIndex++;
      this.nodes = JSON.parse(this.historyStack[this.replayIndex]);
      
      if (!this.nodes[this.activeNodeId]) this.activeNodeId = this.rootNodeId;
      this.evaluateSolvedStates();
      this.updateWorkspaceUI();
      this.drawProofTree();
    }
  }

  replayTogglePlay() {
    if (this.isPlaying) {
      this.replayPause();
    } else {
      this.replayPlay();
    }
  }

  replayPlay() {
    this.isPlaying = true;
    document.getElementById("replay-play-icon").setAttribute("data-lucide", "pause");
    document.getElementById("replay-play-text").textContent = "일시정지";
    lucide.createIcons();

    this.playTimer = setInterval(() => {
      if (this.replayIndex < this.historyStack.length - 1) {
        this.replayNext();
      } else {
        this.replayPause();
      }
    }, 1500);
  }

  replayPause() {
    this.isPlaying = false;
    document.getElementById("replay-play-icon").setAttribute("data-lucide", "play");
    document.getElementById("replay-play-text").textContent = "자동 재생";
    lucide.createIcons();

    if (this.playTimer) {
      clearInterval(this.playTimer);
      this.playTimer = null;
    }
  }

  // ==========================================================================
  // 5. Automated BFS/DFS Proof Search Engine (F7)
  // ==========================================================================

  runAutoProofSearch() {
    const algoSelect = document.getElementById("search-algorithm-select");
    const algo = algoSelect.value;
    
    this.isSearching = true;
    document.getElementById("btn-start-auto-search").disabled = true;
    document.getElementById("btn-stop-auto-search").disabled = false;
    this.resetAutoSearchUI();

    this.logConsole(`[Auto Search] ${algo.toUpperCase()} 탐색 알고리즘 구동을 시작합니다.`, "log-info");
    
    // Clear and reset tree to just the root
    this.replayReset();

    this.searchTimerStart = performance.now();
    this.searchSteps = [];

    // Run the solver to find the solution tree
    const solution = this.searchProofSolver(this.goalStr, this.hypotheses, this.theorems, algo);
    
    if (solution) {
      // Animate the solution steps visually
      let stepIndex = 0;
      this.searchInterval = setInterval(() => {
        if (stepIndex < this.searchSteps.length) {
          const stepData = this.searchSteps[stepIndex];
          
          // Apply this step to the nodes map
          this.nodes = JSON.parse(stepData.nodesJson);
          this.activeNodeId = stepData.activeId;
          
          // Update stats
          document.getElementById("stat-explored-nodes").textContent = stepIndex + 1;
          document.getElementById("stat-proof-depth").textContent = Object.keys(this.nodes).length;
          document.getElementById("stat-elapsed-time").textContent = `${Math.round(performance.now() - this.searchTimerStart)} ms`;

          this.logConsole(`[탐색 단계 ${stepIndex + 1}] 정리 '${stepData.thmName}' 적용 → ${stepData.goal}`, "log-info");
          
          this.evaluateSolvedStates();
          this.updateWorkspaceUI();
          this.drawProofTree();
          
          stepIndex++;
        } else {
          // Finished animating
          this.stopAutoProofSearch(true);
        }
      }, 500);
    } else {
      this.logConsole(`[Fail] 지식 베이스 내 정리들과 가설을 조합하여 증명을 완료할 수 없습니다.`, "log-fail");
      this.stopAutoProofSearch(false);
    }
  }

  /**
   * Explores the proof search space.
   * Returns the final nodes map configuration if a solution is found, otherwise null.
   */
  searchProofSolver(targetGoal, hypotheses, library, algo = 'bfs') {
    const hypASTs = hypotheses.map(h => parseExpression(tokenize(h))).filter(x => x !== null);
    
    // Simple check if goal is solved directly
    const parsedGoal = parseExpression(tokenize(targetGoal));
    const isSolvedDirectly = hypASTs.some(hyp => match(hyp, parsedGoal, []) !== null);
    if (isSolvedDirectly) {
      this.searchSteps.push({
        nodesJson: JSON.stringify(this.nodes),
        activeId: this.rootNodeId,
        thmName: "Hypothesis Match",
        goal: targetGoal
      });
      return true;
    }

    // A state is a snapshot of the current proof nodes map and the list of active unsolved node IDs
    const initialState = {
      nodes: {
        node_0: {
          id: "node_0",
          goal: targetGoal,
          solved: false,
          tacticApplied: null,
          bindings: null,
          children: [],
          parentId: null,
          depth: 0
        }
      },
      unsolvedIds: ["node_0"]
    };

    const queue = [initialState];
    let iterations = 0;
    const maxIterations = 300; // safety ceiling

    while (queue.length > 0) {
      iterations++;
      if (iterations > maxIterations) break;

      // Dequeue/Pop based on BFS or DFS
      const currentState = (algo === 'bfs') ? queue.shift() : queue.pop();
      
      if (currentState.unsolvedIds.length === 0) {
        // Solved!
        return currentState.nodes;
      }

      // Pick the first unsolved node in the state
      const targetNodeId = currentState.unsolvedIds[0];
      const targetNode = currentState.nodes[targetNodeId];
      if (!targetNode) continue;

      // Find applicable theorems for this node's goal
      const applicable = [];
      const pg = parseExpression(tokenize(targetNode.goal));
      if (pg) {
        library.forEach(thm => {
          const pc = parseExpression(tokenize(thm.conclusion));
          if (pc) {
            const bindings = match(pc, pg, thm.variables);
            if (bindings !== null) {
              applicable.push({ thm, bindings });
            }
          }
        });
      }

      // Try applying each applicable theorem
      for (let i = 0; i < applicable.length; i++) {
        const { thm, bindings } = applicable[i];
        
        // Deep copy nodes for this branch
        const nextNodes = JSON.parse(JSON.stringify(currentState.nodes));
        const nextTargetNode = nextNodes[targetNodeId];
        nextTargetNode.tacticApplied = thm.name;
        nextTargetNode.bindings = bindings;
        nextTargetNode.children = [];

        const nextUnsolvedIds = currentState.unsolvedIds.filter(id => id !== targetNodeId);
        
        // Prevent deep nesting infinite loops
        if (nextTargetNode.depth >= 4) continue;

        // Generate child nodes
        thm.premises.forEach((prem, idx) => {
          const parsedPrem = parseExpression(tokenize(prem));
          const subbed = substitute(parsedPrem, thm.variables, bindings);
          const childGoal = stringify(subbed);
          const childId = `${targetNodeId}_c_${idx}_${iterations}`;
          
          nextNodes[childId] = {
            id: childId,
            goal: childGoal,
            solved: false,
            tacticApplied: null,
            bindings: null,
            children: [],
            parentId: targetNodeId,
            depth: nextTargetNode.depth + 1
          };
          nextTargetNode.children.push(childId);

          // Check if this child matches a hypothesis
          const pChild = parseExpression(tokenize(childGoal));
          const isChildSolved = hypASTs.some(hyp => match(hyp, pChild, []) !== null);
          if (!isChildSolved) {
            nextUnsolvedIds.push(childId);
          } else {
            nextNodes[childId].solved = true;
          }
        });

        // Record step for animation
        this.searchSteps.push({
          nodesJson: JSON.stringify(nextNodes),
          activeId: targetNodeId,
          thmName: thm.name,
          goal: targetNode.goal
        });

        // If no unsolved leaves are left, we found a solved proof tree!
        // We evaluate solved propagation
        const self = this;
        function propagateSolved(nodeId, nodesMap) {
          const node = nodesMap[nodeId];
          if (!node) return false;
          if (node.solved) return true;

          const isChildMatch = hypASTs.some(hyp => match(hyp, parseExpression(tokenize(node.goal)), []) !== null);
          if (isChildMatch) {
            node.solved = true;
            return true;
          }

          if (node.children && node.children.length > 0) {
            const allcSolved = node.children.every(cId => propagateSolved(cId, nodesMap));
            node.solved = allcSolved;
            return allcSolved;
          }
          return false;
        }

        const rootSolved = propagateSolved("node_0", nextNodes);
        if (rootSolved) {
          // Success solution found!
          // Filter out unsolved leaves from the successful state
          const solvedState = {
            nodes: nextNodes,
            unsolvedIds: []
          };
          
          // Re-record final state
          this.searchSteps.push({
            nodesJson: JSON.stringify(nextNodes),
            activeId: "node_0",
            thmName: "Reflexivity / Closed",
            goal: targetGoal
          });
          
          // Save successful proof tree to history
          this.nodes = nextNodes;
          this.activeNodeId = "node_0";
          this.saveStateToHistory();

          return nextNodes;
        }

        // Add this branch state to search queue
        queue.push({
          nodes: nextNodes,
          unsolvedIds: nextUnsolvedIds
        });
      }
    }

    return null; // No solution found
  }

  stopAutoProofSearch(success = false) {
    this.isSearching = false;
    document.getElementById("btn-start-auto-search").disabled = false;
    document.getElementById("btn-stop-auto-search").disabled = true;

    if (this.searchInterval) {
      clearInterval(this.searchInterval);
      this.searchInterval = null;
    }

    if (success) {
      this.logConsole(`[Success] 증명 검색에 완료되었습니다! 소요 시간: ${Math.round(performance.now() - this.searchTimerStart)}ms`, "log-success");
      
      // Update history stack
      this.saveStateToHistory();
      this.evaluateSolvedStates();
      this.updateWorkspaceUI();
      this.drawProofTree();
    }
  }

  resetAutoSearchUI() {
    document.getElementById("stat-explored-nodes").textContent = "0";
    document.getElementById("stat-proof-depth").textContent = "0";
    document.getElementById("stat-elapsed-time").textContent = "0 ms";
    document.getElementById("search-console-log").innerHTML = "<p class='console-placeholder'>> 알고리즘을 선택하고 시작을 누르면 탐색 로그가 실시간 출력됩니다.</p>";
  }

  logConsole(message, typeClass) {
    const consoleLog = document.getElementById("search-console-log");
    if (!consoleLog) return;

    const placeholder = consoleLog.querySelector(".console-placeholder");
    if (placeholder) placeholder.remove();

    const log = document.createElement("div");
    log.className = `console-log-entry ${typeClass}`;
    log.textContent = `> ${message}`;
    consoleLog.appendChild(log);
    consoleLog.scrollTop = consoleLog.scrollHeight;
  }

  // ==========================================================================
  // 6. Strategy Map for active subgoal applications (Page 3)
  // ==========================================================================

  renderStrategyMap() {
    const thmList = document.getElementById("strategy-theorem-list");
    if (!thmList) return;
    thmList.innerHTML = "";

    this.theorems.forEach(thm => {
      const btn = document.createElement("button");
      btn.className = "strategy-thm-btn";
      btn.textContent = thm.name;
      btn.addEventListener("click", () => {
        // Put in workspace Goal
        document.getElementById("input-goal").value = thm.conclusion;
        this.switchTab("workspace");
        this.logConsole(`[System] '${thm.name}'의 결론이 목표 설정창에 적용되었습니다.`, "log-info");
      });
      thmList.appendChild(btn);
    });

    const activeNode = this.nodes[this.activeNodeId];
    if (!activeNode) {
      document.getElementById("strategy-tree-root").innerHTML = "<p class='empty-state'>워크스페이스에서 증명을 시작하면 대입 전략 지도가 렌더링됩니다.</p>";
      return;
    }

    document.getElementById("strategy-map-active-title").textContent = `Active Subgoal: ${activeNode.goal}`;

    const treeRootContainer = document.getElementById("strategy-tree-root");
    treeRootContainer.innerHTML = "";

    // Root node
    const rootNode = document.createElement("div");
    rootNode.className = "strat-node root-node";
    rootNode.innerHTML = `
      <div class="strat-node-label">Subgoal</div>
      <div class="strat-node-val">${activeNode.goal}</div>
    `;
    treeRootContainer.appendChild(rootNode);

    // Get applicable branches
    const applicable = this.getApplicableTheorems(activeNode.goal);
    const branchesContainer = document.createElement("div");
    branchesContainer.className = "strat-branch-container";

    if (applicable.length === 0) {
      treeRootContainer.innerHTML += `
        <div class="strat-line fail-path"></div>
        <p class="empty-state text-fail" style="margin-top: 10px;">대입 가능한 정리가 없습니다! (Dead End)</p>
      `;
      return;
    }

    applicable.forEach(({ theorem, bindings }) => {
      const col = document.createElement("div");
      col.className = "strat-column";
      
      const bindingsText = Object.entries(bindings).map(([k, v]) => `${k} ↦ ${v}`).join(", ");

      // Generate premises substitutions
      const subbedPremises = theorem.premises.map(prem => {
        return stringify(substitute(parseExpression(tokenize(prem)), theorem.variables, bindings));
      });

      const premisesText = subbedPremises.length > 0 ? subbedPremises.join(", ") : "Solved directly";
      
      // Check if all subbed premises match hypotheses
      const hypASTs = this.hypotheses.map(h => parseExpression(tokenize(h))).filter(x => x !== null);
      const isSolvedDirectly = subbedPremises.every(prem => {
        const pPrem = parseExpression(tokenize(prem));
        return hypASTs.some(hyp => match(hyp, pPrem, []) !== null);
      });

      const nodeClass = isSolvedDirectly ? "success-node" : "strat-node";
      const valText = isSolvedDirectly ? "Solved Path" : "Branch State";
      const valColor = isSolvedDirectly ? "text-success" : "text-secondary";
      const lineColor = isSolvedDirectly ? "success-path" : "";

      col.innerHTML = `
        <div class="strat-line ${lineColor}"></div>
        <div class="strat-edge-label" title="${bindingsText}">${theorem.name}</div>
        <div class="strat-line ${lineColor}"></div>
        <div class="strat-node ${nodeClass}">
          <div class="strat-node-label">${valText}</div>
          <div class="strat-node-val ${valColor}" style="font-size: 0.72rem;">[${premisesText}]</div>
          <button class="btn btn-secondary btn-sm" style="margin-top: 8px; width: 100%;">대입 적용</button>
        </div>
      `;

      col.querySelector("button").addEventListener("click", () => {
        this.applyTheorem(theorem.id, bindings);
        this.switchTab("workspace");
      });

      branchesContainer.appendChild(col);
    });

    treeRootContainer.appendChild(branchesContainer);
  }

  // Interactive SVG Pan and Zoom
  setupSVGPanZoom() {
    const svg = document.getElementById("proof-tree-svg");
    
    svg.addEventListener("mousedown", (e) => {
      if (e.button !== 0) return;
      this.isDragging = true;
      svg.style.cursor = "grabbing";
      this.startX = e.clientX - this.panX;
      this.startY = e.clientY - this.panY;
    });

    window.addEventListener("mousemove", (e) => {
      if (!this.isDragging) return;
      this.panX = e.clientX - this.startX;
      this.panY = e.clientY - this.startY;
      this.updateSVGTransform();
    });

    window.addEventListener("mouseup", () => {
      this.isDragging = false;
      svg.style.cursor = "grab";
    });

    svg.addEventListener("wheel", (e) => {
      e.preventDefault();
      
      const zoomFactor = 1.1;
      let newScale = this.zoomScale;
      
      if (e.deltaY < 0) {
        newScale *= zoomFactor;
      } else {
        newScale /= zoomFactor;
      }
      
      this.zoomScale = Math.min(Math.max(newScale, 0.4), 3);
      this.updateSVGTransform();
    });
  }

  updateSVGTransform() {
    const viewport = document.getElementById("svg-viewport");
    if (viewport) {
      viewport.setAttribute("transform", `translate(${this.panX}, ${this.panY}) scale(${this.zoomScale})`);
    }
  }

  zoomIn() {
    this.zoomScale = Math.min(this.zoomScale * 1.2, 3);
    this.updateSVGTransform();
  }

  zoomOut() {
    this.zoomScale = Math.max(this.zoomScale / 1.2, 0.4);
    this.updateSVGTransform();
  }

  centerTree() {
    const svg = document.getElementById("proof-tree-svg");
    if (!svg) return;
    this.zoomScale = 1.0;
    this.panX = 0;
    this.panY = 0;
    this.updateSVGTransform();
  }

  // KaTeX helper
  triggerKaTeX() {
    setTimeout(() => {
      if (window.katex) {
        document.querySelectorAll(".fancy-hyp-item span, .fancy-goal-item, .thm-statement").forEach(el => {
          let mathText = el.getAttribute("data-math") || el.textContent;
          if (mathText.startsWith("\\(") && mathText.endsWith("\\)")) {
            mathText = mathText.substring(2, mathText.length - 2);
          }
          el.setAttribute("data-math", mathText);
          try {
            window.katex.render(mathText, el, {
              throwOnError: false,
              displayMode: false
            });
          } catch (err) {
            console.error(err);
          }
        });
      }
    }, 100);
  }

  switchTab(tabId) {
    this.activeTab = tabId;
    
    // Update tab buttons
    document.querySelectorAll(".tab-btn").forEach(btn => {
      if (btn.getAttribute("data-tab") === tabId) {
        btn.classList.add("active");
      } else {
        btn.classList.remove("active");
      }
    });

    // Update sections
    document.querySelectorAll(".tab-section").forEach(sec => {
      if (sec.id === `section-${tabId}`) {
        sec.classList.add("active");
      } else {
        sec.classList.remove("active");
      }
    });

    // Refresh specific tab contents if needed
    if (tabId === "workspace") {
      setTimeout(() => {
        if (this.currentMathlibTheoremId) {
          this.renderProofExplorerTree();
          this.renderTheoremNetwork();
        } else {
          this.drawProofTree();
          this.updateWorkspaceUI();
        }
      }, 50);
    } else if (tabId === "strategy") {
      this.renderStrategyMap();
    } else if (tabId === "definitions") {
      this.loadDefinitionsList();
    } else if (tabId === "map") {
      this.renderMathMap();
    } else if (tabId === "analysis") {
      this.renderAnalysisTab(this.currentMathlibTheoremId);
    }
  }

  // Register Listeners
  registerEventListeners() {
    // Navigation tabs
    document.getElementById("tab-home").addEventListener("click", () => this.switchTab("home"));
    document.getElementById("tab-workspace").addEventListener("click", () => this.switchTab("workspace"));
    const tabMap = document.getElementById("tab-map");
    if (tabMap) tabMap.addEventListener("click", () => this.switchTab("map"));
    const tabAnalysis = document.getElementById("tab-analysis");
    if (tabAnalysis) tabAnalysis.addEventListener("click", () => this.switchTab("analysis"));
    const tabDef = document.getElementById("tab-definitions");
    if (tabDef) tabDef.addEventListener("click", () => this.switchTab("definitions"));
    const tabStrat = document.getElementById("tab-strategy");
    if (tabStrat) tabStrat.addEventListener("click", () => this.switchTab("strategy"));
    document.getElementById("tab-about").addEventListener("click", () => this.switchTab("about"));
    document.getElementById("header-logo").addEventListener("click", () => this.switchTab("home"));

    // Library search filter on Home
    const searchInput = document.getElementById("library-search-input");
    if (searchInput) {
      searchInput.addEventListener("input", (e) => {
        const val = e.target.value.toLowerCase();
        document.querySelectorAll("#theorem-library-list .thm-card").forEach(card => {
          const title = card.querySelector(".thm-title")?.textContent.toLowerCase() || "";
          const stmt = card.querySelector(".thm-statement")?.textContent.toLowerCase() || "";
          if (title.includes(val) || stmt.includes(val)) {
            card.classList.remove("hidden");
          } else {
            card.classList.add("hidden");
          }
        });
      });
    }

    // Proof Explorer theorem select
    const explorerSelect = document.getElementById("explorer-theorem-select");
    if (explorerSelect) {
      explorerSelect.addEventListener("change", (e) => {
        if (e.target.value) this.loadTheoremInExplorer(e.target.value);
      });
    }

    // Level buttons
    [1, 2, 3].forEach(level => {
      const btn = document.getElementById(`btn-level-${level}`);
      if (btn) {
        btn.addEventListener("click", () => {
          this.currentDetailLevel = level;
          [1,2,3].forEach(l => document.getElementById(`btn-level-${l}`)?.classList.remove("active"));
          btn.classList.add("active");
          if (this.currentMathlibTheoremId) this.renderProofExplorerTree();
        });
      }
    });

    // Network zoom buttons
    const btnNetZoomIn = document.getElementById("btn-net-zoom-in");
    const btnNetZoomOut = document.getElementById("btn-net-zoom-out");
    const btnNetReset = document.getElementById("btn-net-reset");
    if (btnNetZoomIn) btnNetZoomIn.addEventListener("click", () => this.zoomNetwork(1.2));
    if (btnNetZoomOut) btnNetZoomOut.addEventListener("click", () => this.zoomNetwork(0.8));
    if (btnNetReset) btnNetReset.addEventListener("click", () => this.resetNetwork());

    // Initialize custom proof
    const btnInitProof = document.getElementById("btn-initialize-proof");
    if (btnInitProof) btnInitProof.addEventListener("click", () => this.initializeProof());

    // Add custom theorem
    const btnAddThm = document.getElementById("btn-form-add-theorem");
    if (btnAddThm) btnAddThm.addEventListener("click", () => this.addCustomTheorem());

    // Add custom definition
    const btnAddDef = document.getElementById("btn-form-add-definition");
    if (btnAddDef) btnAddDef.addEventListener("click", () => this.addConceptDefinition());

    // Toggle Lean fold
    const btnFold = document.getElementById("btn-toggle-lean-fold");
    const leanCodePanel = document.getElementById("lean-code-panel");
    const iconFold = document.getElementById("icon-lean-fold");
    if (btnFold) {
      btnFold.addEventListener("click", () => {
        this.leanFolded = !this.leanFolded;
        if (this.leanFolded) {
          leanCodePanel?.classList.add("collapsed");
          iconFold?.setAttribute("data-lucide", "chevron-down");
        } else {
          leanCodePanel?.classList.remove("collapsed");
          iconFold?.setAttribute("data-lucide", "chevron-up");
        }
        lucide.createIcons();
      });
    }

    // Toggle Proof State view mode (fancy vs lean)
    const btnTabLean = document.getElementById("btn-tab-lean");
    const btnTabFancy = document.getElementById("btn-tab-fancy");
    const tabLeanContent = document.getElementById("state-tab-lean-content");
    const tabFancyContent = document.getElementById("state-tab-fancy-content");
    if (btnTabLean) {
      btnTabLean.addEventListener("click", () => {
        btnTabLean.classList.add("active");
        btnTabFancy?.classList.remove("active");
        tabLeanContent?.classList.add("active");
        tabFancyContent?.classList.remove("active");
        this.triggerKaTeX();
      });
    }
    if (btnTabFancy) {
      btnTabFancy.addEventListener("click", () => {
        btnTabFancy.classList.add("active");
        btnTabLean?.classList.remove("active");
        tabFancyContent?.classList.add("active");
        tabLeanContent?.classList.remove("active");
        this.triggerKaTeX();
      });
    }

    // Replay controls
    document.getElementById("replay-btn-reset")?.addEventListener("click", () => this.replayReset());
    document.getElementById("replay-btn-prev")?.addEventListener("click", () => this.replayPrev());
    document.getElementById("replay-btn-next")?.addEventListener("click", () => this.replayNext());
    document.getElementById("replay-btn-play")?.addEventListener("click", () => this.replayTogglePlay());

    // SVG zooming controls
    document.getElementById("btn-tree-zoom-in")?.addEventListener("click", () => this.zoomIn());
    document.getElementById("btn-tree-zoom-out")?.addEventListener("click", () => this.zoomOut());
    document.getElementById("btn-tree-reset")?.addEventListener("click", () => this.centerTree());

    // Auto Search controls
    document.getElementById("btn-start-auto-search")?.addEventListener("click", () => this.runAutoProofSearch());
    document.getElementById("btn-stop-auto-search")?.addEventListener("click", () => this.stopAutoProofSearch(false));
  }

  // ==========================================================================
  // MATHLIB EXPLORER ENGINE
  // ==========================================================================

  /** Populate home library grid with Mathlib theorem cards */
  loadMathlibHomeLibrary() {
    const container = document.getElementById("theorem-library-list");
    if (!container) return;
    container.innerHTML = "";

    const categoryColors = {
      "Number Theory": "#3b82f6",
      "Group Theory": "#8b5cf6",
      "Algebra": "#10b981",
      "Topology": "#ec4899",
      "Analysis": "#06b6d4",
      "Measure Theory": "#f59e0b",
      "Category Theory": "#14b8a6",
      "Set Theory & Logic": "#ef4444",
      "Linear Algebra": "#a855f7"
    };

    MATHLIB_DB.theorems.forEach(thm => {
      const depCount = thm.dependencies.filter(d => MATHLIB_DB.theorems.find(t => t.id === d)).length;
      const card = document.createElement("div");
      card.className = "thm-card";
      card.dataset.id = thm.id;
      const color = categoryColors[thm.category] || "#64748b";
      card.innerHTML = `
        <div class="thm-card-header">
          <span class="thm-title">${thm.name}</span>
          <span class="badge" style="background: ${color}22; color: ${color}; border: 1px solid ${color}44; flex-shrink: 0;">${thm.categoryKo}</span>
        </div>
        <div class="thm-statement" style="border-left-color: ${color};">${thm.statement}</div>
        <div style="font-size: 0.74rem; color: var(--text-muted); line-height: 1.5; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden;">${thm.description}</div>
        <div style="display: flex; justify-content: space-between; align-items: center; margin-top: auto; padding-top: 8px; border-top: 1px solid var(--border-color);">
          <span style="font-size: 0.7rem; color: var(--text-muted); display: flex; align-items: center; gap: 5px;">
            <span style="display:inline-block;width:7px;height:7px;border-radius:50%;background:${color};box-shadow:0 0 5px ${color}88;"></span>
            의존 ${depCount}개
          </span>
          <button class="btn btn-primary btn-sm" style="font-size: 0.72rem; padding: 4px 11px;">탐색하기 →</button>
        </div>
      `;
      card.querySelector("button").addEventListener("click", () => this.loadTheoremInExplorer(thm.id));
      container.appendChild(card);
    });
  }

  /** Populate the proof explorer theorem <select> dropdown */
  populateExplorerSelect() {
    const sel = document.getElementById("explorer-theorem-select");
    if (!sel) return;
    sel.innerHTML = "<option value=\"\">— 정리를 선택하세요 —</option>";
    MATHLIB_DB.theorems.forEach(thm => {
      const opt = document.createElement("option");
      opt.value = thm.id;
      opt.textContent = `${thm.name} (${thm.categoryKo})`;
      sel.appendChild(opt);
    });
  }

  /** Load a theorem by id into Proof Explorer, switch tab */
  loadTheoremInExplorer(theoremId) {
    const thm = MATHLIB_DB.theorems.find(t => t.id === theoremId);
    if (!thm) return;

    this.currentMathlibTheoremId = theoremId;
    this.currentDetailLevel = 1;

    // Update level buttons
    [1,2,3].forEach(l => document.getElementById(`btn-level-${l}`)?.classList.remove("active"));
    document.getElementById("btn-level-1")?.classList.add("active");

    // Update explorer select
    const sel = document.getElementById("explorer-theorem-select");
    if (sel) sel.value = theoremId;

    // Update header badges
    const badge = document.getElementById("header-theorem-badge");
    const title = document.getElementById("header-active-theorem-title");
    if (badge) badge.classList.remove("hidden");
    if (title) title.textContent = thm.name;

    const explorerTitle = document.getElementById("explorer-active-theorem-title");
    if (explorerTitle) explorerTitle.textContent = thm.name;

    this.switchTab("workspace");
  }

  // --------------------------------------------------------------------------
  // PROOF TREE RENDERER (SVG)
  // --------------------------------------------------------------------------

  renderProofExplorerTree() {
    const thm = MATHLIB_DB.theorems.find(t => t.id === this.currentMathlibTheoremId);
    if (!thm) return;

    const svg = document.getElementById("proof-tree-svg");
    const vp = document.getElementById("tree-viewport");
    if (!svg || !vp) return;

    vp.innerHTML = "";

    const level = this.currentDetailLevel;

    // Flatten tree respecting level filter
    const nodes = [];
    const edges = [];

    const traverse = (node, parentId, depth) => {
      if (node.level > level) return;
      nodes.push({ ...node, depth, parentId });
      if (parentId !== null) edges.push({ from: parentId, to: node.id });
      (node.children || []).forEach(child => traverse(child, node.id, depth + 1));
    };
    traverse(thm.proofTree, null, 0);

    if (nodes.length === 0) return;

    // Layout: compute x, y for each node using width-separated tree
    const NODE_W = 170;
    const NODE_H = 52;
    const H_GAP = 40;
    const V_GAP = 90;

    // Group by depth
    const byDepth = {};
    nodes.forEach(n => {
      byDepth[n.depth] = byDepth[n.depth] || [];
      byDepth[n.depth].push(n);
    });

    // Assign positions
    const posMap = {};
    Object.keys(byDepth).sort((a,b)=>a-b).forEach(d => {
      const row = byDepth[d];
      const totalW = row.length * NODE_W + (row.length - 1) * H_GAP;
      row.forEach((n, i) => {
        posMap[n.id] = {
          x: i * (NODE_W + H_GAP) - totalW / 2 + NODE_W / 2,
          y: d * V_GAP
        };
      });
    });

    const svgW = svg.clientWidth || 600;
    const svgH = svg.clientHeight || 400;
    const cx = svgW / 2;
    const cy = 40;

    const colorByLevel = { 1: "#3b82f6", 2: "#8b5cf6", 3: "#10b981" };
    const tacticColors = {
      "theorem": "#3b82f6", "have": "#8b5cf6", "apply": "#f59e0b",
      "exact": "#10b981", "rw": "#ef4444", "simp": "#06b6d4",
      "intro": "#ec4899", "induction": "#f97316", "def": "#64748b",
      "instance": "#a855f7"
    };

    // Draw edges first
    edges.forEach(e => {
      const fromPos = posMap[e.from];
      const toPos = posMap[e.to];
      if (!fromPos || !toPos) return;

      const x1 = cx + fromPos.x;
      const y1 = cy + fromPos.y + NODE_H;
      const x2 = cx + toPos.x;
      const y2 = cy + toPos.y;

      const line = document.createElementNS("http://www.w3.org/2000/svg", "path");
      const midY = (y1 + y2) / 2;
      line.setAttribute("d", `M${x1},${y1} C${x1},${midY} ${x2},${midY} ${x2},${y2}`);
      line.setAttribute("stroke", "rgba(148,163,184,0.35)");
      line.setAttribute("stroke-width", "1.5");
      line.setAttribute("fill", "none");
      vp.appendChild(line);
    });

    // Draw nodes
    nodes.forEach(n => {
      const pos = posMap[n.id];
      const x = cx + pos.x - NODE_W / 2;
      const y = cy + pos.y;
      const tKey = Object.keys(tacticColors).find(k => n.tactic?.startsWith(k)) || "theorem";
      const nodeColor = colorByLevel[n.level] || "#64748b";
      const tacticColor = tacticColors[tKey] || "#64748b";

      const g = document.createElementNS("http://www.w3.org/2000/svg", "g");
      g.style.cursor = "pointer";

      // Shadow rect
      const shadowRect = document.createElementNS("http://www.w3.org/2000/svg", "rect");
      shadowRect.setAttribute("x", x + 3);
      shadowRect.setAttribute("y", y + 3);
      shadowRect.setAttribute("width", NODE_W);
      shadowRect.setAttribute("height", NODE_H);
      shadowRect.setAttribute("rx", "8");
      shadowRect.setAttribute("fill", nodeColor);
      shadowRect.setAttribute("opacity", "0.12");
      g.appendChild(shadowRect);

      // Main rect
      const rect = document.createElementNS("http://www.w3.org/2000/svg", "rect");
      rect.setAttribute("x", x);
      rect.setAttribute("y", y);
      rect.setAttribute("width", NODE_W);
      rect.setAttribute("height", NODE_H);
      rect.setAttribute("rx", "8");
      rect.setAttribute("fill", "rgba(15,23,42,0.88)");
      rect.setAttribute("stroke", nodeColor);
      rect.setAttribute("stroke-width", n.id === "root" ? "2.5" : "1.5");
      g.appendChild(rect);

      // Left accent bar
      const bar = document.createElementNS("http://www.w3.org/2000/svg", "rect");
      bar.setAttribute("x", x);
      bar.setAttribute("y", y);
      bar.setAttribute("width", "4");
      bar.setAttribute("height", NODE_H);
      bar.setAttribute("rx", "4");
      bar.setAttribute("fill", nodeColor);
      g.appendChild(bar);

      // Label text
      const labelText = document.createElementNS("http://www.w3.org/2000/svg", "text");
      labelText.setAttribute("x", x + 14);
      labelText.setAttribute("y", y + 18);
      labelText.setAttribute("fill", "#e2e8f0");
      labelText.setAttribute("font-size", "11");
      labelText.setAttribute("font-weight", "600");
      labelText.setAttribute("font-family", "Inter, sans-serif");
      const labelStr = n.label.length > 22 ? n.label.substring(0, 21) + "…" : n.label;
      labelText.textContent = labelStr;
      g.appendChild(labelText);

      // Tactic badge
      const tacticText = document.createElementNS("http://www.w3.org/2000/svg", "text");
      tacticText.setAttribute("x", x + 14);
      tacticText.setAttribute("y", y + 35);
      tacticText.setAttribute("fill", tacticColor);
      tacticText.setAttribute("font-size", "9.5");
      tacticText.setAttribute("font-family", "JetBrains Mono, monospace");
      const tacticStr = n.tactic ? (n.tactic.length > 28 ? n.tactic.substring(0, 27) + "…" : n.tactic) : "";
      tacticText.textContent = tacticStr;
      g.appendChild(tacticText);

      // Hover + Click
      g.addEventListener("mouseenter", () => {
        rect.setAttribute("stroke-width", "2.5");
        rect.setAttribute("fill", "rgba(30,41,59,0.95)");
      });
      g.addEventListener("mouseleave", () => {
        rect.setAttribute("stroke-width", n.id === "root" ? "2.5" : "1.5");
        rect.setAttribute("fill", "rgba(15,23,42,0.88)");
      });
      g.addEventListener("click", () => this.showStepExplanation(n));

      vp.appendChild(g);
    });

    // Reset zoom
    this.panX = 0; this.panY = 0; this.zoomScale = 1;
    this.updateSVGTransform();
    this.setupSVGPanZoom();
  }

  /** Show step explanation in bottom panel */
  showStepExplanation(node) {
    const setText = (id, val) => {
      const el = document.getElementById(id);
      if (el) el.textContent = val || "-";
    };
    setText("explanation-text", node.explanation || node.label);
    setText("expl-step-name", node.label);
    setText("expl-tactic-code", node.tactic);
    setText("expl-used-lemmas", (node.children?.length > 0)
      ? node.children.map(c => c.label).join(", ")
      : "없음 (leaf node)");
    setText("expl-pre-goal", node.preGoal);
    setText("expl-post-goal", node.postGoal);
  }

  // --------------------------------------------------------------------------
  // D3 FORCE-DIRECTED THEOREM NETWORK
  // --------------------------------------------------------------------------

  renderTheoremNetwork() {
    const svgEl = document.getElementById("theorem-network-svg");
    if (!svgEl || typeof d3 === "undefined") return;

    // Build graph data using only DB theorems
    const dbIds = new Set(MATHLIB_DB.theorems.map(t => t.id));
    const nodes = MATHLIB_DB.theorems.map(t => ({
      id: t.id, name: t.name, category: t.category, description: t.description,
      nameKo: t.nameKo
    }));
    const links = MATHLIB_DB.edges
      .filter(e => dbIds.has(e.source) && dbIds.has(e.target))
      .map(e => ({ source: e.source, target: e.target }));

    const W = svgEl.clientWidth || 560;
    const H = svgEl.clientHeight || 420;

    // Clean up old simulation
    if (this.d3Simulation) this.d3Simulation.stop();
    const vp = document.getElementById("network-viewport");
    if (!vp) return;
    d3.select("#network-viewport").selectAll("*").remove();

    const svg = d3.select("#theorem-network-svg");
    const g = d3.select("#network-viewport");

    // Zoom behavior
    const zoom = d3.zoom()
      .scaleExtent([0.3, 4])
      .on("zoom", (event) => g.attr("transform", event.transform));
    svg.call(zoom);

    const categoryColor = d3.scaleOrdinal()
      .domain(["Number Theory", "Group Theory", "Algebra", "Topology", "Analysis", "Measure Theory", "Category Theory", "Set Theory & Logic", "Linear Algebra"])
      .range(["#3b82f6", "#8b5cf6", "#10b981", "#ec4899", "#06b6d4", "#f59e0b", "#14b8a6", "#ef4444", "#a855f7"]);

    // Arrow marker
    svg.append("defs").append("marker")
      .attr("id", "arrowhead")
      .attr("viewBox", "-0 -5 10 10")
      .attr("refX", 20)
      .attr("refY", 0)
      .attr("orient", "auto")
      .attr("markerWidth", 6)
      .attr("markerHeight", 6)
      .append("path")
      .attr("d", "M 0,-5 L 10,0 L 0,5")
      .attr("fill", "rgba(148,163,184,0.5)");

    // Force simulation
    this.d3Simulation = d3.forceSimulation(nodes)
      .force("link", d3.forceLink(links).id(d => d.id).distance(110).strength(0.4))
      .force("charge", d3.forceManyBody().strength(-280))
      .force("center", d3.forceCenter(W / 2, H / 2))
      .force("collision", d3.forceCollide().radius(32));

    // Links
    const link = g.append("g")
      .selectAll("line")
      .data(links)
      .join("line")
      .attr("stroke", "rgba(148,163,184,0.25)")
      .attr("stroke-width", 1.2)
      .attr("marker-end", "url(#arrowhead)");

    // Highlight ring for active theorem
    const activeId = this.currentMathlibTheoremId;

    // Nodes
    const nodeG = g.append("g")
      .selectAll("g")
      .data(nodes)
      .join("g")
      .style("cursor", "pointer")
      .call(d3.drag()
        .on("start", (event, d) => {
          if (!event.active) this.d3Simulation.alphaTarget(0.3).restart();
          d.fx = d.x; d.fy = d.y;
        })
        .on("drag", (event, d) => { d.fx = event.x; d.fy = event.y; })
        .on("end", (event, d) => {
          if (!event.active) this.d3Simulation.alphaTarget(0);
          d.fx = null; d.fy = null;
        })
      );

    nodeG.append("circle")
      .attr("r", d => d.id === activeId ? 18 : 13)
      .attr("fill", d => categoryColor(d.category) + "22")
      .attr("stroke", d => categoryColor(d.category))
      .attr("stroke-width", d => d.id === activeId ? 3 : 1.5);

    nodeG.append("text")
      .attr("text-anchor", "middle")
      .attr("dy", "0.35em")
      .attr("font-size", "8.5")
      .attr("font-weight", "600")
      .attr("fill", "#e2e8f0")
      .attr("font-family", "Inter, sans-serif")
      .text(d => {
        const words = d.name.split(" ");
        return words.length > 2 ? words.slice(0,2).join(" ") + "…" : d.name;
      });

    // Hover tooltip
    nodeG.on("mouseenter", (event, d) => {
      const card = document.getElementById("network-info-card");
      if (card) {
        card.style.display = "block";
        document.getElementById("net-card-title").textContent = d.name;
        document.getElementById("net-card-desc").textContent = d.description || "";
        document.getElementById("net-card-category").textContent = d.category;
        const usage = MATHLIB_DB.edges.filter(e => e.target === d.id).length;
        document.getElementById("net-card-usage").textContent = `사용: ${usage}회`;
      }
    }).on("mouseleave", () => {
      const card = document.getElementById("network-info-card");
      if (card) card.style.display = "none";
    }).on("click", (event, d) => {
      this.loadTheoremInExplorer(d.id);
    });

    // Tick
    this.d3Simulation.on("tick", () => {
      link
        .attr("x1", d => d.source.x).attr("y1", d => d.source.y)
        .attr("x2", d => d.target.x).attr("y2", d => d.target.y);
      nodeG.attr("transform", d => `translate(${d.x},${d.y})`);
    });
  }

  /** Zoom the D3 network */
  zoomNetwork(factor) {
    this.netZoom = Math.min(Math.max(this.netZoom * factor, 0.3), 4);
    d3.select("#theorem-network-svg").call(
      d3.zoom().transform,
      d3.zoomIdentity.scale(this.netZoom)
    );
  }

  resetNetwork() {
    this.netZoom = 1;
    d3.select("#theorem-network-svg").call(
      d3.zoom().transform,
      d3.zoomIdentity.translate(0, 0).scale(1)
    );
  }

  // --------------------------------------------------------------------------
  // CENTRALITY ANALYSIS
  // --------------------------------------------------------------------------

  computeCentrality() {
    const theorems = MATHLIB_DB.theorems;
    const edges = MATHLIB_DB.edges;
    const ids = theorems.map(t => t.id);
    const N = ids.length;

    // Degree
    const inDegree = {}; const outDegree = {};
    ids.forEach(id => { inDegree[id] = 0; outDegree[id] = 0; });
    edges.forEach(e => {
      if (inDegree[e.target] !== undefined) inDegree[e.target]++;
      if (outDegree[e.source] !== undefined) outDegree[e.source]++;
    });

    // PageRank (power iteration, 30 iters, d=0.85)
    const d = 0.85;
    let pr = {};
    ids.forEach(id => { pr[id] = 1 / N; });
    for (let iter = 0; iter < 30; iter++) {
      const newPr = {};
      ids.forEach(id => { newPr[id] = (1 - d) / N; });
      edges.forEach(e => {
        if (!ids.includes(e.source) || !ids.includes(e.target)) return;
        const srcOut = outDegree[e.source] || 1;
        newPr[e.target] = (newPr[e.target] || 0) + d * pr[e.source] / srcOut;
      });
      pr = newPr;
    }

    // Betweenness centrality (Brandes algorithm approximation)
    const betweenness = {};
    ids.forEach(id => { betweenness[id] = 0; });

    // Build adjacency list
    const adj = {};
    ids.forEach(id => { adj[id] = []; });
    edges.forEach(e => {
      if (adj[e.source]) adj[e.source].push(e.target);
    });

    ids.forEach(s => {
      const stack = [];
      const pred = {}; ids.forEach(id => { pred[id] = []; });
      const sigma = {}; ids.forEach(id => { sigma[id] = 0; }); sigma[s] = 1;
      const dist = {}; ids.forEach(id => { dist[id] = -1; }); dist[s] = 0;
      const queue = [s];
      let qi = 0;
      while (qi < queue.length) {
        const v = queue[qi++];
        stack.push(v);
        (adj[v] || []).forEach(w => {
          if (dist[w] < 0) { queue.push(w); dist[w] = dist[v] + 1; }
          if (dist[w] === dist[v] + 1) { sigma[w] += sigma[v]; pred[w].push(v); }
        });
      }
      const delta = {}; ids.forEach(id => { delta[id] = 0; });
      while (stack.length) {
        const w = stack.pop();
        pred[w].forEach(v => { delta[v] += (sigma[v] / (sigma[w] || 1)) * (1 + delta[w]); });
        if (w !== s) betweenness[w] += delta[w];
      }
    });

    // Normalize betweenness
    const maxB = Math.max(...Object.values(betweenness)) || 1;
    ids.forEach(id => { betweenness[id] = betweenness[id] / maxB; });

    // Normalize PageRank to 0-100
    const maxPR = Math.max(...Object.values(pr)) || 1;
    ids.forEach(id => { pr[id] = (pr[id] / maxPR) * 100; });

    return { inDegree, outDegree, pageRank: pr, betweenness };
  }

  // --------------------------------------------------------------------------
  // BFS KNOWLEDGE PATH
  // --------------------------------------------------------------------------

  bfsKnowledgePath(targetId) {
    // BFS from root nodes (no dependencies) to target
    const dbIds = new Set(MATHLIB_DB.theorems.map(t => t.id));
    // Build reverse adjacency: predecessor[id] = [ids that depend on it]
    const adj = {}; // adj[source] -> [target] (source depends on target)
    MATHLIB_DB.theorems.forEach(t => { adj[t.id] = []; });
    MATHLIB_DB.edges.forEach(e => {
      if (dbIds.has(e.source) && dbIds.has(e.target)) {
        adj[e.source].push(e.target);
      }
    });

    // DFS to find path from targetId following dependency chain
    const visited = new Set();
    const path = [];

    const dfs = (id, depth) => {
      if (visited.has(id)) return;
      visited.add(id);
      const deps = adj[id] || [];
      deps.forEach(dep => dfs(dep, depth + 1));
      path.push(id);
    };
    dfs(targetId, 0);
    return path; // topological order: prerequisites first
  }

  // --------------------------------------------------------------------------
  // MATH MAP TAB
  // --------------------------------------------------------------------------

  renderMathMap() {
    const container = document.getElementById("math-map-grid");
    if (!container) return;
    container.innerHTML = "";

    const categories = {};
    MATHLIB_DB.theorems.forEach(t => {
      const cat = t.categoryKo || t.category;
      if (!categories[cat]) categories[cat] = { name: cat, en: t.category, theorems: [] };
      categories[cat].theorems.push(t);
    });

    const catColors = {
      "정수론": { border: "#3b82f6", bg: "rgba(59,130,246,0.05)", badge: "#3b82f6" },
      "군론": { border: "#8b5cf6", bg: "rgba(139,92,246,0.05)", badge: "#8b5cf6" },
      "대수학": { border: "#10b981", bg: "rgba(16,185,129,0.05)", badge: "#10b981" },
      "위상수학": { border: "#ec4899", bg: "rgba(236,72,153,0.05)", badge: "#ec4899" },
      "해석학": { border: "#06b6d4", bg: "rgba(6,182,212,0.05)", badge: "#06b6d4" },
      "측도론": { border: "#f59e0b", bg: "rgba(245,158,11,0.05)", badge: "#f59e0b" },
      "범주론": { border: "#14b8a6", bg: "rgba(20,184,166,0.05)", badge: "#14b8a6" },
      "집합론 및 논리학": { border: "#ef4444", bg: "rgba(239,68,68,0.05)", badge: "#ef4444" },
      "선형대수학": { border: "#a855f7", bg: "rgba(168,85,247,0.05)", badge: "#a855f7" }
    };
    const catIcons = { 
      "정수론": "hash", 
      "군론": "git-merge", 
      "대수학": "layers",
      "위상수학": "globe",
      "해석학": "activity",
      "측도론": "scale",
      "범주론": "network",
      "집합론 및 논리학": "brain",
      "선형대수학": "grid"
    };

    Object.values(categories).forEach(cat => {
      const colors = catColors[cat.name] || { border: "#64748b", bg: "rgba(100,116,139,0.05)", badge: "#64748b" };
      const icon = catIcons[cat.name] || "book";

      const panel = document.createElement("div");
      panel.className = "glass-panel";
      panel.style.cssText = `padding: 20px; border-color: ${colors.border}44; background: ${colors.bg};`;

      panel.innerHTML = `
        <div style="display: flex; align-items: center; gap: 10px; margin-bottom: 14px; border-bottom: 1px solid ${colors.border}33; padding-bottom: 10px;">
          <i data-lucide="${icon}" style="color: ${colors.badge}; width: 20px; height: 20px;"></i>
          <h3 style="font-family: 'Outfit'; font-weight: 700; font-size: 1.05rem; color: #e2e8f0;">${cat.name}</h3>
          <span class="badge" style="background: ${colors.badge}22; color: ${colors.badge}; border: 1px solid ${colors.badge}44; margin-left: auto;">${cat.theorems.length}개</span>
        </div>
        <div style="display: flex; flex-direction: column; gap: 8px;">
          ${cat.theorems.map(thm => {
            const depCount = thm.dependencies.filter(d => MATHLIB_DB.theorems.find(t => t.id === d)).length;
            return `
              <div class="map-theorem-item" style="display: flex; align-items: center; gap: 10px; padding: 9px 12px; background: rgba(15,23,42,0.5); border-radius: 7px; border: 1px solid ${colors.border}22; cursor: pointer; transition: all 0.2s;"
                onmouseenter="this.style.borderColor='${colors.border}77'; this.style.background='rgba(30,41,59,0.7)';"
                onmouseleave="this.style.borderColor='${colors.border}22'; this.style.background='rgba(15,23,42,0.5)';"  
                onclick="app.loadTheoremInExplorer('${thm.id}')">
                <div style="flex: 1; min-width: 0;">
                  <div style="font-weight: 600; font-size: 0.85rem; color: #e2e8f0; white-space: nowrap; overflow: hidden; text-overflow: ellipsis;">${thm.name}</div>
                  <div style="font-size: 0.7rem; color: var(--text-muted); margin-top: 2px;">${thm.nameKo} · 의존 ${depCount}개</div>
                </div>
                <i data-lucide="arrow-right" style="color: ${colors.badge}; opacity: 0.7; flex-shrink: 0; width: 14px; height: 14px;"></i>
              </div>`;
          }).join("")}
        </div>
      `;
      container.appendChild(panel);
    });

    if (window.lucide) lucide.createIcons();
  }

  // --------------------------------------------------------------------------
  // ANALYSIS TAB
  // --------------------------------------------------------------------------

  renderAnalysisTab(theoremId) {
    this.renderCentralityTable();
    if (theoremId) {
      this.renderDependencyTrees(theoremId);
      this.renderKnowledgePath(theoremId);
    } else {
      // Show all-theorems default with first theorem
      const firstId = MATHLIB_DB.theorems[0]?.id;
      if (firstId) {
        this.renderDependencyTrees(firstId);
        this.renderKnowledgePath(firstId);
      }
    }
  }

  renderCentralityTable() {
    const tbody = document.getElementById("centrality-table-body");
    if (!tbody || !this.centralityData) return;
    tbody.innerHTML = "";

    const { inDegree, outDegree, pageRank, betweenness } = this.centralityData;

    // Sort by PageRank desc
    const sorted = [...MATHLIB_DB.theorems].sort((a, b) => (pageRank[b.id] || 0) - (pageRank[a.id] || 0));

    const catColors = { 
      "Number Theory": "#3b82f6", 
      "Group Theory": "#8b5cf6", 
      "Algebra": "#10b981",
      "Topology": "#ec4899",
      "Analysis": "#06b6d4",
      "Measure Theory": "#f59e0b",
      "Category Theory": "#14b8a6",
      "Set Theory & Logic": "#ef4444",
      "Linear Algebra": "#a855f7"
    };

    sorted.forEach((thm, i) => {
      const pr = pageRank[thm.id] || 0;
      const bt = betweenness[thm.id] || 0;
      const color = catColors[thm.category] || "#64748b";
      const isActive = thm.id === this.currentMathlibTheoremId;

      const tr = document.createElement("tr");
      tr.style.cssText = `border-bottom: 1px solid var(--border-color); cursor: pointer; ${isActive ? `background: rgba(59,130,246,0.08);` : ""}`;
      tr.innerHTML = `
        <td style="padding: 7px 8px; font-weight: 600;">
          <span style="margin-right: 6px; color: var(--text-muted); font-size: 0.7rem;">#${i+1}</span>
          <span style="color: ${color};">${thm.name}</span>
        </td>
        <td style="padding: 7px 8px; text-align: center; color: var(--text-primary); font-weight: 600;">${inDegree[thm.id] || 0}</td>
        <td style="padding: 7px 8px; text-align: center; color: var(--text-secondary);">${outDegree[thm.id] || 0}</td>
        <td style="padding: 7px 8px; text-align: center;">
          <div style="display: flex; align-items: center; gap: 4px; justify-content: center;">
            <div style="width: 40px; height: 5px; background: rgba(255,255,255,0.1); border-radius: 3px; overflow: hidden;">
              <div style="width: ${(bt * 100).toFixed(0)}%; height: 100%; background: #f59e0b; border-radius: 3px;"></div>
            </div>
            <span>${(bt * 100).toFixed(0)}%</span>
          </div>
        </td>
        <td style="padding: 7px 8px; text-align: center;">
          <div style="display: flex; align-items: center; gap: 4px; justify-content: center;">
            <div style="width: 40px; height: 5px; background: rgba(255,255,255,0.1); border-radius: 3px; overflow: hidden;">
              <div style="width: ${Math.min(pr, 100).toFixed(0)}%; height: 100%; background: #10b981; border-radius: 3px;"></div>
            </div>
            <span>${pr.toFixed(1)}</span>
          </div>
        </td>
      `;
      tr.addEventListener("click", () => this.loadTheoremInExplorer(thm.id));
      tbody.appendChild(tr);
    });
  }

  renderDependencyTrees(theoremId) {
    const thm = MATHLIB_DB.theorems.find(t => t.id === theoremId);
    if (!thm) return;

    // Direct dependencies
    const directEl = document.getElementById("direct-dependency-tree");
    if (directEl) {
      const directDeps = thm.dependencies.map(d => MATHLIB_DB.theorems.find(t => t.id === d)).filter(Boolean);
      if (directDeps.length === 0) {
        directEl.innerHTML = `<div style="color: var(--text-muted); font-size: 0.8rem; padding: 8px;">기반 정리 없음 (기초 공리)</div>`;
      } else {
        directEl.innerHTML = `<div style="color: var(--accent-color); font-weight: 600; margin-bottom: 8px; font-size: 0.8rem;">${thm.name}</div>`
          + directDeps.map(d => {
            const catColors = { 
              "Number Theory": "#3b82f6", 
              "Group Theory": "#8b5cf6", 
              "Algebra": "#10b981",
              "Topology": "#ec4899",
              "Analysis": "#06b6d4",
              "Measure Theory": "#f59e0b",
              "Category Theory": "#14b8a6",
              "Set Theory & Logic": "#ef4444",
              "Linear Algebra": "#a855f7"
            };
            const c = catColors[d.category] || "#64748b";
            return `<div style="display: flex; align-items: flex-start; gap: 6px; padding: 5px 0; border-top: 1px solid var(--border-color);">
              <span style="color: ${c}; margin-top: 1px;">└─</span>
              <div>
                <div style="color: ${c}; font-weight: 600; cursor: pointer;" onclick="app.loadTheoremInExplorer('${d.id}')">${d.name}</div>
                <div style="color: var(--text-muted); font-size: 0.68rem; margin-top: 1px;">${d.nameKo}</div>
              </div>
            </div>`;
          }).join("");
      }
    }

    // Indirect dependencies (BFS)
    const indirectEl = document.getElementById("indirect-dependency-tree");
    if (indirectEl) {
      const allPath = this.bfsKnowledgePath(theoremId);
      const indirect = allPath.filter(id => id !== theoremId && !thm.dependencies.includes(id));
      const dbIndirect = indirect.map(id => MATHLIB_DB.theorems.find(t => t.id === id)).filter(Boolean);

      if (dbIndirect.length === 0) {
        indirectEl.innerHTML = `<div style="color: var(--text-muted); font-size: 0.8rem; padding: 8px;">간접 의존성 없음</div>`;
      } else {
        indirectEl.innerHTML = dbIndirect.map((d, i) => {
          const catColors = { 
            "Number Theory": "#f59e0b", 
            "Group Theory": "#fb923c", 
            "Algebra": "#34d399",
            "Topology": "#ec4899",
            "Analysis": "#06b6d4",
            "Measure Theory": "#f59e0b",
            "Category Theory": "#14b8a6",
            "Set Theory & Logic": "#ef4444",
            "Linear Algebra": "#a855f7"
          };
          const c = catColors[d.category] || "#94a3b8";
          return `<div style="display: flex; align-items: flex-start; gap: 6px; padding: 5px 0; border-top: 1px solid var(--border-color);">
            <span style="color: ${c}; margin-top: 1px; font-size: 0.7rem;">${'  '.repeat(0)}└─</span>
            <div>
              <div style="color: ${c}; font-weight: 500; font-size: 0.8rem; cursor: pointer;" onclick="app.loadTheoremInExplorer('${d.id}')">${d.name}</div>
              <div style="color: var(--text-muted); font-size: 0.68rem; margin-top: 1px;">${d.nameKo}</div>
            </div>
          </div>`;
        }).join("");
      }
    }
  }

  renderKnowledgePath(theoremId) {
    const container = document.getElementById("knowledge-path-container");
    if (!container) return;
    container.innerHTML = "";

    const path = this.bfsKnowledgePath(theoremId);
    const dbPath = path.map(id => MATHLIB_DB.theorems.find(t => t.id === id)).filter(Boolean);

    const catColors = { 
      "Number Theory": "#3b82f6", 
      "Group Theory": "#8b5cf6", 
      "Algebra": "#10b981",
      "Topology": "#ec4899",
      "Analysis": "#06b6d4",
      "Measure Theory": "#f59e0b",
      "Category Theory": "#14b8a6",
      "Set Theory & Logic": "#ef4444",
      "Linear Algebra": "#a855f7"
    };

    dbPath.forEach((thm, i) => {
      const color = catColors[thm.category] || "#64748b";
      const isTarget = thm.id === theoremId;

      const node = document.createElement("div");
      node.style.cssText = `
        display: flex; align-items: center; gap: 6px;
      `;
      node.innerHTML = `
        <div style="
          padding: 5px 10px; border-radius: 6px; font-size: 0.75rem; font-weight: 600;
          background: ${isTarget ? color + '33' : 'rgba(30,41,59,0.7)'};
          border: 1.5px solid ${isTarget ? color : color + '55'};
          color: ${isTarget ? color : '#94a3b8'};
          cursor: pointer; white-space: nowrap;
          box-shadow: ${isTarget ? `0 0 12px ${color}44` : 'none'};
          transition: all 0.2s;
        " onclick="app.loadTheoremInExplorer('${thm.id}')" title="${thm.nameKo}">
          ${isTarget ? '⭐ ' : ''}${thm.name.split(" ").slice(0, 3).join(" ")}
        </div>
      `;
      container.appendChild(node);

      // Arrow between nodes
      if (i < dbPath.length - 1) {
        const arrow = document.createElement("span");
        arrow.textContent = "→";
        arrow.style.cssText = "color: var(--text-muted); font-size: 0.9rem; flex-shrink: 0;";
        container.appendChild(arrow);
      }
    });

    if (dbPath.length === 0) {
      container.innerHTML = `<span style="color: var(--text-muted); font-size: 0.8rem;">경로를 계산할 수 없습니다.</span>`;
    }
  }
}

// Start application
const app = new ProofExplorerApp();
window.addEventListener("DOMContentLoaded", () => {
  app.init();
});
window.app = app;
