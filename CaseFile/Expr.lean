import CaseFile.Float64

/-!
# Case-file expressions

Trusted driver code outside the proofs, like the `Float.sin` initialization of `fv1d`. This module lexes, parses,
type checks and evaluates the expression language of case files (`docs/guides/case-files.md`). Evaluation uses
binary64 (`Float`) and only produces inputs for the solver: widths, initial states and reference states.

Grammar, from the lowest to the highest precedence:

```
expr   = "if" expr "then" expr "else" expr | or
or     = and { "or" and }
and    = not { "and" not }
not    = "not" not | cmp
cmp    = sum [ ("<" | "<=" | ">" | ">=" | "==" | "!=") sum ]
sum    = term { ("+" | "-") term }
term   = unary { ("*" | "/") unary }
unary  = ("-" | "+") unary | power
power  = atom [ "^" unary ]
atom   = number | name | name "(" expr { "," expr } ")" | "(" expr ")"
```

`^` is right-associative and binds tighter than unary minus, so `-x^2 = -(x^2)` and `2^3^2 = 2^9`. Comparisons are
non-associative. Expressions have two static types, number and boolean, and every type error is reported at load time.
There are no loops, user functions or recursion, so evaluation always terminates.
-/
namespace CaseFile.Expr

/-- One-argument functions. -/
inductive Fn1 | sin | cos | tan | exp | log | sqrt | abs | tanh | floor
  deriving BEq, Repr, Inhabited

/-- Two-argument functions. -/
inductive Fn2 | min | max
  deriving BEq, Repr, Inhabited

/-- Comparison operators. -/
inductive Cmp | lt | le | gt | ge | eq | ne
  deriving BEq, Repr, Inhabited

/-- Variables. `const i` is the `i`-th entry of the `constants` section. -/
inductive Var | x | y | t | xi | const (index : Nat)
  deriving BEq, Repr, Inhabited

/-- Checked expressions. Booleans are only produced by `cmp`, `and`, `or` and `not`. -/
inductive Expr where
  | num (value : Float)
  | var (v : Var)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | pow (a b : Expr)
  | call1 (f : Fn1) (a : Expr)
  | call2 (f : Fn2) (a b : Expr)
  | cmp (op : Cmp) (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  | ite (c a b : Expr)
  deriving Inhabited

/-- The binary64 value nearest to π, `3.141592653589793115997963...` (word `4614256656552045848`). -/
def pi : Float := ofDecimal 3141592653589793 (-15)

/-- `min a b = if a <= b then a else b`. -/
def fmin (a b : Float) : Float := if a ≤ b then a else b

/-- `max a b = if a <= b then b else a`. -/
def fmax (a b : Float) : Float := if a ≤ b then b else a

def Fn1.apply : Fn1 → Float → Float
  | .sin, a => Float.sin a
  | .cos, a => Float.cos a
  | .tan, a => Float.tan a
  | .exp, a => Float.exp a
  | .log, a => Float.log a
  | .sqrt, a => Float.sqrt a
  | .abs, a => Float.abs a
  | .tanh, a => Float.tanh a
  | .floor, a => Float.floor a

def Fn2.apply : Fn2 → Float → Float → Float
  | .min, a, b => fmin a b
  | .max, a, b => fmax a b

def Cmp.apply : Cmp → Float → Float → Bool
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b
  | .eq, a, b => a == b
  | .ne, a, b => !(a == b)

/-- Variable values for evaluation. Unused variables are ignored. -/
structure Env where
  x : Float := 0
  y : Float := 0
  t : Float := 0
  xi : Float := 0
  consts : Array Float := #[]

private def bool (b : Bool) : Float := if b then 1 else 0

/-- Evaluate a checked expression. Booleans are carried as `1` and `0` internally; static typing guarantees that a
numeric expression never returns one of them as a boolean. `^` is C `pow` (`Float.pow`): a negative base with a
non-integer exponent gives NaN. Division by zero and domain errors give non-finite values, which the sampling layer
rejects. -/
def eval (env : Env) : Expr → Float
  | .num v => v
  | .var .x => env.x
  | .var .y => env.y
  | .var .t => env.t
  | .var .xi => env.xi
  | .var (.const i) => env.consts[i]?.getD (0 / 0)
  | .neg a => -eval env a
  | .add a b => eval env a + eval env b
  | .sub a b => eval env a - eval env b
  | .mul a b => eval env a * eval env b
  | .div a b => eval env a / eval env b
  | .pow a b => Float.pow (eval env a) (eval env b)
  | .call1 f a => f.apply (eval env a)
  | .call2 f a b => f.apply (eval env a) (eval env b)
  | .cmp op a b => bool (op.apply (eval env a) (eval env b))
  | .and a b => bool (eval env a != 0 && eval env b != 0)
  | .or a b => bool (eval env a != 0 || eval env b != 0)
  | .not a => bool (eval env a == 0)
  | .ite c a b => if eval env c != 0 then eval env a else eval env b

/-! ## Lexer -/

inductive Tok | num (v : Float) | ident (s : String) | op (s : String) | eof
  deriving Inhabited

structure Token where
  tok : Tok
  pos : Nat
  deriving Inhabited

/-- A load-time error at a character offset (0-based, in Unicode code points) of the expression string. -/
structure Error where
  pos : Nat
  msg : String

def Error.render (e : Error) : String := s!"offset {e.pos}: {e.msg}"

def Tok.describe : Tok → String
  | .num _ => "a number"
  | .ident s => s!"'{s}'"
  | .op s => s!"'{s}'"
  | .eof => "end of expression"

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def digitsFrom (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i
  while h : j < cs.size do
    if cs[j].isDigit then j := j + 1 else break
  return j

private def natOf (cs : Array Char) (i j : Nat) : Nat :=
  (cs.extract i j).foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0

/-- Lex a number starting at `i`. Returns the correctly rounded value and the end offset. -/
private def lexNumber (cs : Array Char) (i : Nat) : Except Error (Float × Nat) := do
  let ie := digitsFrom cs i
  let mut j := ie
  let mut fs := ie
  let mut fe := ie
  if cs[j]? == some '.' then
    fs := j + 1
    fe := digitsFrom cs fs
    if fe == fs then throw ⟨fe, "malformed number: expected a digit after '.'"⟩
    j := fe
  let mut ex : Int := 0
  if cs[j]? == some 'e' || cs[j]? == some 'E' then
    let mut k := j + 1
    let neg := cs[k]? == some '-'
    if neg || cs[k]? == some '+' then k := k + 1
    let ke := digitsFrom cs k
    if ke == k then throw ⟨ke, "malformed number: expected exponent digits"⟩
    let v := natOf cs k ke
    ex := if neg then -(v : Int) else v
    j := ke
  if let some c := cs[j]? then
    if isIdChar c || c == '.' then throw ⟨j, s!"malformed number: unexpected '{c}' after the number"⟩
  let m := natOf cs i ie * 10 ^ (fe - fs) + natOf cs fs fe
  -- Exponents beyond these bounds only move the value further into overflow or underflow.
  return (ofDecimal m (max (min ex 100000) (-100000) - (fe - fs : Nat)), j)

/-- Split an expression into tokens with their character offsets. -/
def lex (s : String) : Except Error (Array Token) := do
  let cs := s.toList.toArray
  let mut i := 0
  let mut out := #[]
  while h : i < cs.size do
    let c := cs[i]
    if c.isWhitespace then
      i := i + 1
    else if c.isDigit || (c == '.' && (cs[i+1]?.map Char.isDigit).getD false) then
      let (v, j) ← lexNumber cs i
      out := out.push ⟨.num v, i⟩
      i := j
    else if isIdStart c then
      let mut j := i + 1
      while h : j < cs.size do
        if isIdChar cs[j] then j := j + 1 else break
      out := out.push ⟨.ident (String.ofList (cs.extract i j).toList), i⟩
      i := j
    else
      let two := String.ofList [c, cs[i+1]?.getD ' ']
      if two == "<=" || two == ">=" || two == "==" || two == "!=" then
        out := out.push ⟨.op two, i⟩
        i := i + 2
      else if "+-*/^(),<>".contains c then
        out := out.push ⟨.op (String.singleton c), i⟩
        i := i + 1
      else if c == '=' then
        throw ⟨i, "expected '==' (a single '=' is not an operator)"⟩
      else if c == '!' then
        throw ⟨i + 1, "expected '=' after '!'"⟩
      else
        throw ⟨i, s!"unexpected character '{c}'"⟩
  return out.push ⟨.eof, cs.size⟩

/-! ## Parser and type checker -/

/-- Static types. -/
inductive Ty | number | boolean
  deriving BEq, Inhabited

def Ty.name : Ty → String
  | .number => "a number"
  | .boolean => "a boolean"

/-- Names visible to an expression and the message for names that are reserved here. -/
structure Scope where
  /-- Constants visible to the expression, in order. -/
  consts : Array String
  /-- Variables visible to the expression. -/
  vars : List (String × Var)
  /-- Messages for reserved variables that are not visible here. -/
  hidden : List (String × String)

private def yMessage : String := "y is reserved for 2D cases and is not available in 1D"

/-- Scope of a `constants` value: earlier constants and `pi` only. -/
def Scope.constants (consts : Array String) : Scope :=
  ⟨consts, [], [("x", "x is not available in constants"), ("t", "t is not available in constants"),
    ("xi", "xi is not available in constants"), ("y", yMessage)]⟩

/-- Scope of an initial-condition field: `x` and the constants. -/
def Scope.initial (consts : Array String) : Scope :=
  ⟨consts, [("x", .x)], [("t", "t is only available in exact_solution expressions"),
    ("xi", "xi is only available in a grading map expression"), ("y", yMessage)]⟩

/-- Scope of an exact-solution field: `x`, `t` and the constants. -/
def Scope.exact (consts : Array String) : Scope :=
  ⟨consts, [("x", .x), ("t", .t)], [("xi", "xi is only available in a grading map expression"), ("y", yMessage)]⟩

/-- Physical coordinates of a periodic 2D condition. -/
def Scope.planar (consts : Array String) (hasTime : Bool) : Scope :=
  let scope := if hasTime then Scope.exact consts else Scope.initial consts
  { scope with
    vars := ("y", .y) :: scope.vars
    hidden := ("xi", "use physical x and y in a 2D condition") ::
      scope.hidden.filter (fun entry => entry.1 != "y" && entry.1 != "xi") }

/-- Scope of a grading map: `xi` and the constants, not `x`. -/
def Scope.grading (consts : Array String) : Scope :=
  ⟨consts, [("xi", .xi)], [("x", "x is not available in a grading map; use xi"),
    ("t", "t is only available in exact_solution expressions"), ("y", yMessage)]⟩

def keywords : List String := ["if", "then", "else", "and", "or", "not"]

def functions1 : List (String × Fn1) :=
  [("sin", .sin), ("cos", .cos), ("tan", .tan), ("exp", .exp), ("log", .log), ("sqrt", .sqrt), ("abs", .abs),
   ("tanh", .tanh), ("floor", .floor)]

def functions2 : List (String × Fn2) := [("min", .min), ("max", .max)]

/-- Words that cannot name a constant. -/
def reserved : List String :=
  keywords ++ functions1.map (·.1) ++ functions2.map (·.1) ++ ["pi", "x", "y", "t", "xi"]

/-- Identifier syntax `[A-Za-z_][A-Za-z0-9_]*`. -/
def isIdentifier (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha && c.toNat < 128 || c == '_') && cs.all fun c => c.isAlphanum && c.toNat < 128 || c == '_'
  | [] => false

private abbrev P := ReaderT (Scope × Array Token) (StateT Nat (Except Error))

private def peek : P Token := do
  let (_, ts) ← read
  return ts[(← get)]?.getD ⟨.eof, 0⟩

private def advance : P Unit := modify (· + 1)

private def fail {α : Type} (pos : Nat) (msg : String) : P α := throw ⟨pos, msg⟩

private def isOp (t : Token) (s : String) : Bool := match t.tok with
  | .op o => o == s
  | _ => false

private def isWord (t : Token) (s : String) : Bool := match t.tok with
  | .ident o => o == s
  | _ => false

private def expectOp (s : String) : P Unit := do
  let t ← peek
  if isOp t s then advance else fail t.pos s!"expected '{s}', found {t.tok.describe}"

private def expectWord (s : String) : P Unit := do
  let t ← peek
  if isWord t s then advance else fail t.pos s!"expected '{s}', found {t.tok.describe}"

private def want (pos : Nat) (what : String) (want : Ty) (got : Ty) : P Unit :=
  if want == got then pure () else fail pos s!"{what} needs {want.name}, found {got.name}"

private def comparison? (t : Token) : Option Cmp := match t.tok with
  | .op "<" => some .lt
  | .op "<=" => some .le
  | .op ">" => some .gt
  | .op ">=" => some .ge
  | .op "==" => some .eq
  | .op "!=" => some .ne
  | _ => none

mutual
  private partial def parseExpr : P (Expr × Ty) := do
    let t ← peek
    if isWord t "if" then
      advance
      let (c, tc) ← parseExpr
      want t.pos "the condition of 'if'" .boolean tc
      let th ← peek
      expectWord "then"
      let (a, ta) ← parseExpr
      want th.pos "the 'then' branch" .number ta
      let el ← peek
      expectWord "else"
      let (b, tb) ← parseExpr
      want el.pos "the 'else' branch" .number tb
      return (.ite c a b, .number)
    else parseOr

  private partial def parseOr : P (Expr × Ty) := do
    let mut (a, ta) ← parseAnd
    repeat
      let t ← peek
      if !isWord t "or" then break
      advance
      let (b, tb) ← parseAnd
      want t.pos "'or'" .boolean ta
      want t.pos "'or'" .boolean tb
      (a, ta) := (.or a b, .boolean)
    return (a, ta)

  private partial def parseAnd : P (Expr × Ty) := do
    let mut (a, ta) ← parseNot
    repeat
      let t ← peek
      if !isWord t "and" then break
      advance
      let (b, tb) ← parseNot
      want t.pos "'and'" .boolean ta
      want t.pos "'and'" .boolean tb
      (a, ta) := (.and a b, .boolean)
    return (a, ta)

  private partial def parseNot : P (Expr × Ty) := do
    let t ← peek
    if isWord t "not" then
      advance
      let (a, ta) ← parseNot
      want t.pos "'not'" .boolean ta
      return (.not a, .boolean)
    else parseCmp

  private partial def parseCmp : P (Expr × Ty) := do
    let (a, ta) ← parseSum
    let t ← peek
    match comparison? t with
    | none => return (a, ta)
    | some op =>
      advance
      let (b, tb) ← parseSum
      want t.pos "a comparison" .number ta
      want t.pos "a comparison" .number tb
      let u ← peek
      if (comparison? u).isSome then fail u.pos "comparisons are non-associative; use 'and' or parentheses"
      return (.cmp op a b, .boolean)

  private partial def parseSum : P (Expr × Ty) := do
    let mut (a, ta) ← parseTerm
    repeat
      let t ← peek
      let plus := isOp t "+"
      if !plus && !isOp t "-" then break
      advance
      let (b, tb) ← parseTerm
      want t.pos (if plus then "'+'" else "'-'") .number ta
      want t.pos (if plus then "'+'" else "'-'") .number tb
      a := if plus then .add a b else .sub a b
    return (a, ta)

  private partial def parseTerm : P (Expr × Ty) := do
    let mut (a, ta) ← parseUnary
    repeat
      let t ← peek
      let times := isOp t "*"
      if !times && !isOp t "/" then break
      advance
      let (b, tb) ← parseUnary
      want t.pos (if times then "'*'" else "'/'") .number ta
      want t.pos (if times then "'*'" else "'/'") .number tb
      a := if times then .mul a b else .div a b
    return (a, ta)

  private partial def parseUnary : P (Expr × Ty) := do
    let t ← peek
    if isOp t "-" || isOp t "+" then
      advance
      let (a, ta) ← parseUnary
      want t.pos "unary sign" .number ta
      return (if isOp t "-" then .neg a else a, .number)
    else parsePower

  private partial def parsePower : P (Expr × Ty) := do
    let (a, ta) ← parseAtom
    let t ← peek
    if isOp t "^" then
      advance
      let (b, tb) ← parseUnary
      want t.pos "'^'" .number ta
      want t.pos "'^'" .number tb
      return (.pow a b, .number)
    else return (a, ta)

  private partial def parseArgs : P (Array (Expr × Ty × Nat)) := do
    let mut args := #[]
    repeat
      let t ← peek
      let (e, te) ← parseExpr
      args := args.push (e, te, t.pos)
      if isOp (← peek) "," then advance else break
    expectOp ")"
    return args

  private partial def parseAtom : P (Expr × Ty) := do
    let t ← peek
    match t.tok with
    | .num v => advance; return (.num v, .number)
    | .op "(" =>
      advance
      let r ← parseExpr
      expectOp ")"
      return r
    | .ident name =>
      if keywords.contains name then
        fail t.pos s!"expected an expression, found keyword '{name}'"
      let f1 := functions1.lookup name
      let f2 := functions2.lookup name
      if f1.isSome || f2.isSome then
        advance
        let arity := if f1.isSome then 1 else 2
        let open_ ← peek
        if !isOp open_ "(" then fail open_.pos s!"expected '(' after function '{name}'"
        advance
        let args ← parseArgs
        if args.size != arity then
          fail t.pos s!"function '{name}' takes {arity} argument{if arity == 1 then "" else "s"}, found {args.size}"
        for (_, ty, pos) in args do
          if ty != .number then fail pos s!"argument of '{name}' needs a number, found a boolean"
        match f1, f2 with
        | some f, _ => return (.call1 f args[0]!.1, .number)
        | _, some f => return (.call2 f args[0]!.1 args[1]!.1, .number)
        | none, none => fail t.pos "internal error"
      advance
      if isOp (← peek) "(" then fail t.pos s!"'{name}' is not a function"
      if name == "pi" then return (.num pi, .number)
      let (scope, _) ← read
      if let some v := scope.vars.lookup name then return (.var v, .number)
      if let some msg := scope.hidden.lookup name then fail t.pos msg
      match scope.consts.findIdx? (· == name) with
      | some i => return (.var (.const i), .number)
      | none => fail t.pos s!"unknown name '{name}'"
    | _ => fail t.pos s!"expected an expression, found {t.tok.describe}"
end

/-- Parse and type check a numeric expression in `scope`. -/
def parse (scope : Scope) (s : String) : Except Error Expr := do
  let ts ← lex s
  let ((e, ty), i) ← (parseExpr.run (scope, ts)).run 0
  let t := ts[i]?.getD ⟨.eof, s.length⟩
  match t.tok with
  | .eof => pure ()
  | _ => throw ⟨t.pos, s!"expected an operator or end of expression, found {t.tok.describe}"⟩
  if ty != .number then throw ⟨0, "the expression must be a number, found a boolean"⟩
  return e

end CaseFile.Expr
