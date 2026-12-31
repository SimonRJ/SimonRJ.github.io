import Lean
import Other02.Tree

/-!
# Writing down the intermediate tables

`dp_tables n s` computes the tables `s_0, s_1, …` of the transfer program for width `n + 1` and
stores each one as a constant.  This part is ordinary (unverified) code.  For every table it then
adds a theorem saying that one step of the verified program turns table `s_i` into table `s_(i+1)`.
The kernel proves each of these theorems by evaluating the program, so a wrong table is rejected.
-/

open Lean Elab Command Meta

namespace Miura8.DP.Oracle

instance : Inhabited T := ⟨.nil⟩

abbrev Es := List (Bool × Nat × T)

def cell (v v' : Bool) (l r : Option Bool) : Nat :=
  ((!v && v' && hmn l r) || (v && !v' && hmx l r)).toNat

partial def fin (v : Bool) (l : Option Bool) : Es → Nat
  | [] => 0
  | (v', r, t) :: es => (match t with
      | .leaf a => if r == cell v v' l none then a else 0
      | _ => 0) + fin v l es

def push (v : Bool) (r : Nat) (t : T) (es : Es) : Es := match t with
  | .nil => es
  | t => (v, r, t) :: es

partial def adv (v : Bool) (l : Option Bool) (x : Bool) : Es → Es
  | [] => []
  | (v', r, t) :: es =>
    let i := cell v v' l (some x)
    if r < i then adv v l x es else match t with
    | .node a b c =>
      push v' (r - i) (if x then a else b)
        (if v' == x then push (!v') (r - i) c (adv v l x es) else adv v l x es)
    | _ => adv v l x es

def mkT : T → T → T → T
  | .nil, .nil, .nil => .nil
  | a, b, c => .node a b c

partial def goO (k b : Nat) (v : Bool) (l lx : Option Bool) (es : Es) : T :=
  if es.isEmpty then .nil else
  if k == 0 then
    if (pc v lx none).toNat ≤ b then (match fin v l es with | 0 => .nil | a => .leaf a) else .nil
  else
    let ch := fun (x px : Bool) (v1 : Bool) =>
      let i := (pc v lx (some px)).toNat
      if i ≤ b then goO (k - 1) (b - i) v1 (some x) (some px) (adv v l x es) else .nil
    mkT (ch true true v) (ch false false v) (ch (!v) v (!v))

def toList : P → List (T × T)
  | .nil => []
  | .cons a b p => (a, b) :: toList p

def ofList : List (T × T) → P
  | [] => .nil
  | (a, b) :: l => .cons a b (ofList l)

def stepO (n : Nat) (p : P) : P :=
  let l := toList p
  ofList <| (List.range 8).map fun d =>
    let es : Es := (List.range (d + 1)).flatMap fun e =>
      let (a, b) := l.getD e (.nil, .nil)
      push true (d - e) a (push false (d - e) b [])
    (goO n (8 - d) true none none es, goO n (8 - d) false none none es)

partial def iniO (k b w : Nat) (v : Bool) (l lx : Option Bool) : T :=
  if k == 0 then
    if (pc v lx none).toNat ≤ b ∧ (lastc v l none).toNat == w then .leaf 1 else .nil
  else
    let ch := fun (x px : Bool) (v1 : Bool) =>
      let i := (pc v lx (some px)).toNat
      let j := (lastc v l (some x)).toNat
      if i ≤ b ∧ j ≤ w then iniO (k - 1) (b - i) (w - j) v1 (some x) (some px) else .nil
    mkT (ch true true v) (ch false false v) (ch (!v) v (!v))

def iniP (n : Nat) : P :=
  ofList <| (List.range 8).map fun d => (iniO n (8 - d) d true none none, iniO n (8 - d) d false none none)

partial def quoteT : T → Expr
  | .nil => mkConst ``T.nil
  | .leaf a => mkApp (mkConst ``T.leaf) (mkRawNatLit a)
  | .node a b c => mkApp3 (mkConst ``T.node) (quoteT a) (quoteT b) (quoteT c)

partial def quoteP : P → Expr
  | .nil => mkConst ``P.nil
  | .cons a b p => mkApp3 (mkConst ``P.cons) (quoteT a) (quoteT b) (quoteP p)

/-- `dp_tables n s`: tables `0, …, s` for width `n + 1`, each step checked by the kernel. -/
elab "dp_tables " n:num s:num : command => do
  let n := n.getNat
  let s := s.getNat
  let nm := fun (i : Nat) => (`Miura8.DP).str s!"t{n}_{i}"
  let addTable := fun (i : Nat) (p : P) => addDecl <| .defnDecl
    { name := nm i, levelParams := [], type := mkConst ``P, value := quoteP p, hints := .abbrev, safety := .safe }
  let addCheck := fun (i : Nat) (e : Expr) => addDecl <| .thmDecl
    { name := (nm i).appendAfter "_ok", levelParams := []
      type := mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Bool)
        (mkApp2 (mkConst ``eqP) e (mkConst (nm i))) (mkConst ``Bool.true)
      value := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true) }
  liftCoreM do
    let mut p := iniP n
    addTable 0 p
    addCheck 0 (mkApp3 (mkConst ``inis) (mkNatLit n) (mkNatLit 8) (mkNatLit 0))
    for i in [0:s] do
      p := stepO n p
      addTable (i + 1) p
      addCheck (i + 1) (mkApp4 (mkConst ``steps) (mkNatLit n) (mkConst (nm i)) (mkNatLit 8) (mkNatLit 0))

end Miura8.DP.Oracle

namespace Miura8.DP

lemma good_zero {k : ℕ} {q : P} (h : eqP (inis (k + 1) 8 0) q = true) : Good k 0 q :=
  eqP_sound _ _ h ▸ good_inis k

lemma good_next {k L : ℕ} {p q : P} (hp : Good k L p) (h : eqP (steps (k + 1) p 8 0) q = true) :
    Good k (L + 1) q :=
  eqP_sound _ _ h ▸ good_steps k L p hp

end Miura8.DP
