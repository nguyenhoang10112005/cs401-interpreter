(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui *)
open Exp

let is_value = Subst.is_value
let subst = Subst.subst

(*
 * compare_values : Exp.ast -> Exp.ast -> int
 * REQUIRES: v1 and v2 are values of the same type.
 * ENSURES: structural comparison exactly like OCaml's compare:
 *          lexicographic on pairs and lists, [] below any cons cell.
 *          Raises Invalid_argument "compare: functional value" on functions.
 *)
let rec compare_values (v1 : ast) (v2 : ast) : int =
  match v1, v2 with
  | UnOp ((Fun _ | RecFun _), _), _ | _, UnOp ((Fun _ | RecFun _), _) ->
    raise (Invalid_argument "compare: functional value")
  | Base (Int a), Base (Int b) -> compare a b
  | Base (Bool a), Base (Bool b) -> compare a b
  | Base Unit, Base Unit -> 0
  | Base Nil, Base Nil -> 0
  | Base Nil, BinOp (Cons, _, _) -> -1
  | BinOp (Cons, _, _), Base Nil -> 1
  | BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)
  | BinOp (Pair, h1, t1), BinOp (Pair, h2, t2) ->
    let c = compare_values h1 h2 in
    if c <> 0 then c else compare_values t1 t2
  | _ -> raise (Invalid_argument "compare: incompatible values")

(*
 * step : Exp.ast -> Exp.ast option
 * REQUIRES: true
 * ENSURES: step e = Some e' if e takes one reduction step to e', None if e is a value
 *          or is stuck. Subexpressions are evaluated right-to-left, except && and ||
 *          which are left-to-right and short-circuit.
 *)
let rec step (e : ast) : ast option =
  if is_value e then None
  else
    match e with
    | Base _ | UnOp ((Fun _ | RecFun _), _) -> None

    | UnOp (Not, Base (Bool b)) -> Some (Base (Bool (not b)))
    | UnOp (Neg, Base (Int n)) -> Some (Base (Int (-n)))
    | UnOp ((Not | Neg) as op, e1) -> Option.map (fun e1' -> UnOp (op, e1')) (step e1)

    (* short-circuit, left to right *)
    | BinOp (And, Base (Bool true), e2) -> Some e2
    | BinOp (And, (Base (Bool false) as f), _) -> Some f
    | BinOp (Or, (Base (Bool true) as t), _) -> Some t
    | BinOp (Or, Base (Bool false), e2) -> Some e2
    | BinOp ((And | Or) as op, e1, e2) -> Option.map (fun e1' -> BinOp (op, e1', e2)) (step e1)

    (* let *)
    | BinOp (Let x, e1, e2) ->
      if is_value e1 then Some (subst x e1 e2)
      else Option.map (fun e1' -> BinOp (Let x, e1', e2)) (step e1)

    | BinOp (LetRec (f, x), body, e2) ->
      Some (subst f (UnOp (RecFun (f, x), body)) e2)

    (* pair match *)
    | BinOp (MatchP (x, y), BinOp (Pair, v1, v2), e2) when is_value v1 && is_value v2 ->
      Some (subst x v1 (subst y v2 e2))
    | BinOp (MatchP (x, y), e1, e2) ->
      Option.map (fun e1' -> BinOp (MatchP (x, y), e1', e2)) (step e1)

    (* every other binary operator: right operand first, then left *)
    | BinOp (op, e1, e2) when not (is_value e2) ->
      Option.map (fun e2' -> BinOp (op, e1, e2')) (step e2)
    | BinOp (op, e1, e2) when not (is_value e1) ->
      Option.map (fun e1' -> BinOp (op, e1', e2)) (step e1)
    | BinOp (op, v1, v2) -> step_values op v1 v2

    | TrinOp (Cond, Base (Bool true), e2, _) -> Some e2
    | TrinOp (Cond, Base (Bool false), _, e3) -> Some e3
    | TrinOp (Cond, e1, e2, e3) ->
      Option.map (fun e1' -> TrinOp (Cond, e1', e2, e3)) (step e1)

    | TrinOp (MatchL _, Base Nil, e2, _) -> Some e2
    | TrinOp (MatchL (x, xs), BinOp (Cons, v1, v2), _, e3) when is_value v1 && is_value v2 ->
      Some (subst x v1 (subst xs v2 e3))
    | TrinOp (MatchL (x, xs), e1, e2, e3) ->
      Option.map (fun e1' -> TrinOp (MatchL (x, xs), e1', e2, e3)) (step e1)

(* step_values : binOp -> ast -> ast -> ast option, both operands are values *)
and step_values (op : binOp) (v1 : ast) (v2 : ast) : ast option =
  match op, v1, v2 with
  | Add, Base (Int a), Base (Int b) -> Some (Base (Int (a + b)))
  | Sub, Base (Int a), Base (Int b) -> Some (Base (Int (a - b)))
  | Mul, Base (Int a), Base (Int b) -> Some (Base (Int (a * b)))
  | Div, Base (Int a), Base (Int b) ->
    if b = 0 then raise Division_by_zero else Some (Base (Int (a / b)))
  | Eq, _, _ -> Some (Base (Bool (compare_values v1 v2 = 0)))
  | Neq, _, _ -> Some (Base (Bool (compare_values v1 v2 <> 0)))
  | Lt, _, _ -> Some (Base (Bool (compare_values v1 v2 < 0)))
  | Gt, _, _ -> Some (Base (Bool (compare_values v1 v2 > 0)))
  | Leq, _, _ -> Some (Base (Bool (compare_values v1 v2 <= 0)))
  | Geq, _, _ -> Some (Base (Bool (compare_values v1 v2 >= 0)))
  | App, UnOp (Fun x, body), _ -> Some (subst x v2 body)
  | App, (UnOp (RecFun (f, x), body) as fv), _ ->
    let body' = if f = x then body else subst f fv body in
    Some (subst x v2 body')
  | _ -> None

(*
 * eval : Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: eval e |-*-> v, a value. May loop forever, or raise Division_by_zero /
 *          Invalid_argument "compare: functional value" like OCaml.
 *)
let rec eval (e : ast) : ast =
  match step e with
  | Some e' -> eval e'
  | None -> e
