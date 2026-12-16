(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui *)
open Exp

(* a value we may safely copy into other places: no free variables, so no capture *)
let propagatable (v : ast) : bool = Subst.is_value v && Subst.closed v

(*
 * fold : binOp -> ast -> ast -> ast
 * ENSURES: if both operands are values, tries to compute the operation with the evaluator.
 *          If that would raise (division by zero, comparing functions) or is stuck,
 *          the node is left untouched, so the exception still happens at run time.
 *)
let fold (op : binOp) (a : ast) (b : ast) : ast =
  let node = BinOp (op, a, b) in
  if Subst.is_value a && Subst.is_value b then
    match Eval.step node with
    | Some r when Subst.is_value r -> r
    | _ -> node
    | exception (Division_by_zero | Invalid_argument _) -> node
  else node

(*
 * constProp : Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: constant propagation / folding. The result is extensionally equivalent to the
 *          input (same value, same exception, same non-termination). Recursive functions
 *          are never applied, and nothing that could raise is evaluated.
 *)
let rec constProp (e : ast) : ast =
  match e with
  | Base _ -> e

  | UnOp (Not, e1) ->
    begin match constProp e1 with
      | Base (Bool b) -> Base (Bool (not b))
      | e1' -> UnOp (Not, e1')
    end
  | UnOp (Neg, e1) ->
    begin match constProp e1 with
      | Base (Int n) -> Base (Int (-n))
      | e1' -> UnOp (Neg, e1')
    end
  | UnOp (op, body) -> UnOp (op, constProp body)   (* Fun and RecFun: optimize inside *)

  (* short-circuit operators *)
  | BinOp (And, e1, e2) ->
    begin match constProp e1 with
      | Base (Bool true) -> constProp e2
      | Base (Bool false) -> Base (Bool false)
      | e1' -> BinOp (And, e1', constProp e2)
    end
  | BinOp (Or, e1, e2) ->
    begin match constProp e1 with
      | Base (Bool true) -> Base (Bool true)
      | Base (Bool false) -> constProp e2
      | e1' -> BinOp (Or, e1', constProp e2)
    end

  (* let x = v in e  ==>  [v/x] e *)
  | BinOp (Let x, e1, e2) ->
    let e1' = constProp e1 in
    if propagatable e1' then constProp (Subst.subst x e1' e2)
    else BinOp (Let x, e1', constProp e2)

  (* never touch the recursive function itself, only optimize inside it *)
  | BinOp (LetRec (f, x), body, e2) -> BinOp (LetRec (f, x), constProp body, constProp e2)

  (* function application: only non-recursive functions applied to values *)
  | BinOp (App, e1, e2) ->
    let e2' = constProp e2 in
    begin match e1 with
      | UnOp (Fun x, body) when propagatable e2' -> constProp (Subst.subst x e2' body)
      | _ ->
        begin match constProp e1 with
          | UnOp (Fun x, body) when propagatable e2' -> constProp (Subst.subst x e2' body)
          | e1' -> BinOp (App, e1', e2')
        end
    end

  | BinOp (MatchP (x, y), e1, e2) ->
    begin match constProp e1 with
      | BinOp (Pair, v1, v2) when propagatable v1 && propagatable v2 ->
        constProp (Subst.subst x v1 (Subst.subst y v2 e2))
      | e1' -> BinOp (MatchP (x, y), e1', constProp e2)
    end

  | BinOp (Pair, e1, e2) -> BinOp (Pair, constProp e1, constProp e2)
  | BinOp (Cons, e1, e2) -> BinOp (Cons, constProp e1, constProp e2)

  (* arithmetic and comparisons *)
  | BinOp (op, e1, e2) -> fold op (constProp e1) (constProp e2)

  | TrinOp (Cond, e1, e2, e3) ->
    begin match constProp e1 with
      | Base (Bool true) -> constProp e2
      | Base (Bool false) -> constProp e3
      | e1' -> TrinOp (Cond, e1', constProp e2, constProp e3)
    end

  | TrinOp (MatchL (x, xs), e1, e2, e3) ->
    begin match constProp e1 with
      | Base Nil -> constProp e2
      | BinOp (Cons, v1, v2) when propagatable v1 && propagatable v2 ->
        constProp (Subst.subst x v1 (Subst.subst xs v2 e3))
      | e1' -> TrinOp (MatchL (x, xs), e1', constProp e2, constProp e3)
    end
