(* Duc The Bui *)

open Exp

(*
 * value : Exp.ast -> bool
 * REQUIRES: true
 * ENSURES: value exp |-*-> true if exp is a value, and false otherwise.
 *)
let rec value = function
  | Base (Int _ | Bool _ | Unit | Nil) -> true
  | UnOp (Fun _, _) | UnOp (RecFun _, _) -> true
  | BinOp ((Pair | Cons), left, right) -> value left && value right
  | _ -> false

(*
 * constProp : Exp.ast -> Exp.ast
 * REQUIRES: exp is well-typed.
 * ENSURES: constProp exp |-*-> exp' where exp' is extensionally equivalent
 *          to exp with constant expressions reduced and let-bound values
 *          substituted. Recursive function applications and expressions
 *          that would raise exceptions are unreduced.
 *)
let rec constProp exp =
  let reduce candidate =
    try
      match Eval.step candidate with
      | Some result -> constProp result
      | None -> candidate
    with Division_by_zero | Invalid_argument _ -> candidate
  in
  match exp with
  | Base _ -> exp
  | UnOp ((Fun _ | RecFun _) as op, body) ->
      UnOp (op, constProp body)
  | UnOp (op, arg) ->
      let arg' = constProp arg in
      let candidate = UnOp (op, arg') in
      if value arg' then reduce candidate else candidate
  | BinOp (And, left, right) ->
      let left' = constProp left in
      (match left' with
       | Base (Bool false) -> Base (Bool false)
       | Base (Bool true) -> constProp right
       | _ -> BinOp (And, left', constProp right))
  | BinOp (Or, left, right) ->
      let left' = constProp left in
      (match left' with
       | Base (Bool true) -> Base (Bool true)
       | Base (Bool false) -> constProp right
       | _ -> BinOp (Or, left', constProp right))
  | BinOp (LetRec (f, x), body, rest) ->
(*
 * reduce : Exp.ast -> Exp.ast
 * REQUIRES: candidate can be stepped without applying a recursive function.
 * ENSURES: reduce candidate |-*-> an optimized expression if a step is
 *          possible. Otherwise, returns candidate if no step is possible
 *          or the step raises an exception.
 *)
      reduce (BinOp (LetRec (f, x), constProp body, rest))
  | BinOp (Let x, bound, body) ->
      let bound' = constProp bound in
      let candidate = BinOp (Let x, bound', constProp body) in
      if value bound' then reduce candidate else candidate
  | BinOp (MatchP (x, y), pair, body) ->
      let pair' = constProp pair in
      let candidate = BinOp (MatchP (x, y), pair', constProp body) in
      if value pair' then reduce candidate else candidate
  | BinOp (App, fn, arg) ->
      let fn' = constProp fn in
      let arg' = constProp arg in
      let candidate = BinOp (App, fn', arg') in
      (match fn' with
       | UnOp (Fun _, _) when value arg' -> reduce candidate
       | _ -> candidate)
  | BinOp (op, left, right) ->
      let left' = constProp left in
      let right' = constProp right in
      let candidate = BinOp (op, left', right') in
      if value left' && value right' then reduce candidate else candidate
  | TrinOp (Cond, condition, yes, no) ->
      let condition' = constProp condition in
      (match condition' with
       | Base (Bool true) -> constProp yes
       | Base (Bool false) -> constProp no
       | _ -> TrinOp (Cond, condition', constProp yes, constProp no))
  | TrinOp (MatchL (head, tail), list, empty, nonempty) ->
      let list' = constProp list in
      let candidate = TrinOp (MatchL (head, tail), list',
                              constProp empty, constProp nonempty) in
      if value list' then reduce candidate else candidate
