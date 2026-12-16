(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui
 *
 * Helper module shared by Eval and Opt: values, free variables, substitution.
 *)
open Exp

(*
 * is_value : Exp.ast -> bool
 * ENSURES: is_value e is true iff e is a value of OKml.
 *)
let rec is_value (e : ast) : bool =
  match e with
  | Base (Int _) | Base (Bool _) | Base Unit | Base Nil -> true
  | UnOp (Fun _, _) | UnOp (RecFun _, _) -> true
  | BinOp (Pair, v1, v2) | BinOp (Cons, v1, v2) -> is_value v1 && is_value v2
  | _ -> false

(*
 * free_vars : Exp.ast -> string list
 * ENSURES: the free variables of e (possibly with repetitions).
 *)
let rec free_vars (e : ast) : string list =
  let without xs l = List.filter (fun y -> not (List.mem y xs)) l in
  match e with
  | Base (Var x) -> [x]
  | Base _ -> []
  | UnOp (Fun x, b) -> without [x] (free_vars b)
  | UnOp (RecFun (f, x), b) -> without [f; x] (free_vars b)
  | UnOp (_, e1) -> free_vars e1
  | BinOp (Let x, e1, e2) -> free_vars e1 @ without [x] (free_vars e2)
  | BinOp (LetRec (f, x), e1, e2) -> without [f; x] (free_vars e1) @ without [f] (free_vars e2)
  | BinOp (MatchP (a, b), e1, e2) -> free_vars e1 @ without [a; b] (free_vars e2)
  | BinOp (_, e1, e2) -> free_vars e1 @ free_vars e2
  | TrinOp (MatchL (a, b), e1, e2, e3) -> free_vars e1 @ free_vars e2 @ without [a; b] (free_vars e3)
  | TrinOp (Cond, e1, e2, e3) -> free_vars e1 @ free_vars e2 @ free_vars e3

(* closed e: e has no free variables. *)
let closed (e : ast) : bool = free_vars e = []

(*
 * subst : string -> Exp.ast -> Exp.ast -> Exp.ast
 * REQUIRES: v is closed (so no variable capture can happen).
 * ENSURES: subst x v e is e with every free occurrence of x replaced by v.
 *)
let rec subst (x : string) (v : ast) (e : ast) : ast =
  match e with
  | Base (Var y) -> if x = y then v else e
  | Base _ -> e
  | UnOp (Fun y, e1) -> if x = y then e else UnOp (Fun y, subst x v e1)
  | UnOp (RecFun (f, y), e1) -> if x = f || x = y then e else UnOp (RecFun (f, y), subst x v e1)
  | UnOp (op, e1) -> UnOp (op, subst x v e1)
  | BinOp (Let y, e1, e2) ->
    let e1' = subst x v e1 in
    if x = y then BinOp (Let y, e1', e2) else BinOp (Let y, e1', subst x v e2)
  | BinOp (LetRec (f, y), e1, e2) ->
    let e1' = if x = f || x = y then e1 else subst x v e1 in
    let e2' = if x = f then e2 else subst x v e2 in
    BinOp (LetRec (f, y), e1', e2')
  | BinOp (MatchP (a, b), e1, e2) ->
    let e1' = subst x v e1 in
    if x = a || x = b then BinOp (MatchP (a, b), e1', e2)
    else BinOp (MatchP (a, b), e1', subst x v e2)
  | BinOp (op, e1, e2) -> BinOp (op, subst x v e1, subst x v e2)
  | TrinOp (MatchL (a, b), e1, e2, e3) ->
    let e3' = if x = a || x = b then e3 else subst x v e3 in
    TrinOp (MatchL (a, b), subst x v e1, subst x v e2, e3')
  | TrinOp (Cond, e1, e2, e3) -> TrinOp (Cond, subst x v e1, subst x v e2, subst x v e3)
