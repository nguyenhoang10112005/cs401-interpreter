(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui *)
open Exp

(*
 * value : Exp.ast -> bool
 * REQUIRES: true
 * ENSURES: value expr |-*-> true if expr is a value. Otherwise, false
 *)
let rec value expr =
  match expr with
  | Base (Int _ | Bool _ | Unit | Nil) -> true
  | UnOp (Fun _, _) | UnOp (RecFun _, _) -> true
  | BinOp ((Pair | Cons), left, right) -> value left && value right
  | _ -> false

(*
 * occurs : string -> Exp.ast -> bool
 * REQUIRES: true
 * ENSURES: occurs name expr |-*-> true if name occurs free in expr. Otherwise, false
 *)
let rec occurs name expr =
  let inside = occurs name in
  match expr with
  | Base (Var x) -> x = name
  | Base _ -> false
  | UnOp (Fun x, body) -> x <> name && inside body
  | UnOp (RecFun (f, x), body) -> name <> f && name <> x && inside body
  | UnOp (_, arg) -> inside arg
  | BinOp (Let x, rhs, body) -> inside rhs || (name <> x && inside body)
  | BinOp (LetRec (f, x), body, rest) ->
      name <> f && ((name <> x && inside body) || inside rest)
  | BinOp (MatchP (x, y), pair, body) ->
      inside pair || (name <> x && name <> y && inside body)
  | BinOp (_, left, right) -> inside left || inside right
  | TrinOp (MatchL (h, t), list, empty, body) ->
      inside list || inside empty || (name <> h && name <> t && inside body)
  | TrinOp (Cond, test, yes, no) -> inside test || inside yes || inside no

(*
 * replace : (string * Exp.ast) list -> Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: replace bindings expr |-*-> expr' where each free occurrence of a
 *          name in bindings is replaced by its associated expression.
 *)
 let rec replace bindings expr =
    let bind x bindings bodies reserved =
      let outer = List.remove_assoc x bindings in
      let used_in_body name =
        List.exists (fun body -> occurs name body) bodies
      in
      let capture (name, replacement) =
        used_in_body name && occurs x replacement
      in
      let rec fresh name =
        let used_in_bindings =
          List.exists
            (fun (key, replacement) -> key = name || occurs name replacement)
            outer
        in
        if List.mem name reserved || used_in_body name || used_in_bindings
        then fresh (name ^ "'")
        else name
      in
      if List.exists capture outer then
        let new_x = fresh (x ^ "'") in
        (new_x, (x, Base (Var new_x)) :: outer)
      else
        (x, outer)
    in
    match expr with
    | Base (Var x) ->
        begin
          match List.assoc_opt x bindings with
          | Some replacement -> replacement
          | None -> expr
        end
    | Base _ -> expr
    | UnOp (Fun x, body) ->
        let (new_x, local) = bind x bindings [body] [] in
        UnOp (Fun new_x, replace local body)
    | UnOp (RecFun (f, x), body) ->
        let (new_f, scope) = bind f bindings [body] [x] in
        let (new_x, local) = bind x scope [body] [] in
        UnOp (RecFun (new_f, new_x), replace local body)
    | UnOp (op, arg) ->
        UnOp (op, replace bindings arg)
    | BinOp (Let x, rhs, body) ->
        let (new_x, local) = bind x bindings [body] [] in
        BinOp (Let new_x, replace bindings rhs, replace local body)
    | BinOp (LetRec (f, x), body, rest) ->
        let (new_f, scope) = bind f bindings [body; rest] [x] in
        let (new_x, local) = bind x scope [body] [] in
        BinOp (LetRec (new_f, new_x), replace local body, replace scope rest)
    | BinOp (MatchP (x, y), pair, body) ->
        let (new_x, scope) = bind x bindings [body] [y] in
        let (new_y, local) = bind y scope [body] [] in
        BinOp (MatchP (new_x, new_y), replace bindings pair, replace local body)
    | BinOp (op, left, right) ->
        BinOp (op, replace bindings left, replace bindings right)
    | TrinOp (MatchL (h, t), lst, empty, body) ->
        let (new_h, scope) = bind h bindings [body] [t] in
        let (new_t, local) = bind t scope [body] [] in
        TrinOp (MatchL (new_h, new_t),
                replace bindings lst,
                replace bindings empty,
                replace local body)
    | TrinOp (Cond, test, yes, no) ->
        TrinOp (Cond, replace bindings test,
                      replace bindings yes,
                      replace bindings no)

(*
 * compare_values : Exp.ast -> Exp.ast -> int option
 * REQUIRES: left and right are fully evaluated values.
 * ENSURES: compare_values left right |-*-> Some n, where n is negative if
 *          left < right, zero if left = right, and positive if left > right.
 *          Returns None for unmatched cases. 
 *)
let rec compare_values left right =
  match left, right with
  | Base (Int a), Base (Int b) -> Some (Int.compare a b)
  | Base (Bool a), Base (Bool b) -> Some (Bool.compare a b)
  | Base Unit, Base Unit | Base Nil, Base Nil -> Some 0
  | Base Nil, BinOp (Cons, _, _) -> Some (-1)
  | BinOp (Cons, _, _), Base Nil -> Some 1
  | BinOp (Pair, a, b), BinOp (Pair, c, d)
  | BinOp (Cons, a, b), BinOp (Cons, c, d) ->
      (match compare_values a c with
       | Some 0 -> compare_values b d
       | order -> order)
  | UnOp ((Fun _ | RecFun _), _), UnOp ((Fun _ | RecFun _), _) ->
      invalid_arg "compare: functional value"
  | _ -> None

(*
 * step : Exp.ast -> Exp.ast option
 * REQUIRES: true
 * ENSURES: step expr |-*-> Some expr' if expr reduces to expr' in one step.
 *          Returns None if no step is possible. 
 *)
let rec step expr =
    let next child rebuild =
      match step child with
      | Some child' -> Some (rebuild child')
      | None -> None
    in
    let comparison test left right =
      match compare_values left right with
      | Some order -> Some (Base (Bool (test order 0)))
      | None -> None
    in
    match expr with
    (* Base values and functions *)
    | Base _ -> None
    | UnOp (Fun _, _) | UnOp (RecFun _, _) -> None
  
    (* Unary operators *)
    | UnOp (Not, Base (Bool b)) -> Some (Base (Bool (not b)))
    | UnOp (Neg, Base (Int n)) -> Some (Base (Int (-n)))
    | UnOp (op, arg) ->
        next arg (fun arg' -> UnOp (op, arg'))
  
    (* Conditional expressions *)
    | TrinOp (Cond, Base (Bool true), yes, _) -> Some yes
    | TrinOp (Cond, Base (Bool false), _, no) -> Some no
    | TrinOp (Cond, test, yes, no) ->
        next test (fun test' -> TrinOp (Cond, test', yes, no))
  
    (* AND *)
    | BinOp (And, Base (Bool false), _) -> Some (Base (Bool false))
    | BinOp (And, Base (Bool true), right) -> Some right
    | BinOp (And, left, right) ->
        next left (fun left' -> BinOp (And, left', right))
  
    (* OR *)
    | BinOp (Or, Base (Bool true), _) -> Some (Base (Bool true))
    | BinOp (Or, Base (Bool false), right) -> Some right
    | BinOp (Or, left, right) ->
        next left (fun left' -> BinOp (Or, left', right))
  
    (* Let binding *)
    | BinOp (Let x, rhs, body) ->
        if value rhs then
          Some (replace [(x, rhs)] body)
        else
          next rhs (fun rhs' -> BinOp (Let x, rhs', body))
  
    (* Recursive let binding *)
    | BinOp (LetRec (f, x), body, rest) ->
        let fn = UnOp (RecFun (f, x), body) in
        Some (replace [(f, fn)] rest)
  
    (* Pair matching *)
    | BinOp (MatchP (x, y), pair, body) ->
        if value pair then
          begin
            match pair with
            | BinOp (Pair, a, b) ->
                Some (replace [(x, a); (y, b)] body)
            | _ -> None
          end
        else
          next pair (fun pair' -> BinOp (MatchP (x, y), pair', body))
  
    (* List matching *)
    | TrinOp (MatchL (h, t), lst, empty, body) ->
        if value lst then
          begin
            match lst with
            | Base Nil -> Some empty
            | BinOp (Cons, head, tail) ->
                Some (replace [(h, head); (t, tail)] body)
            | _ -> None
          end
        else
          next lst (fun lst' ->
            TrinOp (MatchL (h, t), lst', empty, body))
  
    (* Evaluate remaining binary operators from right to left *)
    | BinOp (op, left, right) ->
        if value right then
          begin
            if value left then
              begin
                match op, left, right with
  
                (* Arithmetic *)
                | Add, Base (Int a), Base (Int b) ->
                    Some (Base (Int (a + b)))
                | Sub, Base (Int a), Base (Int b) ->
                    Some (Base (Int (a - b)))
                | Mul, Base (Int a), Base (Int b) ->
                    Some (Base (Int (a * b)))
                | Div, Base (Int a), Base (Int b) ->
                    if b = 0 then raise Division_by_zero
                    else Some (Base (Int (a / b)))
  
                (* Function application *)
                | App, UnOp (Fun x, body), arg ->
                    Some (replace [(x, arg)] body)
  
                (* Recursive function application *)
                | App, UnOp (RecFun (f, x), body), arg ->
                    if f = x then
                      Some (replace [(x, arg)] body)
                    else
                      let fn = UnOp (RecFun (f, x), body) in
                      Some (replace [(x, arg); (f, fn)] body)
  
                (* Comparisons *)
                | Eq, a, b -> comparison (=) a b
                | Neq, a, b -> comparison (<>) a b
                | Lt, a, b -> comparison (<) a b
                | Leq, a, b -> comparison (<=) a b
                | Gt, a, b -> comparison (>) a b
                | Geq, a, b -> comparison (>=) a b
                | _ -> None
              end
            else
              next left (fun left' -> BinOp (op, left', right))
          end
        else
          next right (fun right' -> BinOp (op, left, right'))

(*
 * eval : Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: eval e |-*-> v, a value in accordance to evaluation rules. 
 *)
let rec eval expr =
  match step expr with
  | Some result -> eval result
  | None -> expr
