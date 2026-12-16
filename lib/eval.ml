(*
 * is_value : Exp.ast -> bool
 * REQUIRES: true
 * ENSURES: is_value e |-*-> true if e is a value, false otherwise.
 * James Bui
 *)
 let rec is_value (e : Exp.ast) : bool =
  match e with
  | Base (Int _) | Base (Bool _) | Base Unit | Base Nil -> true
  | UnOp (Fun _, _) -> true
  | UnOp (RecFun (_, _), _) -> true
  | BinOp (Pair, v1, v2) when is_value v1 && is_value v2 -> true
  | BinOp (Cons, v1, v2) when is_value v1 && is_value v2 -> true
  | _ -> false

(*
 * subst : string -> Exp.ast -> Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: subst x v e |-*-> e' where every free variable x are substituted with v.
 * James Bui
 *)
let rec subst (x : string) (v : Exp.ast) (e : Exp.ast) : Exp.ast =
  match e with
  | Base (Var y) -> if x = y then v else e

  | Base _ -> e

  | UnOp (Fun y, e1) ->
    if x = y then UnOp (Fun y, e1)
    else UnOp (Fun y, subst x v e1)

  | UnOp (RecFun (f, y), e1) ->
    if x = f || x = y then UnOp (RecFun (f, y), e1)
    else UnOp (RecFun (f, y), subst x v e1)

  | UnOp (op, e1) -> UnOp (op, subst x v e1)

  | BinOp (Let y, e1, e2) ->
    let e1' = subst x v e1 in
    if x = y then BinOp (Let y, e1', e2)
    else BinOp (Let y, e1', subst x v e2)

  | BinOp (LetRec (f, y), e1, e2) ->
    let e1' = if x = f || x = y then e1 else subst x v e1 in
    if x = f then BinOp (LetRec (f, y), e1', e2)
    else BinOp (LetRec (f, y), e1', subst x v e2)

  | BinOp (MatchP (a, b), e1, e2) ->
    let e1' = subst x v e1 in
    if x = a || x = b then BinOp (MatchP (a, b), e1', e2)
    else BinOp (MatchP (a, b), e1', subst x v e2)

  | BinOp (op, e1, e2) -> BinOp (op, subst x v e1, subst x v e2)

  | TrinOp (MatchL (a, b), e1, e2, e3) ->
    let e1' = subst x v e1 in
    let e2' = subst x v e2 in
    if x = a || x = b then TrinOp (MatchL (a, b), e1', e2', e3)
    else TrinOp (MatchL (a, b), e1', e2', subst x v e3)

  | TrinOp (Cond, e1, e2, e3) -> TrinOp (Cond, subst x v e1, subst x v e2, subst x v e3)  

(*
 * step : Exp.ast -> Exp.ast option
 * REQUIRES: true
 * ENSURES: step e |-*-> e' performs a single reduction step in accordance with our rules.
 * James Bui
 *)
let rec step (e : Exp.ast) : Exp.ast option =
  match e with
  (* Base values do not step *)
  | Base (Int _) | Base (Bool _) | Base Unit | Base Nil | UnOp (Fun _, _) | UnOp (RecFun _, _) -> None

  (* Unary operators *)
  | UnOp (Not, Base (Bool b)) -> Some (Base (Bool (not b)))
  | UnOp (Neg, Base (Int n)) -> Some (Base (Int (-n)))
  | UnOp (Not, e1) ->
    begin
      match step e1 with 
      | Some e1' -> Some (UnOp (Not, e1')) 
      | None -> None
    end
  | UnOp (Neg, e1) ->
    begin
      match step e1 with 
      |Some e1' -> Some (UnOp (Neg, e1')) 
      | None -> None
    end
      
  (* Binary operators *)

  (* Arithmetic *)
  | BinOp (Add, Base (Int n1), Base (Int n2)) -> Some (Base (Int (n1 + n2)))
  | BinOp (Sub, Base (Int n1), Base (Int n2)) -> Some (Base (Int (n1 - n2)))
  | BinOp (Mul, Base (Int n1), Base (Int n2)) -> Some (Base (Int (n1 * n2)))
  | BinOp (Div, Base (Int n1), Base (Int n2)) ->
      if n2 = 0 then raise Division_by_zero 
      else Some (Base (Int (n1 / n2)))

  (* Comparisons *)

  (* If either side is a function, raise error *)
  | BinOp (op, UnOp(Fun _, _), _) 
  | BinOp (op, _, UnOp(Fun _, _))
  | BinOp (op, UnOp(RecFun _, _), _)
  | BinOp (op, _, UnOp(RecFun _, _))
    when op = Eq || op = Neq || op = Lt || op = Gt || op = Leq || op = Geq ->
      raise (Invalid_argument "compare: functional value")

  (* Int == Int *)
  (* Eq / Neq *)
  | BinOp (Eq, Base (Int n1), Base (Int n2)) -> Some (Base (Bool (n1 = n2)))
  | BinOp (Neq, Base (Int n1), Base (Int n2)) -> Some (Base (Bool (n1 <> n2)))

  (* Lt / Gt / Leq / Geq *)
  | BinOp (Lt, Base (Int n1), Base (Int n2)) -> Some (Base (Bool (n1 < n2)))
  | BinOp (Gt, Base (Int n1), Base (Int n2)) -> Some (Base (Bool (n1 > n2)))
  | BinOp (Leq, Base (Int n1), Base (Int n2)) -> Some (Base (Bool (n1 <= n2)))
  | BinOp (Geq, Base (Int n1), Base (Int n2)) -> Some (Base (Bool (n1 >= n2)))

  (* Bool == Bool *)
  (* Eq / Neq *)
  | BinOp (Eq, Base (Bool b1), Base (Bool b2)) -> Some (Base (Bool (b1 = b2)))
  | BinOp (Neq, Base (Bool b1), Base (Bool b2)) -> Some (Base (Bool (b1 <> b2)))

  (* Lt / Gt / Leq / Geq *)
  | BinOp (Lt, Base (Bool b1), Base (Bool b2)) -> Some (Base (Bool (b1 < b2)))
  | BinOp (Gt, Base (Bool b1), Base (Bool b2)) -> Some (Base (Bool (b1 > b2)))
  | BinOp (Leq, Base (Bool b1), Base (Bool b2)) -> Some (Base (Bool (b1 <= b2)))
  | BinOp (Geq, Base (Bool b1), Base (Bool b2)) -> Some (Base (Bool (b1 >= b2)))

  (* Unit == Unit *)
  (* Eq / Neq *)
  | BinOp (Eq, Base Unit, Base Unit) -> Some (Base (Bool true))
  | BinOp (Neq, Base Unit, Base Unit) -> Some (Base (Bool false))

  (* Lt / Gt / Leq / Geq *)
  | BinOp (Lt, Base Unit, Base Unit) -> Some (Base (Bool (false)))
  | BinOp (Gt, Base Unit, Base Unit) -> Some (Base (Bool (false)))
  | BinOp (Leq, Base Unit, Base Unit) -> Some (Base (Bool (true)))
  | BinOp (Geq, Base Unit, Base Unit) -> Some (Base (Bool (true)))

  (* Pair == Pair *)
  | BinOp (Eq, BinOp (Pair, a1, b1), BinOp (Pair, a2, b2)) ->
    Some (BinOp (And, BinOp (Eq, a1, a2), BinOp (Eq, b1, b2)))

  | BinOp (Neq, BinOp (Pair, a1, b1), BinOp (Pair, a2, b2)) ->
    Some (UnOp (Not, BinOp (And, BinOp (Eq, a1, a2), BinOp (Eq, b1, b2))))

  (* List == List *)
  | BinOp (Eq, Base Nil, Base Nil) -> Some (Base (Bool true))
  | BinOp (Eq, Base Nil, BinOp (Cons, _, _)) -> Some (Base (Bool false))
  | BinOp (Eq, BinOp (Cons, _, _), Base Nil) -> Some (Base (Bool false))
  | BinOp (Eq, BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)) ->
    Some (BinOp (And, BinOp (Eq, h1, h2), BinOp (Eq, t1, t2)))

  (* List != List *)
  | BinOp (Neq, Base Nil, Base Nil) -> Some (Base (Bool false))
  | BinOp (Neq, Base Nil, BinOp (Cons, _, _)) -> Some (Base (Bool true))
  | BinOp (Neq, BinOp (Cons, _, _), Base Nil) -> Some (Base (Bool true))
  | BinOp (Neq, BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)) ->
    Some (UnOp (Not, BinOp (And, BinOp (Eq, h1, h2), BinOp (Eq, t1, t2))))

  (* List < List *)
  | BinOp (Lt, Base Nil, Base Nil) -> Some (Base (Bool false))
  | BinOp (Lt, Base Nil, BinOp (Cons, _, _)) -> Some (Base (Bool true))
  | BinOp (Lt, BinOp (Cons, _, _), Base Nil) -> Some (Base (Bool false))
  | BinOp (Lt, BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)) ->
    (* step to: Lt(h1,h2) || (Eq(h1,h2) && Lt(t1,t2)) *)
    Some (BinOp (Or,
                 BinOp (Lt, h1, h2),
                 BinOp (And, BinOp (Eq, h1, h2), BinOp (Lt, t1, t2))))

 (* List > List *)
  | BinOp (Gt, Base Nil, Base Nil) -> Some (Base (Bool false))
  | BinOp (Gt, Base Nil, BinOp (Cons, _, _)) -> Some (Base (Bool false))
  | BinOp (Gt, BinOp (Cons, _, _), Base Nil) -> Some (Base (Bool true))
  | BinOp (Gt, BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)) ->
    (* step to: Gt(h1,h2) || (Eq(h1,h2) && Gt(t1,t2)) *)
    Some (BinOp (Or,
                 BinOp (Gt, h1, h2),
                 BinOp (And, BinOp (Eq, h1, h2), BinOp (Gt, t1, t2))))

  (* List <= List *)
  | BinOp (Leq, Base Nil, Base Nil) -> Some (Base (Bool false))
  | BinOp (Leq, Base Nil, BinOp (Cons, _, _)) -> Some (Base (Bool false))
  | BinOp (Leq, BinOp (Cons, _, _), Base Nil) -> Some (Base (Bool true))
  | BinOp (Leq, BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)) ->
    (* step to: Leq(h1,h2) || (Eq(h1,h2) && Leq(t1,t2)) *)
    Some (BinOp (Or,
                 BinOp (Leq, h1, h2),
                 BinOp (And, BinOp (Eq, h1, h2), BinOp (Leq, t1, t2))))

  (* List >= List *)
  | BinOp (Geq, Base Nil, Base Nil) -> Some (Base (Bool false))
  | BinOp (Geq, Base Nil, BinOp (Cons, _, _)) -> Some (Base (Bool false))
  | BinOp (Geq, BinOp (Cons, _, _), Base Nil) -> Some (Base (Bool true))
  | BinOp (Geq, BinOp (Cons, h1, t1), BinOp (Cons, h2, t2)) ->
    (* step to: Geq(h1,h2) || (Eq(h1,h2) && Geq(t1,t2)) *)
    Some (BinOp (Or,
                 BinOp (Geq, h1, h2),
                 BinOp (And, BinOp (Eq, h1, h2), BinOp (Geq, t1, t2))))

  (* | BinOp (Eq, Base _, Base _) | BinOp (Neq, Base _, Base _) ->
      failwith "Cannot compare values of different types" *)

  (* Short-circuiting And/Or *)
  | BinOp (And, Base (Bool true), e2) -> Some e2
  | BinOp (And, Base (Bool false), _) -> Some (Base (Bool false))
  | BinOp (Or, Base (Bool true), _) -> Some (Base (Bool true))
  | BinOp (Or, Base (Bool false), e2) -> Some e2

  (* Function application *)
  | BinOp (App, UnOp (Fun x, body), v2) when is_value v2 -> Some (subst x v2 body)
  | BinOp (App, UnOp (RecFun (f, x), body), v2) when is_value v2 ->
    let fun_val: Exp.ast = UnOp (RecFun (f, x), body) in
    let body' = subst f fun_val body in
    let body'' = subst x v2 body' in
    Some body''
    (* Some (BinOp (App, UnOp (Fun x, body'), v2)) *)

  | BinOp (App, e1, e2) ->
    begin
      match step e2 with
      | Some e2' -> Some (BinOp (App, e1, e2'))
      | None ->
        match step e1 with
        | Some e1' -> Some (BinOp (App, e1', e2))
        | None -> None
    end

  (* Let binding *)
  | BinOp (Let x, v1, e2) when is_value v1 -> Some (subst x v1 e2)
  | BinOp (Let x, e1, e2) ->
    begin
      match step e1 with 
      | Some e1' -> Some (BinOp (Let x, e1', e2)) 
      | None -> None
    end

  (* LetRec binding *)
  | BinOp (LetRec (f, x), body, e2) -> 
    let fun_val: Exp.ast = UnOp (RecFun (f, x), body) in
    Some (subst f fun_val e2)

  (* Pair / Cons *)
  | BinOp (Pair, e1, e2) ->
    begin
      match step e2 with
      | Some e2' -> Some (BinOp (Pair, e1, e2'))
      | None ->
        match step e1 with
        | Some e1' -> Some (BinOp (Pair, e1', e2))
        | None -> None
    end
  
  | BinOp (Cons, e1, e2) ->
    begin
      match step e2 with
      | Some e2' -> Some (BinOp (Cons, e1, e2'))
      | None ->
        match step e1 with
        | Some e1' -> Some (BinOp (Cons, e1', e2))
        | None -> None
     end

  (* MatchP *)
  | BinOp (MatchP (x, y), BinOp (Pair, v1, v2), e2) when is_value v1 && is_value v2 ->
      let e' = subst x v1 (subst y v2 e2) in
      Some e'
  | BinOp (MatchP (x, y), e1, e2) ->
    begin  
      match step e2 with 
      | Some e2' -> Some (BinOp (MatchP (x, y), e1, e2')) 
      | None -> 
        match step e1 with 
        |Some e1' -> Some (BinOp (MatchP (x, y), e1', e2)) 
        | None -> None 
    end

  (* Generic binary operator fallback: step e1 first, then e2 *)
  | BinOp (op, e1, e2) ->
    begin
      match step e2 with
      | Some e2' -> Some (BinOp (op, e1, e2'))
      | None ->
        match step e1 with
        | Some e1' -> Some (BinOp (op, e1', e2))
        | None -> None 
    end
  
  (* Trinary operators *)

  (* If-then-else *)
  | TrinOp (Cond, Base (Bool true), e2, _) -> Some e2
  | TrinOp (Cond, Base (Bool false), _, e3) -> Some e3
  | TrinOp (Cond, e1, e2, e3) ->
    begin
      match step e1 with 
      | Some e1' -> Some (TrinOp (Cond, e1', e2, e3))
      | None ->
        match step e2 with 
        | Some e2' -> Some (TrinOp (Cond, e1, e2', e3))
        | None ->
          match step e3 with 
          | Some e3' -> Some (TrinOp (Cond, e1, e2, e3'))
          | None -> None
    end

  (* MatchL *)
  | TrinOp (MatchL _, Base Nil, e2, _) -> Some e2
  | TrinOp (MatchL (x, xs), BinOp (Cons, v1, v2), _, e3) when is_value v1 && is_value v2 ->
    let e' = subst x v1 (subst xs v2 e3) in
    Some e'
  | TrinOp (MatchL (x, xs), e1, e2, e3) ->
    begin
      match step e3 with 
      | Some e3' -> Some (TrinOp (MatchL (x, xs), e1, e2, e3'))
      | None ->
        match step e2 with 
        | Some e2' -> Some (TrinOp (MatchL (x, xs), e1, e2', e3))
        | None ->
          match step e1 with 
          | Some e1' -> Some (TrinOp (MatchL (x, xs), e1', e2, e3))
          | None -> None 
    end

  (* Default: no step *)
  | _ -> None

(*
 * eval : Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: eval e |-*-> v which is a value in accordance evaluation rules. 
 *          This function may alternatively loop forever if no value can be reached, or it may throw an exception if an exceptional case arises.
 * James Bui
 *)
let rec eval (e : Exp.ast) : Exp.ast =
  match step e with
  | Some e' -> eval e'
  | None -> e