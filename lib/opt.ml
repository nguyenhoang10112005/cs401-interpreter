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
 * constProp : Exp.ast -> Exp.ast
 * REQUIRES: true
 * ENSURES: constProp performs constant propagation optimization
 * Son Nguyen
 *)
let rec constProp (exp : Exp.ast) : Exp.ast = 
  match exp with 
  (* Base *)
  | Exp.Base b -> exp

  (* UnOp of unOp * ast *)
  | Exp.UnOp (unOp, ast) ->
    begin
      let optAst = constProp ast in
      match unOp with
      | Exp.Not -> 
      begin
        match optAst with 
        | Exp.Base (Exp.Bool b) -> 
          let optb = not b in 
          Exp.Base (Exp.Bool optb)
        | _ -> Exp.UnOp (unOp, optAst)
      end
    
      | Exp.Neg -> 
      begin
        match optAst with
        | Exp.Base (Exp.Int i) -> 
          let opti = -i in 
          Exp.Base (Exp.Int opti)
        | _ -> Exp.UnOp (unOp, optAst)
      end
    
      | _ -> Exp.UnOp (unOp, optAst)
    end
  
  (* BinOp of binOp * ast * ast *)
  | Exp.BinOp (binOp, ast1, ast2) ->
    begin
      let optAst1 = constProp ast1 in 
      let optAst2 = constProp ast2 in
      match binOp with
      (* Add *)
      | Exp.Add -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let i3 = i1 + i2 in 
          Exp.Base (Exp.Int i3)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2)
      end

      (* Sub *)
      | Exp.Sub -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let i3 = i1 - i2 in 
          Exp.Base (Exp.Int i3)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2) 
      end

      (* Mul *)
      | Exp.Mul -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let i3 = i1 * i2 in 
          Exp.Base (Exp.Int i3)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2)
      end

      (* Div *)
      | Exp.Div -> 
      begin
        match (optAst1, optAst2) with
      | (_, Exp.Base (Exp.Int 0)) -> Exp. BinOp(binOp, optAst1, optAst2) (* dvide by 0 *)
      | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> let i3 = i1 mod i2 in Exp.Base (Exp.Int i3)
      | _ -> Exp.BinOp (binOp, optAst1, optAst2)
      end

      (* Eq *)
      | Exp.Eq ->
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> let ret = i1 = i2 in Exp.Base (Exp.Bool ret)
        | (Exp.Base (Exp.Bool i1), Exp.Base (Exp.Bool i2)) -> let ret = i1 = i2 in Exp.Base (Exp.Bool ret)
        | (Exp.Base (Exp.Unit), Exp.Base (Exp.Unit)) -> Exp.Base (Exp.Bool true)
        | (Exp.Base (Exp.Nil), Exp.Base (Exp.Nil)) -> Exp.Base (Exp.Bool true)
        | (Exp.BinOp (Exp.Cons, h1, t1), Exp.BinOp (Exp.Cons, h2, t2))->
          let head_eq = constProp (Exp.BinOp (Exp.Eq, h1, h2)) in
          let tail_eq = constProp (Exp.BinOp (Exp.Eq, t1, t2)) in
          begin
            match (head_eq, tail_eq) with
            | (Exp.Base (Exp.Bool true), Exp.Base (Exp.Bool true))-> Exp.Base (Exp.Bool true)
            | _ -> Exp.Base (Exp.Bool false) 
          end
        | (Exp.BinOp (Exp.Pair, a1, b1), Exp.BinOp (Exp.Pair, a2, b2)) ->
          let eq1 = constProp (Exp.BinOp (Exp.Eq, a1, a2)) in
          let eq2 = constProp (Exp.BinOp (Exp.Eq, b1, b2)) in
          begin
            match (eq1, eq2) with
            | (Exp.Base (Exp.Bool true), Exp.Base (Exp.Bool true)) -> Exp.Base (Exp.Bool true)
            | _ -> Exp.Base (Exp.Bool false)
          end
        | _ -> Exp.BinOp (binOp, optAst1, optAst2) 
      end

      (* Neq *)
      | Exp.Neq -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let ret = i1 <> i2 in 
          Exp.Base (Exp.Bool ret)
        | (Exp.Base (Exp.Bool i1), Exp.Base (Exp.Bool i2)) -> 
          let ret = i1 <> i2 in 
          Exp.Base (Exp.Bool ret)
        | (Exp.Base (Exp.Unit), Exp.Base (Exp.Unit)) -> Exp.Base (Exp.Bool false)
        | (Exp.Base (Exp.Nil), Exp.Base (Exp.Nil)) -> Exp.Base (Exp.Bool false)
        | (Exp.BinOp (Exp.Cons, h1, t1), Exp.BinOp (Exp.Cons, h2, t2))->
          let head_eq = constProp (Exp.BinOp (Exp.Eq, h1, h2)) in
          let tail_eq = constProp (Exp.BinOp (Exp.Eq, t1, t2)) in
          begin  
            match (head_eq, tail_eq) with
            | (Exp.Base (Exp.Bool true), Exp.Base (Exp.Bool true))-> Exp.Base (Exp.Bool false)
            | _ -> Exp.Base (Exp.Bool true)
          end
        | (Exp.BinOp (Exp.Pair, a1, b1), Exp.BinOp (Exp.Pair, a2, b2)) ->
          let eq1 = constProp (Exp.BinOp (Exp.Eq, a1, a2)) in
          let eq2 = constProp (Exp.BinOp (Exp.Eq, b1, b2)) in
          begin
            match (eq1, eq2) with
            | (Exp.Base (Exp.Bool true), Exp.Base (Exp.Bool true)) -> Exp.Base (Exp.Bool false)
            | _ -> Exp.Base (Exp.Bool true) 
          end
        | _ -> Exp.BinOp (binOp, optAst1, optAst2) 
      end

      (* Geq *)
      | Exp.Geq -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let ret = i1 >= i2 in 
          Exp.Base (Exp.Bool ret)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2) 
      end

      (* Geq *)
      | Exp.Leq -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let ret = i1 <= i2 in
          Exp.Base (Exp.Bool ret)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2)
      end

      (* Gt *)
      | Exp.Gt -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let ret = i1 > i2 in
          Exp.Base (Exp.Bool ret)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2)
      end

      (* Lt *)
      | Exp.Lt -> 
      begin
        match (optAst1, optAst2) with
        | (Exp.Base (Exp.Int i1), Exp.Base (Exp.Int i2)) -> 
          let ret = i1 < i2 in
          Exp.Base (Exp.Bool ret)
        | _ -> Exp.BinOp (binOp, optAst1, optAst2)
      end

      (* And *)
      | Exp.And -> 
        begin
          match (optAst1, optAst2) with
          | (_, Exp.Base (Exp.Bool false)) -> Exp.Base (Exp.Bool false)
          | (Exp.Base (Exp.Bool false), _) -> Exp.Base (Exp.Bool false)
          | (Exp.Base (Exp.Bool i1), Exp.Base (Exp.Bool i2)) -> 
            let ret = i1 && i2 in 
            Exp.Base (Exp.Bool ret)
          | (_, Exp.Base (Exp.Bool true)) -> optAst1
          | (Exp.Base (Exp.Bool true), _) -> optAst2
          | _ -> Exp.BinOp (binOp, optAst1, optAst2)
        end
    
      (* Or *)
      | Exp.Or -> 
        begin
          match (optAst1, optAst2) with
          | (_, Exp.Base (Exp.Bool true)) -> Exp.Base (Exp.Bool true)
          | (Exp.Base (Exp.Bool true), _) -> Exp.Base (Exp.Bool true)
          | (Exp.Base (Exp.Bool i1), Exp.Base (Exp.Bool i2)) -> 
            let ret = i1 || i2 in 
            Exp.Base (Exp.Bool ret)
          | (_, Exp.Base (Exp.Bool false)) -> optAst1
          | (Exp.Base (Exp.Bool false), _) -> optAst2
          | _ -> Exp.BinOp (binOp, optAst1, optAst2)
        end

      (* MatchP *)
      | Exp.MatchP (x, y) ->
        begin
          match optAst1 with
          | Exp.BinOp (Exp.Pair, Exp.Base v1, Exp.Base v2) ->
              constProp (subst x (Exp.Base v1) (subst y (Exp.Base v2) optAst2))
          | _ -> Exp.BinOp (binOp, optAst1, optAst2)
        end

      (* Let *)
      | Exp.Let (x) ->
        begin
          match optAst1 with
          |Exp.Base(v1) -> (subst x optAst1 optAst2) |> constProp
          | _ -> Exp.BinOp (binOp, optAst1, optAst2)
        end
      
      (* LetRec*)
      | Exp.LetRec (f, x) -> Exp.BinOp (binOp, optAst1, optAst2)

      | _ -> Exp.BinOp (binOp, optAst1, optAst2)
    end

  (* TrinOp of trinOp * ast * ast * ast *)
  | Exp.TrinOp (trin, a1, a2, a3) -> 
    let optA1 = constProp a1 in
    let optA2 = constProp a2 in
    let optA3 = constProp a3 in 
    match trin with
    | Exp.MatchL (x1, x2) -> exp (* todo *)
    | Exp.Cond ->
      match optA1 with 
      | Exp.Base (Exp.Bool true) -> optA2
      | Exp.Base (Exp.Bool false) -> optA3
      | _ -> Exp.TrinOp(trin, optA1, optA2, optA3)
      
(* no optimizing at current level, recursively called optimizing: Fun, RecFun, App, Cons, Pair *)
    

      