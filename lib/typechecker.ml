(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui *)
(* 
 * unify: (Type.ty * Type.ty) list -> (int * Type.ty) list option
 * REQUIRES: A list of pairs of types. Each pair is an equality constraint.
 * ENSURES: unify typeList do the unification process:
 *             1. If the occurs-check fails on some constraint, then unification fails.
 *             2. If some constraint mismatches type constructors, then unification fails.
 *             3. If the constraint C(t1, t2) = C(t3, t4), exists, then this constaint can be replaced by t1 = t3 and t2 = t4.
 *             4. If the constraint a = a exists, it can just be removed.
 *             5. If the constraint a = t for some type variable a, then a should be replaced with t everywhere in the remaining constraints.
 *          Return a unifier or None if NWT.
 * Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui
 *)
 let unify (typeList: (Type.ty * Type.ty) list) : (int * Type.ty) list option =
  (*
   * updateH: int -> Type.ty -> Type.ty -> Type.ty
   * ENSURES: Do the replace process on step 5.
   *)
  let rec updateH (id: int) (t: Type.ty) (t': Type.ty) : Type.ty =
    match t' with
    | Var x -> if x = id then t else Var x
    | List inner -> List (updateH id t inner)
    | Pair (a, b) -> Pair (updateH id t a, updateH id t b)
    | Fun (a, b) -> Fun (updateH id t a, updateH id t b)
    | Int | Bool | Unit -> t'
  in
  (*
   * occurs: int -> Type.ty -> bool
   * ENSURES: Do the occurs-check process.
   *)
  let rec occurs (id: int) (t: Type.ty) : bool =
    match t with
    | Var x -> x = id
    | List inner -> occurs id inner
    | Pair (a, b) | Fun (a, b) -> occurs id a || occurs id b
    | Int | Bool | Unit -> false
  in
  (*
   * reduce: (int * Type.ty) list -> (int * Type.ty) list
   * ENSURES: Minimalize the unifier.
   *)
  let reduce (sol:(int * Type.ty) list): (int * Type.ty) list =
    List.fold_right(fun (x, t) acc -> if List.mem_assoc x acc then acc else (x, t)::acc) sol []
  in
  (*
   * unifyH: (Type.ty * Type.ty) -> (int * Type.ty) list -> (int * Type.ty) list option
   * ENSURES: Recursively do the unify process.
   *)
  let rec unifyH (typeList: (Type.ty * Type.ty) list) (sol:(int * Type.ty) list) : (int * Type.ty) list  option=
    match typeList with 
    | [] -> Some sol
    | (Int, Int)::xs | (Bool, Bool)::xs | (Unit, Unit)::xs -> unifyH xs sol
    | (List (a), List (b))::xs -> unifyH ((a, b)::xs) sol
    | (Pair (a1, a2), Pair (b1, b2))::xs | (Fun (a1, a2), Fun (b1, b2))::xs -> unifyH ((a1, b1)::(a2, b2)::xs) sol
    | (Var x, Var y)::xs when x = y -> unifyH xs sol
    | (Var x, t)::xs | (t, Var x)::xs ->
        if occurs x t then None
        else
          let updatedList = xs |> List.map (fun (a, b) -> (updateH x t a, updateH x t b)) in
          let updatedSol = sol |> List.map (fun (id, ty) -> (id, updateH x t ty)) in
          unifyH updatedList ((x, t)::updatedSol)
    | (_, _)::_ -> None
  in 
  match unifyH typeList [] with 
  | None -> None
  | Some(sol) -> Some (reduce sol)

(*
 * infer: Exp.ast -> Type.ty option
 * REQUIRES: true
 * ENSURES: infer tree = Some t if tree has type t (monomorphic typing, no let-polymorphism),
 *          None if tree is not well typed (this includes unbound variables).
 *)
exception Unbound

let infer (tree: Exp.ast) : Type.ty option =
  let counter = ref 0 in
  let fresh () : Type.ty = (counter := !counter + 1; Type.Var !counter) in
  let constraints : (Type.ty * Type.ty) list ref = ref [] in
  let eq (a: Type.ty) (b: Type.ty) : unit = constraints := (a, b) :: !constraints in

  (* gen env e: the type (a type variable or a type) of e under env, adding constraints *)
  let rec gen (env: (string * Type.ty) list) (e: Exp.ast) : Type.ty =
    match e with
    | Exp.Base (Exp.Var x) ->
      begin match List.assoc_opt x env with
        | Some t -> t
        | None -> raise Unbound
      end
    | Exp.Base (Exp.Int _) -> Type.Int
    | Exp.Base (Exp.Bool _) -> Type.Bool
    | Exp.Base Exp.Unit -> Type.Unit
    | Exp.Base Exp.Nil -> Type.List (fresh ())

    | Exp.UnOp (Exp.Not, e1) ->
      eq (gen env e1) Type.Bool; Type.Bool
    | Exp.UnOp (Exp.Neg, e1) ->
      eq (gen env e1) Type.Int; Type.Int
    | Exp.UnOp (Exp.Fun x, body) ->
      let a = fresh () in
      let tb = gen ((x, a) :: env) body in
      Type.Fun (a, tb)
    | Exp.UnOp (Exp.RecFun (f, x), body) ->
      let a = fresh () in
      let r = fresh () in
      let tb = gen ((f, Type.Fun (a, r)) :: (x, a) :: env) body in
      eq tb r;
      Type.Fun (a, r)

    | Exp.BinOp ((Exp.Add | Exp.Sub | Exp.Mul | Exp.Div), e1, e2) ->
      eq (gen env e1) Type.Int; eq (gen env e2) Type.Int; Type.Int
    | Exp.BinOp ((Exp.Eq | Exp.Neq | Exp.Geq | Exp.Leq | Exp.Gt | Exp.Lt), e1, e2) ->
      let t1 = gen env e1 in
      let t2 = gen env e2 in
      eq t1 t2; Type.Bool
    | Exp.BinOp ((Exp.And | Exp.Or), e1, e2) ->
      eq (gen env e1) Type.Bool; eq (gen env e2) Type.Bool; Type.Bool
    | Exp.BinOp (Exp.App, e1, e2) ->
      let t1 = gen env e1 in
      let t2 = gen env e2 in
      let r = fresh () in
      eq t1 (Type.Fun (t2, r)); r
    | Exp.BinOp (Exp.Cons, e1, e2) ->
      let t1 = gen env e1 in
      let t2 = gen env e2 in
      eq t2 (Type.List t1); Type.List t1
    | Exp.BinOp (Exp.Pair, e1, e2) ->
      let t1 = gen env e1 in
      let t2 = gen env e2 in
      Type.Pair (t1, t2)
    | Exp.BinOp (Exp.MatchP (x, y), e1, e2) ->
      let a = fresh () in
      let b = fresh () in
      eq (gen env e1) (Type.Pair (a, b));
      gen ((x, a) :: (y, b) :: env) e2
    | Exp.BinOp (Exp.Let x, e1, e2) ->
      let t1 = gen env e1 in
      gen ((x, t1) :: env) e2
    | Exp.BinOp (Exp.LetRec (f, x), e1, e2) ->
      let a = fresh () in
      let r = fresh () in
      let ft = Type.Fun (a, r) in
      let tb = gen ((f, ft) :: (x, a) :: env) e1 in
      eq tb r;
      gen ((f, ft) :: env) e2

    | Exp.TrinOp (Exp.Cond, e1, e2, e3) ->
      eq (gen env e1) Type.Bool;
      let t2 = gen env e2 in
      let t3 = gen env e3 in
      eq t2 t3; t2
    | Exp.TrinOp (Exp.MatchL (x, xs), e1, e2, e3) ->
      let a = fresh () in
      eq (gen env e1) (Type.List a);
      let t2 = gen env e2 in
      let t3 = gen ((x, a) :: (xs, Type.List a) :: env) e3 in
      eq t2 t3; t2
  in

  (* apply the unifier to a type *)
  let rec apply (sol: (int * Type.ty) list) (t: Type.ty) : Type.ty =
    match t with
    | Type.Var i ->
      begin match List.assoc_opt i sol with
        | Some t' -> apply sol t'
        | None -> t
      end
    | Type.List a -> Type.List (apply sol a)
    | Type.Pair (a, b) -> Type.Pair (apply sol a, apply sol b)
    | Type.Fun (a, b) -> Type.Fun (apply sol a, apply sol b)
    | Type.Int | Type.Bool | Type.Unit -> t
  in

  match gen [] tree with
  | exception Unbound -> None
  | t ->
    begin match unify (List.rev !constraints) with
      | None -> None
      | Some sol -> Some (apply sol t)
    end
