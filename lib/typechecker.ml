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
 * Kien Le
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
 * ENSURES: infer tree -> Some t:ty is the type of tree, None if tree is NWT.
 * Kien Le
 *)
let infer (tree: Exp.ast) : Type.ty option =
  let r = ref 0 in
  let get () = (r := !r + 1; !r) in

  (*
   * astTyping: Exp.ast ->
   *            (int * string) list ->
   *            (int * Exp.ast) list ->
   *            (string * int) list ->
   *            (Interpreter.Type.ty * Interpreter.Type.ty) list ->
   *            int
   *            * (int * string) list
   *            * (int * Exp.ast) list
   *            * (string * int) list
   *            * (Interpreter.Type.ty * Interpreter.Type.ty) list
   * ENSURES: astTyping tree [] [] [] [] -> id of the current expression
   *                                        varID: list of every variable's ID
   *                                        expID: list of every expression's ID
   *                                        env: the current environment of the expression
   *                                        typeList: the list of constraints for unification process
   *)
  let rec astTyping (tree: Exp.ast)
    (varID: (int * string) list)
    (expID: (int * Exp.ast) list)
    (env: (string * int) list)
    (typeList: (Type.ty * Type.ty) list)
    : int * (int * string) list * (int * Exp.ast) list * (string * int) list * (Type.ty * Type.ty) list =

    let addVar (id: int) (s: string) (env: (string * int) list) : (string * int) list =
      (s, id) :: List.remove_assoc s env
    in

    let findVar (s: string) (env: (string * int) list) : int option =
      try Some (List.assoc s env)
      with Not_found -> None
    in
    
    let baseTyping (x: Exp.base) (varID: (int * string) list) (expID: (int * Exp.ast) list) (env: (string * int) list) (typeList: (Type.ty * Type.ty) list) 
    : int * (int * string) list * (int * Exp.ast) list * (string * int) list * (Type.ty * Type.ty) list =
      match x with
      | Var s ->
        let id = get () in
        begin
        match findVar s env with
          | Some existing_id ->
            let typeList' : (Type.ty * Type.ty) list = (Var(id), Var(existing_id)) :: typeList in
            id, varID, expID, env, typeList'
          | None -> failwith ("Unbound value " ^ s)
            (* let varID' = (id, s) :: varID in
            let env' = addVar id s env in
            id, varID', expID, env', typeList *)
        end
      | Int _ ->
        let id = get () in
        let typeList' : (Type.ty * Type.ty) list = (Var(id), Int) :: typeList in
        id, varID, expID, env, typeList'
      | Bool _ ->
        let id = get () in
        let typeList' : (Type.ty * Type.ty) list = (Var(id), Bool) :: typeList in
        id, varID, expID, env, typeList'
      | Unit ->
        let id = get () in
        let typeList' : (Type.ty * Type.ty) list = (Var(id), Unit) :: typeList in
        id, varID, expID, env, typeList'
      | Nil ->
        let id = get () in
        let list_ty : Type.ty = List (Var(id)) in
        let typeList' : (Type.ty * Type.ty) list = (list_ty, list_ty) :: typeList in
        id, varID, expID, env, typeList'
    in

    let unOpTyping (x: Exp.unOp) (tree1: Exp.ast) (varID: (int * string) list) (expID: (int * Exp.ast) list) (env: (string * int) list) (typeList: (Type.ty * Type.ty) list) 
    : int * (int * string) list * (int * Exp.ast) list * (string * int) list * (Type.ty * Type.ty) list =
      match x with
      | Not ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Bool) :: (Var(id), Bool) :: typeList' in
        id, varID', expID', env', typeList'
      | Neg ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Int) :: (Var(id), Int) :: typeList' in
        id, varID', expID', env', typeList'
      | Fun s ->
        let id = get () in
        let s_id = get () in
        let varID' = (s_id, s) :: varID in
        let env' = addVar s_id s env in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID' expID env' typeList in
        let typeList' : (Type.ty * Type.ty) list = (Var(id), Fun(Var(s_id), Var(tree1_id))) :: typeList' in
        id, varID', expID', env', typeList'
      | RecFun (s1, s2) ->
        let id = get () in
        let s1_id = get () in
        let s2_id = get () in
        let varID' = (s1_id, s1) :: (s2_id, s2) :: varID in
        let env' = addVar s1_id s1 env in
        let env' = addVar s2_id s2 env' in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID' expID env' typeList in
        let func_ty: Type.ty = Fun(Var(s2_id), Var(tree1_id)) in
        let typeList' : (Type.ty * Type.ty) list = (Var(s1_id), func_ty) :: (Var(id), func_ty) :: typeList' in
        id, varID', expID', env', typeList'
    in

    let binOpTyping (x: Exp.binOp) (tree1: Exp.ast) (tree2: Exp.ast) (varID: (int * string) list) (expID: (int * Exp.ast) list) (env: (string * int) list) (typeList: (Type.ty * Type.ty) list) 
    : int * (int * string) list * (int * Exp.ast) list * (string * int) list * (Type.ty * Type.ty) list =
      match x with
      | Add | Sub | Mul | Div ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Int)::(Var(tree2_id), Int)::(Var(id), Int)::typeList' in
        id, varID', expID', env',typeList'
      | Eq | Neq | Geq | Leq | Gt | Lt ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Var(tree2_id))::(Var(id), Bool)::typeList' in 
        id, varID', expID', env', typeList'
      | And | Or ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Bool)::(Var(tree2_id), Bool)::(Var(id), Bool)::typeList' in 
        id, varID', expID', env', typeList'
      | App ->
        let id = get () in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID expID env typeList in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Fun(Var(tree2_id), Var(id)))::typeList' in
        id, varID', expID', env', typeList'
      | Cons ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let list_ty : Type.ty = List(Var(tree1_id)) in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree2_id), list_ty)::(Var(id), list_ty)::typeList' in
        id, varID', expID', env', typeList'
      | Pair ->
        let id = get () in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID expID env typeList in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(id), Pair(Var(tree1_id), Var(tree2_id)))::typeList' in
        id, varID', expID', env', typeList'
      | MatchP (s1, s2) ->
        let id = get () in
        let s1_id = get () in
        let s2_id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let varID' = (s1_id, s1) :: (s2_id, s2) :: varID' in
        let env' = addVar s1_id s1 env' in
        let env' = addVar s2_id s2 env' in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Pair(Var(s1_id), Var(s2_id)))::(Var(id), Var(tree2_id))::typeList' in
        id, varID', expID', env', typeList'
      | Let s ->
        let id = get () in
        let s_id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let varID' = (s_id, s) :: varID' in
        let env' = addVar s_id s env' in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list= (Var(id), Var(tree2_id))::(Var(s_id), Var(tree1_id))::typeList' in
        id, varID', expID', env', typeList'
      | LetRec (s1, s2) ->
        let id = get () in
        let s1_id = get () in
        let s2_id = get () in
        let varID' = (s1_id, s1) :: (s2_id, s2) :: varID in
        let env' = addVar s1_id s1 env in
        let env' = addVar s2_id s2 env' in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID' expID env' typeList in
        let func_ty : Type.ty = Fun(Var(s2_id), Var(tree1_id)) in
        let env' = addVar s1_id s1 env' in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(s1_id), func_ty) :: (Var(id), Var(tree2_id)) :: typeList' in
        id, varID', expID', env', typeList'
    in

    let trinOpTyping (x: Exp.trinOp) (tree1: Exp.ast) (tree2: Exp.ast) (tree3: Exp.ast) (varID: (int * string) list) (expID: (int * Exp.ast) list) (env: (string * int) list) (typeList: (Type.ty * Type.ty) list) 
    : int * (int * string) list * (int * Exp.ast) list * (string * int) list * (Type.ty * Type.ty) list =
      match x with
      | Cond ->
        let id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let tree3_id, varID', expID', env', typeList' = astTyping tree3 varID' expID' env' typeList' in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), Bool) :: (Var(tree2_id), Var(tree3_id)) :: (Var(id), Var(tree2_id)) :: (Var(id), Var(tree3_id)) :: typeList' in
        id, varID', expID', env', typeList'
    
      | MatchL (s1, s2) ->
        let id = get () in
        let s1_id = get () in
        let s2_id = get () in
        let tree1_id, varID', expID', env', typeList' = astTyping tree1 varID expID env typeList in
        let varID' = (s1_id, s1) :: (s2_id, s2) :: varID' in
        let env' = addVar s1_id s1 env' in
        let env' = addVar s2_id s2 env' in
        let tree2_id, varID', expID', env', typeList' = astTyping tree2 varID' expID' env' typeList' in
        let tree3_id, varID', expID', env', typeList' = astTyping tree3 varID' expID' env' typeList' in
        let list_ty : Type.ty = List(Var(s1_id)) in
        let typeList' : (Type.ty * Type.ty) list = (Var(tree1_id), list_ty) :: (Var(s2_id), list_ty) :: (Var(tree2_id), Var(tree3_id)) :: (Var(id), Var(tree2_id)) :: typeList' in
        id, varID', expID', env', typeList'
    in
    match tree with
    | Base x -> 
      let id = get () in
      let expID': (int * Exp.ast) list = (id, tree)::expID in
      let x_id, varID', expID', env', typeList' = baseTyping x varID expID' env typeList in
      let typeList': (Type.ty * Type.ty) list = (Var(id), Var(x_id))::typeList' in
      id, varID', expID', env', typeList'
    | UnOp (x, t1) ->
      let id = get () in
      let expID': (int * Exp.ast) list = (id, tree)::expID in
      let id1 = get () in
      let expID': (int * Exp.ast) list = (id1, t1)::expID' in
      let x_id, varID', expID', env', typeList' = unOpTyping x t1 varID expID' env typeList in
      let typeList': (Type.ty * Type.ty) list = (Var(id), Var(x_id))::typeList' in
      id, varID', expID', env', typeList'
    | BinOp (x, t1, t2) ->
      let id = get () in
      let expID': (int * Exp.ast) list = (id, tree)::expID in
      let id1 = get () in
      let expID': (int * Exp.ast) list = (id1, t1)::expID' in
      let id2 = get () in
      let expID': (int * Exp.ast) list = (id2, t2)::expID' in
      let x_id, varID', expID', env', typeList' = binOpTyping x t1 t2 varID expID' env typeList in
      let typeList': (Type.ty * Type.ty) list = (Var(id), Var(x_id))::typeList' in
      id, varID', expID', env', typeList'
    | TrinOp (x, t1, t2, t3) ->
      let id = get () in
      let expID': (int * Exp.ast) list = (id, tree)::expID in
      let id1 = get () in
      let expID': (int * Exp.ast) list = (id1, t1)::expID' in
      let id2 = get () in
      let expID': (int * Exp.ast) list = (id2, t2)::expID' in
      let id3 = get () in
      let expID': (int * Exp.ast) list = (id3, t3)::expID' in
      let x_id, varID', expID', env', typeList' = trinOpTyping x t1 t2 t3 varID expID' env typeList in
      let typeList': (Type.ty * Type.ty) list = (Var(id), Var(x_id))::typeList' in
      id, varID', expID', env', typeList'
  in
  let tree_id, _, _, _, typeList = astTyping tree [] [] [] [] in
  match unify typeList with
  | None -> None
  | Some typing -> Some (List.assoc tree_id typing)