let rec list_concat l1 =
  fun l2 ->
    match l1 with
    | [] -> l2
    | x::xs -> x :: (list_concat xs l2)
  in
    let rec pivotSplit p =
      fun xs ->
        match xs with
        | [] -> ([] , [])
        | x::xs' ->
          let rest = pivotSplit p xs' in
          match rest with
          | (left, right) ->
            if x < p then
              (x :: left, right)
            else
              (left, x :: right)
    
in list_concat (1::2::3::[]) (2::3::4::[])