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
in

let rec quicksort  xs =
  match xs with
  | [] -> []
  | x::xs' ->
    let split = pivotSplit x xs' in
    match split with
    | (left, right) ->
      let left_sorted = quicksort left in
      let right_sorted = quicksort right in
      let with_pivot = list_concat left_sorted (x :: []) in
      list_concat with_pivot right_sorted
in
quicksort (1::2::1::3::5::7::-1::[])
