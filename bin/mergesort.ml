let rec merge l1 = fun l2 ->
  match l1 with
  | [] -> l2
  | x1::xs1 ->
    match l2 with
    | [] -> l1
    | x2::xs2 ->
      if x1 <= x2 then
        x1 :: (merge xs1 l2)
      else
        x2 :: merge l1 xs2
      in
let rec split lst =
  let rec aux l = fun acc1 -> fun acc2 ->
    match l with
    | [] -> (acc1, acc2)
    | x::xs -> aux xs (acc2) (x::acc1)
  in aux lst [] [] 

in
let rec mergeSort lst =
  match lst with
  | [] -> lst
  | x::xs -> 
    match xs with
    | [] -> lst
    | y::ys ->     
    let left = (fun x -> match x with (a,b) -> a) (split lst) in
    let right = (fun x -> match x with (a,b) -> b) (split lst) in
    merge (mergeSort left) (mergeSort right)
in
mergeSort (1::2::1::3::5::7::-1::[])