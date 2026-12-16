let rec binom n = fun k ->
  if k = 0 then 1
  else
    if k > n then 0
    else
      let n1 = binom (n - 1) (k - 1) in
      let n2 = binom (n - 1) k in
      n1 + n2
in binom 5 2
