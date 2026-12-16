let rec fib n =
  if n <= 1 then n
  else
    let n1 = fib (n - 1) in
    let n2 = fib (n - 2) in
    n1 + n2
in fib 10
