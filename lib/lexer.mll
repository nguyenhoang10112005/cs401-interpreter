(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui *)
{
  open Parser
}

let digit = ['0'-'9']
let nat = digit+
let num = nat
let whitespace = [' ' '\t' '\n' '\r']
let lowercase = ['a'-'z']
let uppercase = ['A'-'Z']
let letter = lowercase | uppercase
let ident = ('_' | lowercase) (letter | digit | '_' | "'")*

rule tokenize = parse
  | "+" { PLUS }
  | "*" { TIMES }
  | "-" { MINUS }
  | "/" { DIVIDE }
  | "(" { LPAREN }
  | ")" { RPAREN }
  | "let" { LET }
  | "in" { IN }
  | "fun" { FUN }
  | "->" { ARROW }
  | "match" { MATCH }
  | "with" { WITH }
  | "::" { CONS }
  | "[" { LBRACK }
  | "]" { RBRACK }
  | "|" { BAR }
  | "," { COMMA }
  | "=" { EQ }
  | "if" { IF } 
  | "then" { THEN }
  | "else" { ELSE }
  | "true" { TRUE }
  | "false" { FALSE }
  | "not" { NOT }
  | "<>" { NEQ }
  | ">" { GT }
  | "<" { LT }
  | ">=" { GEQ }
  | "<=" { LEQ }
  | "||" { OR }
  | "&&" { AND }
  | "rec" { REC }
  | num { INT (Lexing.lexeme lexbuf |> int_of_string) }
  | ident { IDENT (Lexing.lexeme lexbuf) }
  | whitespace { tokenize lexbuf }  (* skip whitespace and keep reading *)
  | eof { EOF }
  | _ as c { failwith ("unexpected character: " ^ (Char.escaped c)) }

