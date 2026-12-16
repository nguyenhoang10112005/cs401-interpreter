(*Hoa Nguyen*)
{
  open Parser
}

let digit = ['0'-'9']
let nat = digit+
let num = nat | ('-' nat)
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




{
    open Parser
}

let digit = ['0'-'9']
let nat = digit+
let num = nat | ('-' nat)
let whitespace = (' ' | '\t' | '\n' | '\r')
let lower = ['a'-'z']
let upper = ['A'-'Z']
let letter = lower | upper
let variable = (lower | '_') (letter | digit | '_' | "'")*

rule tokenize = parse
    (* Arithmetic operators *)
    | "+" { PLUS }
    | "*" { TIMES }
    | "-" { MINUS }
    | "/" { DIVIDE }

    (* Parentheses and delimiters *)
    | "(" { LPAREN }
    | ")" { RPAREN }
    | "[" { LBRACK }
    | "]" { RBRACK }
    | "," { COMMA }

    (* Bindings and functions *)
    | "let" { LET }
    | "in" { IN }
    | "rec" { REC }
    | "fun" { FUN }
    | "->" { ARROW }

    (* Pattern matching *)
    | "match" { MATCH }
    | "with" { WITH }
    | "|" { BAR }
    | "::" { CONS }

    (* Conditional expressions *)
    | "if" { IF }
    | "then" { THEN }
    | "else" { ELSE }

    (* Boolean expressions *)
    | "true" { TRUE }
    | "false" { FALSE }
    | "not" { NOT }
    | "&&" { AND }
    | "||" { OR }

    (* Comparison operators *)
    | "=" { EQ }
    | "<>" { NEQ }
    | ">" { GT }
    | "<" { LT }
    | ">=" { GEQ }
    | "<=" { LEQ }

    (* Numbers and variables *)
    | num { INT (lexbuf |> Lexing.lexeme |> int_of_string) }
    | variable { IDENT (Lexing.lexeme lexbuf) }

    | whitespace { tokenize lexbuf }
    | eof { EOF }
    | _ as c { failwith ("unexpected character: " ^ (Char.escaped c)) }