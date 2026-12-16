(* Son Nguyen *)
%{
    open Exp
%}

%token LET IN FUN MATCH WITH ARROW CONS LPAREN RPAREN LBRACK RBRACK BAR COMMA
%token <int> INT 
%token <string> IDENT
%token PLUS TIMES DIVIDE MINUS 
%token IF THEN ELSE REC TRUE FALSE NOT EQ NEQ GEQ LEQ GT LT AND OR
%token EOF

%start <ast>parse
%%

parse:
        | a=exp0; EOF; { a }
    ;

(* function abstraction, let binding, pattern matching, conditional branching *)
exp0:
        | LET; x = IDENT; EQ; e2 = exp0; IN; e3 = exp0 { BinOp (Let x, e2, e3) } (* let x = e in e *)
        | FUN; x = IDENT; ARROW; e = exp0 { UnOp (Fun x, e)} (* fun x -> e *)
        | REC; FUN; f = IDENT; x = IDENT; ARROW; e = exp0 { UnOp (RecFun (f, x), e)}
        | LET; REC; f = IDENT; x = IDENT; EQ; e1 = exp0; IN; e2 = exp0 { BinOp (LetRec (f, x), e1, e2 )} (* let rec x x = e in e *)
        | IF; e1 = exp0; THEN; e2 = exp0; ELSE; e3 = exp0 { TrinOp (Cond, e1, e2, e3) }
        | MATCH; e1 = exp0; WITH; LPAREN; x1 = IDENT; COMMA; x2 = IDENT; RPAREN; ARROW; e2 = exp0 { BinOp (MatchP (x1, x2), e1, e2) }
        | MATCH; e1 = exp0; WITH; BAR; LPAREN; x1 = IDENT; COMMA; x2 = IDENT; RPAREN; ARROW; e2 = exp0 { BinOp (MatchP (x1, x2), e1, e2)}
        | MATCH; e1 = exp0; WITH; LBRACK; RBRACK; ARROW; e2 = exp0; BAR; x1 = IDENT; CONS; x2 = IDENT; ARROW; e3 = exp0 { TrinOp (MatchL (x1, x2), e1, e2, e3)} 
        | MATCH; e1 = exp0; WITH; BAR; LBRACK; RBRACK; ARROW; e2 = exp0; BAR; x1 = IDENT; CONS; x2 = IDENT; ARROW; e3 = exp0 { TrinOp (MatchL (x1, x2), e1, e2, e3)}
        | MATCH; e1 = exp0; WITH; x1 = IDENT; CONS; x2 = IDENT; ARROW; e2 = exp0; BAR; LBRACK; RBRACK; ARROW; e3 = exp0 { TrinOp (MatchL (x1, x2), e1, e3, e2)}
        | MATCH; e1 = exp0; WITH; BAR; x1 = IDENT; CONS; x2 = IDENT; ARROW; e2 = exp0; BAR; LBRACK; RBRACK; ARROW; e3 = exp0 { TrinOp (MatchL (x1, x2), e1, e3, e2)}
        | e = exp1 { e }
        ;

(* logical or, right assoc *)
exp1: 
        | e1 = exp2; OR; e2 = exp1 { BinOp (Or, e1, e2) }
        | e = exp2 { e }
        ;

(* logical and, right assoc *)
exp2:
        | e1 = exp3; AND; e2 = exp2 { BinOp (And, e1, e2) }
        | e = exp3 { e }
        ;

(* comparisons, left assoc *)
exp3:
        | e1 = exp3; EQ; e2 = exp4 { BinOp (Eq, e1, e2) }
        | e1 = exp3; NEQ; e2 = exp4 { BinOp (Neq, e1, e2) }
        | e1 = exp3; GEQ; e2 = exp4 { BinOp (Geq, e1, e2) }
        | e1 = exp3; LEQ; e2 = exp4 { BinOp (Leq, e1, e2) }
        | e1 = exp3; GT; e2 = exp4 { BinOp (Gt, e1, e2) }
        | e1 = exp3; LT; e2 = exp4 { BinOp (Lt, e1, e2) }
        | e = exp4 { e }
        ;
        

(* list cons, right *)
exp4:
        | e1 = exp5; CONS; e2 = exp4 { BinOp (Cons, e1, e2) }
        | e = exp5 { e }
        ;

(* +, -, left *)
exp5:
        | a = exp5; PLUS; b = exp6 { BinOp (Add, a, b) }
        | a = exp5; MINUS; b = exp6 { BinOp (Sub, a, b) }
        | a = exp6; { a }
        ;

(* *, /, left *)
exp6:
        | a = exp6; TIMES; b = exp7 { BinOp (Mul, a, b) }
        | a = exp6; DIVIDE; b = exp7 { BinOp (Div, a, b) }
        | a = exp7; { a }
        ;

(* negation *)
exp7:
        | MINUS; e = exp8 { UnOp (Neg, e) } 
        | e = exp8 { e }
        ;

(* function application and logical negation, left *)
exp8:  
        | e1 = exp8; e2 = exp9 { BinOp (App, e1, e2) } (* e e *)
        | NOT; e = exp9 { UnOp (Not, e) } 
        | e = exp9 { e }
        ;

exp9:
        | n = INT; { Base (Int n) } 
        | x = IDENT { Base (Var x) }
        | FALSE { Base (Bool false) }
        | TRUE { Base (Bool true) }
        | LBRACK; RBRACK { Base (Nil) }
        | LPAREN; RPAREN { Base (Unit) }
        | LPAREN; e1 = exp0; COMMA; e2 = exp0; RPAREN { BinOp (Pair, e1, e2) }
        | LPAREN; a = exp0; RPAREN { a }
        ;