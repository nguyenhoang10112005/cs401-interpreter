/* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui */
%{
    open Exp
%}

%token LET IN FUN MATCH WITH ARROW CONS LPAREN RPAREN LBRACK RBRACK BAR COMMA
%token <int> INT
%token <string> IDENT
%token PLUS TIMES DIVIDE MINUS
%token IF THEN ELSE REC TRUE FALSE NOT EQ NEQ GEQ LEQ GT LT AND OR
%token EOF

/* Lowest precedence first. let/fun/if/match extend as far right as possible,
   exactly like OCaml, so they may appear as the right operand of an operator. */
%nonassoc IN ARROW ELSE
%right OR
%right AND
%left EQ NEQ GEQ LEQ GT LT
%right CONS
%left PLUS MINUS
%left TIMES DIVIDE

%start <ast> parse
%%

parse:
        | e = exp; EOF { e }
    ;

exp:
        | LET; x = IDENT; EQ; e1 = exp; IN; e2 = exp { BinOp (Let x, e1, e2) }
        | LET; REC; f = IDENT; x = IDENT; EQ; e1 = exp; IN; e2 = exp { BinOp (LetRec (f, x), e1, e2) }
        | FUN; x = IDENT; ARROW; e = exp { UnOp (Fun x, e) }
        | IF; e1 = exp; THEN; e2 = exp; ELSE; e3 = exp { TrinOp (Cond, e1, e2, e3) }
        | MATCH; e1 = exp; WITH; ioption(BAR); LPAREN; x = IDENT; COMMA; y = IDENT; RPAREN; ARROW; e2 = exp
            { BinOp (MatchP (x, y), e1, e2) }
        | MATCH; e1 = exp; WITH; ioption(BAR); LBRACK; RBRACK; ARROW; e2 = exp; BAR; x = IDENT; CONS; xs = IDENT; ARROW; e3 = exp
            { TrinOp (MatchL (x, xs), e1, e2, e3) }
        | MATCH; e1 = exp; WITH; ioption(BAR); x = IDENT; CONS; xs = IDENT; ARROW; e3 = exp; BAR; LBRACK; RBRACK; ARROW; e2 = exp
            { TrinOp (MatchL (x, xs), e1, e2, e3) }
        | e1 = exp; OR; e2 = exp { BinOp (Or, e1, e2) }
        | e1 = exp; AND; e2 = exp { BinOp (And, e1, e2) }
        | e1 = exp; EQ; e2 = exp { BinOp (Eq, e1, e2) }
        | e1 = exp; NEQ; e2 = exp { BinOp (Neq, e1, e2) }
        | e1 = exp; GEQ; e2 = exp { BinOp (Geq, e1, e2) }
        | e1 = exp; LEQ; e2 = exp { BinOp (Leq, e1, e2) }
        | e1 = exp; GT; e2 = exp { BinOp (Gt, e1, e2) }
        | e1 = exp; LT; e2 = exp { BinOp (Lt, e1, e2) }
        | e1 = exp; CONS; e2 = exp { BinOp (Cons, e1, e2) }
        | e1 = exp; PLUS; e2 = exp { BinOp (Add, e1, e2) }
        | e1 = exp; MINUS; e2 = exp { BinOp (Sub, e1, e2) }
        | e1 = exp; TIMES; e2 = exp { BinOp (Mul, e1, e2) }
        | e1 = exp; DIVIDE; e2 = exp { BinOp (Div, e1, e2) }
        | e = unary { e }
        ;

/* unary minus: may be repeated ("- - 1"), binds tighter than * and / */
unary:
        | MINUS; e = unary { UnOp (Neg, e) }
        | e = app { e }
        ;

/* function application and logical negation, left associative */
app:
        | e1 = app; e2 = atom { BinOp (App, e1, e2) }
        | NOT; e = atom { UnOp (Not, e) }
        | e = atom { e }
        ;

atom:
        | n = INT { Base (Int n) }
        | x = IDENT { Base (Var x) }
        | FALSE { Base (Bool false) }
        | TRUE { Base (Bool true) }
        | LBRACK; RBRACK { Base Nil }
        | LPAREN; RPAREN { Base Unit }
        | LPAREN; e1 = exp; COMMA; e2 = exp; RPAREN { BinOp (Pair, e1, e2) }
        | LPAREN; e = exp; RPAREN { e }
        ;
