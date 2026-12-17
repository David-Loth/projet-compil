
/* Analyseur syntaxique pour mini-Turtle */

%{
  open Ast
  exception Parsing_error of string
%}

/* Déclaration des tokens */

%token EOF END_LINE
%token ADD SUB MULT OPEN_PARENTHESIS CLOSED_PARENTHESIS
%token EQUALS NOTEQUALS GT GTE LT LTE COLON POINT UNDERSCORE
%token BREAK CONTINUE AND CONST DEFER ELSE FN IF OR PUB RETURN UNREACHABLE VAR WHILE NOT ASSIGN PRINT
%token FALSE TRUE
%token <string> INT
%token CLOSED_BRACKET OPEN_BRACKET COMMA
%token <string> IDENT
%token <string> STRING
%token <string> BUILTIN
 
/* Priorités et associativités des tokens */

%left OR 
%left AND
%nonassoc EQUALS NOTEQUALS GT GTE LT LTE
%left ADD SUB
%left MULT
%nonassoc NOT

/* Point d'entrée de la grammaire */
%start file

/* Type des valeurs renvoyées par l'analyseur syntaxique */
%type <Ast.program> file

%%

/* Règles de grammaire */


file:
  |std; d = definitions; {d}

std:
  |CONST; std_name=IDENT; ASSIGN; f_name=BUILTIN; OPEN_PARENTHESIS; p_name=STRING; CLOSED_PARENTHESIS; END_LINE 
    {if ((String.equal std_name "std")&&(String.equal f_name "import")&&(String.equal p_name "std")) then
      () else raise (Parsing_error ("std import required "^std_name^" "^p_name^" "^f_name))}

definitions:
  |f=fundef; rest=definitions {f::rest}
  |EOF {[]}

fundef:
  |PUB; FN; name=IDENT; OPEN_PARENTHESIS; params=params; type_name=IDENT; OPEN_BRACKET; body=block 
    {{public=true; name=name; type_name=type_name; formals=params; body=body; pos=$loc(params)}}
  |FN; name=IDENT; OPEN_PARENTHESIS; params=params; type_name=IDENT; OPEN_BRACKET; body=block 
    {{public=false; name=name; type_name=type_name; formals=params; body=body; pos=$loc(params)}}

params:
  |name=IDENT; COLON; type_name=IDENT; CLOSED_PARENTHESIS {[(Named name,type_name)]} 
  |name=IDENT; COLON; type_name=IDENT; COMMA; rest=params {(Named name,type_name)::rest}
  |UNDERSCORE; COLON; type_name=IDENT; CLOSED_PARENTHESIS {[(Unnamed,type_name)]} 
  |UNDERSCORE; COLON; type_name=IDENT; COMMA; rest=params {(Unnamed,type_name)::rest}
  |CLOSED_PARENTHESIS {[]}

block:
  |CLOSED_BRACKET {[]}
  |st=stmt; rest=block {(st,$loc(st))::rest}
  |OPEN_BRACKET; b=block; rest=block {b@rest}

stmt:
  |e=expr; END_LINE {Sexpr e}
  |RETURN; e=expr; END_LINE {Sreturn e}
  |RETURN; END_LINE {Sexit}
  |VAR; s=IDENT; COLON; t=IDENT; ASSIGN; e=expr; END_LINE {Sdefine (Avar, s, t, e)}
  |CONST; s=IDENT; COLON; t=IDENT; ASSIGN; e=expr; END_LINE {Sdefine (Aconst, s, t, e)}
  |IF; OPEN_PARENTHESIS; e=expr; CLOSED_PARENTHESIS; OPEN_BRACKET; b=block {Sif (e, b, [])}
  |IF; OPEN_PARENTHESIS; e=expr; CLOSED_PARENTHESIS; OPEN_BRACKET; b=block; ELSE; s=stmt {Sif (e, b, [(s,$loc(s))])}
  |IF; OPEN_PARENTHESIS; e=expr; CLOSED_PARENTHESIS; OPEN_BRACKET; b1=block; ELSE; OPEN_BRACKET; b2=block {Sif (e, b1, b2)}
  |WHILE; OPEN_PARENTHESIS; e=expr; CLOSED_PARENTHESIS; OPEN_BRACKET; b=block {Swhile (e, b)}
  |BREAK; END_LINE {Sbreak}
  |CONTINUE; END_LINE {Scontinue}
  |DEFER; s=stmt {Sdefer [(s,$loc)]}
  |DEFER; OPEN_BRACKET; b=block {Sdefer b}
  |s=IDENT; ASSIGN; e=expr; END_LINE {Sassign (Named s, e)}
  |UNDERSCORE; ASSIGN; e=expr; END_LINE {Sassign (Unnamed, e)}
  |PRINT; OPEN_PARENTHESIS; s=STRING; COMMA; POINT; OPEN_BRACKET; p=set; CLOSED_PARENTHESIS; END_LINE {Sprint (s, p)}

set:
  |CLOSED_BRACKET {[]}
  |e=expr; CLOSED_BRACKET {[e]} 
  |e=expr; COMMA; rest=set {e::rest} 
  

expr:
  | i=INT { Econst i }
  | s=IDENT { Evar (Named s) }
  | FALSE {Ebool false}
  | TRUE {Ebool true}
  | UNREACHABLE { Eunreachable }
  | NOT; e=expr { Ebinop (Equals, e, Ebool false) }
  | SUB; e=expr { Eminus e }
  | e1=expr; EQUALS; e2=expr { Ebinop (Equals, e1, e2) }
  | e1=expr; NOTEQUALS; e2=expr { Ebinop (Notequals, e1, e2) }
  | e1=expr; LT; e2=expr { Ebinop (Lt, e1, e2) }
  | e1=expr; LTE; e2=expr { Ebinop (Lte, e1, e2) }
  | e1=expr; GT; e2=expr { Ebinop (Gt, e1, e2) }
  | e1=expr; GTE; e2=expr { Ebinop (Gte, e1, e2) }
  | e1=expr; ADD; e2=expr { Ebinop (Add, e1, e2) }
  | e1=expr; SUB; e2=expr { Ebinop (Sub, e1, e2) }
  | e1=expr; MULT; e2=expr { Ebinop (Mult, e1, e2) }
  | e1=expr; AND; e2=expr { Ebinop (And, e1, e2) }
  | e1=expr; OR; e2=expr { Ebinop (Or, e1, e2) }
  | f=IDENT; OPEN_PARENTHESIS; p=args { Ecall (Fnotbuiltin f, p) }
  | f=BUILTIN; OPEN_PARENTHESIS; p=args { Ecall (Fbuiltin f, p) }
  | OPEN_PARENTHESIS; e=expr; CLOSED_PARENTHESIS { e }

args:
  |CLOSED_PARENTHESIS {[]}
  |e=expr; CLOSED_PARENTHESIS {[e]} 
  |e=expr; COMMA; rest=args {e::rest} 






