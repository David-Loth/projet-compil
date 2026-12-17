
(* Analyseur lexical pour mini-Turtle *)

{
  open Parser

  (* exception à lever pour signaler une erreur lexicale *)
  exception Lexing_error of string

  (* note : penser à appeler la fonction Lexing.new_line
     à chaque retour chariot (caractère '\n') *)

  let parse_int s= 
    String.replace_all ~sub:"_" ~by:"" s

}

rule token = parse
  | [' ' '\t']+ { token lexbuf }
  | '\n' { Lexing.new_line lexbuf; token lexbuf }
  | "//" { commentline lexbuf }
  | "break" { BREAK }
  | "continue" { CONTINUE }
  | "and" { AND }
  | "const" { CONST }
  | "defer" { DEFER }
  | "else" { ELSE }
  | "fn" { FN }
  | "if" { IF }
  | "or" { OR }
  | "pub" { PUB }
  | "return" { RETURN }
  | "unreachable" { UNREACHABLE }
  | "var" { VAR }
  | "while" { WHILE }
  | "false" {FALSE}
  | "true" {TRUE}
  | "-"? "0x" ['0'-'9' 'a'-'f' 'A'-'F'] ['0'-'9' 'a'-'f' 'A'-'F' '_']* as i { INT (parse_int i) }
  | "-"? ['0'-'9'] ['0'-'9' '_']* as i { INT (parse_int i) }
  | "\"" { STRING (raw_string lexbuf) }
  | "+" { ADD }
  | "-" { SUB }
  | "*" { MULT }
  | "(" { OPEN_PARENTHESIS }
  | ")" { CLOSED_PARENTHESIS }
  | "," { COMMA }
  | "{" { OPEN_BRACKET }
  | "}" { CLOSED_BRACKET }
  | "==" { EQUALS }
  | "!=" { NOTEQUALS }
  | "<=" { LTE }
  | ">=" { GTE }
  | "=" { ASSIGN }
  | "!" { NOT }
  | "<" { LT }
  | ">" { GT }
  | ":" { COLON }
  | "." { POINT }
  | "_" { UNDERSCORE }
  | "std.debug.print" { PRINT }
  | ['a'-'z' 'A'-'Z' '_'] ['a'-'z' 'A'-'Z' '_' '0'-'9']* as name { IDENT name }
  | "@" ['a'-'z' 'A'-'Z' '_'] ['a'-'z' 'A'-'Z' '_' '0'-'9']* as name { BUILTIN (String.drop_first 1 name) }
  | ";" { END_LINE }
  | eof { EOF }
  | _ { raise (Lexing_error "Charactère/Format non reconnu") }

and commentline = parse
  | "\n" { Lexing.new_line lexbuf; token lexbuf }
  | _ { commentline lexbuf }
  | eof {EOF}

and raw_string = parse
  |"\n" {raise (Lexing_error "Retour à la ligne dans une initialisation de string")}
  |"\\n" {"\n"^(raw_string lexbuf)}
  |"\"" {""}

  |"\\\"" {"\""^(raw_string lexbuf)}
  |"\\\\" {"\\"^(raw_string lexbuf)} 
  |"\\t" {"\t"^(raw_string lexbuf)} 
  |"\\" (_ as c) {raise (Lexing_error ("Sequence d'échappement non reconnue: "^(String.make 1 c)))}
  |_ as c {(String.make 1 c)^(raw_string lexbuf)}
