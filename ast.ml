open Lexing

(* expressions entières *)

type binop = Equals | Notequals | Lt| Lte | Gt | Gte | Add | Sub | Mult | And | Or

type funname= Fbuiltin of string | Fnotbuiltin of string (*Fbuiltin: fonction de base de zig, Fnotbuiltin: pas une fonction de base de zig*)

type ident =
  Unnamed | Named of string (*Unnamed : _ (comme en ocaml on peut nommer une variable _ si on compte pas l'utiliser)*)

type expr =
  | Ebool of bool
  | Econst of string 
  (*Les constantes sont toute des entiers mais je dois les conserver comme des strings parce que dans les tests il y a des entiers trop grands pour être sauvegardés sous forme d'int (qui sont censés échouer à l'exécution mais pas au parsing)*)
  (*Parfois ce sera sous forme hexadécimal parfois sous forme décimale, dans tout les cas il suffit de faire int_of_string et ça marchera*)
  | Evar   of ident (*nom de variable*)
  | Ebinop of binop * expr * expr 
  | Eminus of expr
  | Eunreachable
  | Ecall of funname*(expr list) (*appel à une fonction (nom de la fonction*parametres)*)

type assigntype = Avar | Aconst

(* instructions *)

type stmt =
  | Sexpr of expr (*⟨expr⟩ ;*)
  | Sexit (*return ;*)
  | Sreturn of expr (*return ⟨expr⟩ ;*)
  | Sdefine of assigntype*string*string*expr (*(var | const) ⟨ident⟩ : ⟨type⟩ = ⟨expr⟩ *)
  | Sif of expr*block*block (*if ( ⟨expr⟩ ) ⟨block⟩ ⟨else⟩?*)
  | Swhile of expr*block (*while ( ⟨expr⟩ ) ⟨block⟩*)
  | Sbreak (*break ;*)
  | Scontinue (*continue ;*)
  | Sdefer of block (*defer ⟨simple-stmt⟩*)
  | Sassign of ident*expr (*(_ | ⟨ident⟩) = ⟨expr⟩ ;*)
  | Sprint of string*(expr list) (*std . debug . print ( ⟨string⟩ , . { ⟨expr⟩⋆, } ) ;*)

(* définition de procédure *)

and block= (stmt*(position*position)) list

type param = ident*string


type def = {
  public  : bool;
  name    : string;
  type_name: string;
  formals : param list; (* arguments *)
  body    : block;
  pos:position*position }

(* programme *)

type program = def list



