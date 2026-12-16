(* Fichier principal de l'interprète mini-Turtle *)

open Format
open Lexing
open Typing

(* Option de compilation, pour s'arrêter à l'issue du parser *)
let parse_only = ref false
let type_only = ref false

(* Nom du fichier source *)
let ifile = ref ""

let set_file f s = f := s

(* Les options du compilateur que l'on affiche avec --help *)
let options =
  [("--parse-only", Arg.Set parse_only, 
   "  Pour ne faire uniquement que la phase d'analyse syntaxique")]@
   [("--type-only", Arg.Set type_only, 
   "  Pour ne faire que la phase d'analyse syntaxique et de typage")]

let usage = "usage: main [option] file.zig"

(* localise une erreur en indiquant la ligne et la colonne *)
let localisation pos =
  let l = pos.pos_lnum in
  let c = pos.pos_cnum - pos.pos_bol + 1 in
  eprintf "File \"%s\", line %d, characters %d-%d:\n" !ifile l (c-1) c

let () =
  (* Parsing de la ligne de commande *)
  Arg.parse options (set_file ifile) usage;

  (* On vérifie que le nom du fichier source a bien été indiqué *)
  if !ifile="" then begin eprintf "Aucun fichier à compiler\n@?"; exit 1 end;

  (* Ce fichier doit avoir l'extension .zig *)
  if not (Filename.check_suffix !ifile ".zig") then begin
    eprintf "Le fichier d'entrée doit avoir l'extension .zig\n@?";
    Arg.usage options usage;
    exit 1
  end;

  (* Ouverture du fichier source en lecture *)
  let f = open_in !ifile in

  (* Création d'un tampon d'analyse lexicale *)
  let buf = Lexing.from_channel f in


  let program=
    try
      (* Parsing: la fonction  Parser.prog transforme le tampon lexical en un
        arbre de syntaxe abstraite si aucune erreur (lexicale ou syntaxique)
        n'est détectée.
        La fonction Lexer.token est utilisée par Parser.prog pour obtenir
        le prochain token. *)
      let prog = Parser.file Lexer.token buf in
      close_in f;

      (* On s'arrête ici si on ne veut faire que le parsing *)
      if !parse_only then
        exit 0
      else
        prog
    with
      | Lexer.Lexing_error c ->
    (* Erreur lexicale. On récupère sa position absolue et
      on la convertit en numéro de ligne *)
    localisation (Lexing.lexeme_start_p buf);
    eprintf "Erreur lexicale: %s@." c;
    exit 1
      | Parser.Error ->
    (* Erreur syntaxique. On récupère sa position absolue et on la
      convertit en numéro de ligne *)
    localisation (Lexing.lexeme_start_p buf);
    eprintf "Erreur syntaxique@.";
    exit 1

  in
  if not !parse_only then
    try
      let _=type_programme program in
      exit 0
    with Typing.Error s ->
      eprintf "File %s, %s\n\n" !ifile s;
      exit 1
  else
    exit 0

