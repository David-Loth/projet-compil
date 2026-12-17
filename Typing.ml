open Ast
type typ = Tvoid | Tnoreturn | Ti64 of (int64 option)| Tu64 of (int64 option) | Tint of (int64 option)| Tbool of (bool option)
open Lexing
open Format

type expr_type={expr:texpr; typ:typ;}
and
texpr =
  | Tebool of bool
  | Teconst of string 
  (*Les constantes sont toute des entiers mais je dois les conserver comme des strings parce que dans les tests il y a des entiers trop grands pour être sauvegardes sous forme d'int (qui sont censes echouer à l'execution mais pas au parsing)*)
  (*Parfois ce sera sous forme hexadecimal parfois sous forme decimale, dans tout les cas il suffit de faire int_of_string et ça marchera*)
  | Tevar   of ident (*nom de variable*)
  | Tebinop of binop * expr_type * expr_type 
  | Tminus of expr_type
  | Teunreachable
  | Tecall of funname*(expr_type list) (*appel à une fonction (nom de la fonction*parametres)*)

(* instructions *)

type stmt_type = {stmt: tstmt;typ: typ;}
and
tstmt =
  | Tsexpr of expr_type (*⟨expr⟩ ;*)
  | Tsexit (*return ;*)
  | Tsreturn of expr_type (*return ⟨expr⟩ ;*)
  | Tsdefine of assigntype*string*string*expr_type (*(var | const) ⟨ident⟩ : ⟨type⟩ = ⟨expr⟩ *)
  | Tsif of expr_type*(stmt_type list)*(stmt_type list) (*if ( ⟨expr⟩ ) ⟨block⟩ ⟨else⟩?*)
  | Tswhile of expr_type*(stmt_type list) (*while ( ⟨expr⟩ ) ⟨block⟩*)
  | Tsbreak (*break ;*)
  | Tscontinue (*continue ;*)
  | Tsdefer of stmt_type list (*defer ⟨simple-stmt⟩*)
  | Tsassign of ident*expr_type (*(_ | ⟨ident⟩) = ⟨expr⟩ ;*)
  | Tsprint of string*(expr_type list) (*std . debug . print ( ⟨string⟩ , . { ⟨expr⟩⋆, } ) ;*)

(* definition de procedure *)

type def_type = {
  tpublic  : bool;
  tname    : string;
  ttype_name: string;
  tformals : param list; (* arguments *)
  ttyped_body    : stmt_type list; }

(* programme *)

type program_type = def_type list


module Ntmap = Map.Make(String)

type deja_definies = Type of typ | Tfonction of typ*(typ list) | Touche_pas
type env = deja_definies Ntmap.t

type conditions = bool Ntmap.t
type condition_sur_expr = (bool*(position*position) )Ntmap.t

type condition_sur_stmt= {mustuse: (bool*(position*position)) Ntmap.t;mustassign:conditions;in_defer:bool;in_boucle:bool;t_return:typ}
exception Error of string

let inf (t1:typ) (t2:typ) : bool = match (t1,t2) with 
    |(Tint(_),Ti64(_))->true
    |(Tint(None),Tu64(_))->true
    |(Tint(Some x),Tu64(_)) when x>=Int64.zero->true
    |(Tint(_),Tu64(_))->raise (Error "typage : une expression de type u64 donne une évaluation patielle negative")
    |(Tnoreturn,_)->true
    |(Tvoid,Tvoid)->true
    |(Tbool(_),Tbool(_))->true
    |(Ti64(_),Ti64(_))->true
    |(Tu64(_),Tu64(_))->true
    |(Tint(_),Tint(_))->true
    |_->false

let union (t1:typ) (t2:typ) :typ = if inf t1 t2 then t2 else t1 

let num (t1:typ) (t2:typ) : bool = (inf (Tint(None)) t1)&&(inf (Tint(None)) t2)&&((inf t1 t2)||(inf t2 t1))

let is_const (t1:typ) : bool =match t1 with 
    |Tint(Some _)->true
    |Tu64(Some _)->true
    |Ti64(Some _)->true
    |Tbool(Some _)->true
    |_->false

let value (t1:typ) : int64=match t1 with
    |Tint(Some x)->x
    |Tu64(Some x)->x
    |Ti64(Some x)->x
    |_ ->raise (Error "typage : value, mauvaise raison")
let value_bool (t1:typ) : bool =match t1 with
    |Tbool(Some x)->x
    |_ ->raise (Error "typage : value_bool, mauvaise raison")


let is_bool (t1:typ) : bool=match t1 with
    |Tbool(_)->true
    |_->false

let put (x:int64) (t1:typ) : typ=match t1 with
    |Tint(_)->Tint(Some x)
    |Tu64(_)-> if x>=Int64.zero then
        Tu64(Some x)
        else raise (Error "typage : une expression de type u64 donne une évaluation patielle negative")
    |Ti64(_)->Ti64(Some x)
    |_ ->raise (Error "typage : put, mauvaise raison")

let failed = ref false

let localisation loc =
	if !failed = true then "" 
	else (failed :=true;
	let (pos_start,pos_end)=loc in
  let l = pos_start.pos_lnum in
  let c_start = pos_start.pos_cnum - pos_start.pos_bol in
	let c_end = pos_end.pos_cnum - pos_end.pos_bol in
	sprintf "line %d, characters %d-%d:\n" l c_start c_end)

let rec remplace_str (s:string) (l:string list) : string =match l with
    |[]->s
    |h::t ->remplace_str (String.replace_first ~sub:"{}" ~by:h s) t

let typ_to_str (t:typ) : string =match t with
    |Tvoid->"void"
    |Tnoreturn ->"noreturn"
    |Tint(_)->"int"
    |Ti64(_)->"i64"
    |Tu64(_)->"u64"
    |Tbool(_)->"bool"

let rec type_expr (e:expr) (env:env) (cd:condition_sur_expr) : (expr_type*condition_sur_expr)=
   match e with
    | Econst s 
            -> let nopt=Int64.of_string_opt s in
            (
            match nopt with
                |Some n ->
                    if n>=0L then ({expr=Teconst(s); typ=Tint(Some (n))},cd)
                    else  ({expr=Teconst(s); typ=Ti64(Some (n))},cd)
                |_ -> raise (Error (remplace_str "typage : la constante \" {} \" n'a pas pu etre lue comme un int" [s]))
            )
    | Ebool x 
            -> ({expr=Tebool(x) ; typ= Tbool(Some x)},cd)
    | Evar id 
    -> (
        match id with
        |Unnamed 
            -> raise (Error "typage : variable unnamed dans une expression")
        |Named x->
        match Ntmap.find_opt x env with
            | None 
            -> raise (Error (remplace_str "typage : variable \" {} \" non introduite" [x]) )
            | Some(Type(t)) 
            -> (
            match Ntmap.find_opt x cd with
                |Some ((_,loc))-> ({expr=Tevar id;typ=t}, Ntmap.add x (false,loc) cd)
                |_->raise (Error "typage : mauvaise raison 5")
            )
            | Some(Tfonction(_))
            -> raise (Error (remplace_str "typage : \" {} \" est utilisée comme variable mais typee comme une fonction " [x]) )
            | Some(Touche_pas)
            -> raise (Error (remplace_str "typage : on ne touche pas aux noms du compilateur. \" {} \" n'est pas frais" [x]) )
        )
    | Ebinop(op,e1,e2)->let (te1,cd1)=type_expr e1 env cd in let (te2,cd2)= type_expr e2 env cd1 in
        ( 
            match (te1,te2) with
        |(te1,te2) when (op=Add) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.add (value te1.typ )  (value te2.typ)) in ({expr=Teconst (Int64.to_string x);typ=put x (union te1.typ te2.typ) },cd2)
        |(te1,te2) when (op=Mult) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.mul (value te1.typ ) (value te2.typ) ) in ({expr=Teconst (Int64.to_string x);typ=put x (union te1.typ te2.typ) },cd2)
        |(te1,te2) when (op=Sub) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.sub (value te1.typ ) (value te2.typ) ) in ({expr=Teconst (Int64.to_string x);typ=put x (union te1.typ te2.typ) },cd2)
        |(te1,te2) when (op=Add || op=Sub || op=Mult) && ( num te1.typ te2.typ ) 
            -> ({expr=Tebinop(op,te1,te2);typ=union te1.typ te2.typ },cd2)
        |(_,_) when (op=Add || op=Sub || op=Mult) 
            -> raise (Error (remplace_str "typage : e1 {} e2 mais e1 de type {} et e2 de type {} alors qu'il devraient etre entiers et compatibles" [(match op with |Add->"+" |Sub->"/" |Mult->"*" |_-> raise (Error "mauvaise raison 1"));typ_to_str te1.typ;typ_to_str te2.typ] ) )
        |(te1,te2) when (op=Lt) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.compare (value te1.typ ) (value te2.typ))<0 in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Lte) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.compare (value te1.typ ) (value te2.typ)) <=0 in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Gt) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.compare (value te1.typ ) (value te2.typ))>0 in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Gte) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (Int64.compare (value te1.typ ) (value te2.typ))>=0 in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Lt || op=Lte || op=Gt || op=Gte) && ( num te1.typ te2.typ ) 
            -> ({expr=Tebinop(op,te1,te2);typ=Tbool(None) },cd2)
        |(_,_) when (op=Lt || op=Lte || op=Gt || op=Gte) 
            -> raise (Error (remplace_str "typage : e1 {} e2 mais e1 de type {} et e2 de type {} alors qu'il devraient etre entiers et compatibles" [(match op with |Gt->">" |Gte->">=" |Lt->"<" |Lte->"<=" |_-> raise (Error "mauvaise raison 2"));typ_to_str te1.typ;typ_to_str te2.typ] ))
        |(te1,te2) when (op=Equals) && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (value te1.typ ) = (value te2.typ) in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Notequals)  && ( num te1.typ te2.typ ) && (is_const te1.typ) && (is_const te2.typ)
            -> let x= (value te1.typ ) <> (value te2.typ) in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Equals) && (is_bool te1.typ) && (is_bool te2.typ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (value_bool te1.typ ) = (value_bool te2.typ) in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Notequals) && (is_bool te1.typ) && (is_bool te2.typ) && (is_const te1.typ) && (is_const te2.typ)
            -> let x= (value_bool te1.typ ) <> (value_bool te2.typ) in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Equals || op=Notequals) && ((num te1.typ te2.typ) || ((is_bool te1.typ) && (is_bool te2.typ)))
            -> ({expr=Tebinop(op,te1,te2);typ=Tbool(None)},cd2)
        |(_,_) when (op=Equals || op=Notequals)
            -> raise (Error (remplace_str "typage : e1 {} e2 mais e1 de type {} et e2 de type {} alors qu'il devraient etre entiers et compatibles ou booléens" [(match op with |Equals->"==" |Notequals->"!=" |_-> raise (Error "mauvaise raison 3"));typ_to_str te1.typ;typ_to_str te2.typ] ))
        |(te1,te2) when (op=And) && (is_bool te1.typ) && (is_bool te2.typ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (value_bool te1.typ ) && (value_bool te2.typ) in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=Or) && (is_bool te1.typ) && (is_bool te2.typ) && (is_const te1.typ) && (is_const te2.typ) 
            -> let x= (value_bool te1.typ ) || (value_bool te2.typ) in ({expr=Tebool(x);typ=Tbool(Some x) },cd2)
        |(te1,te2) when (op=And || op=Or) && ((is_bool te1.typ) && (is_bool te2.typ))
            -> ({expr=Tebinop(op,te1,te2);typ=Tbool(None)},cd2)
        |_
            -> raise (Error (remplace_str "typage : e1 {} e2 mais e1 de type {} et e2 de type {} alors qu'ils devraient etre booléens" [(match op with |And->"and" |Or->"or" |_-> raise (Error "mauvaise raison 4")); (typ_to_str te1.typ) ; (typ_to_str te2.typ)] )) 

            )
    | Eminus e ->(let (t1,cd1)=type_expr e env cd in match t1.typ with
        | Ti64 _->
            if is_const t1.typ then ({expr=Tminus t1;typ=Ti64(Some (Int64.sub Int64.zero (value t1.typ)))},cd1) 
            else ({expr=Tminus t1;typ=Ti64(None)},cd1) 
        | Tu64 _-> raise (Error "typage: -e avec e de type u64 mais les u64 ne sont pas signés, cette operation est illicite")
        | Tint _-> if is_const t1.typ then ({expr=Tminus t1;typ=Tint(Some ((Int64.sub Int64.zero (value t1.typ))))},cd1) 
            else ({expr=Tminus t1;typ=Tint(None)},cd1) 
        | _ -> raise (Error ( remplace_str "typage: -e avec e de type {} alors qu'il devrait etre int ou i64" [typ_to_str t1.typ])))
    | Eunreachable 
            -> ({expr=Teunreachable;typ=Tnoreturn},cd)
    | Ecall(fct,l)-> 
        let rec check nom liste_type liste_expr cd =match (liste_type,liste_expr) with
            |([],[])->([],cd)
            |([],_)->raise (Error (remplace_str "typage : plus d'arguments qu'attendus lors de l'application de la fonction {}" [nom]))
            |(_,[])->raise (Error (remplace_str "typage : moins d'arguments qu'attendus lors de l'application de la fonction {}" [nom]))
            |(t::l1,e::l2)->let (te,cd1)=type_expr e env cd in 
            if (inf te.typ t) then let (ans,cd2)=check nom l1 l2 cd1 in (te::(ans),cd2) else raise (Error (remplace_str "typage : argument de mauvais type, {} qui n'est pas inferieur à {} lors de l'application de la fonction {}" [typ_to_str te.typ;typ_to_str t;nom]))
        in match fct with
        | Fbuiltin ("divTrunc") 
            -> let (ans,cd1)=check "divTrunc" ([Ti64(None);Ti64(None)]) l cd in ({expr=Tecall(fct,ans);typ= Ti64(None)},cd1)
        | Fbuiltin ("rem") 
            -> let (ans,cd1)=check "rem" ([Ti64(None);Ti64(None)]) l cd in ({expr=Tecall(fct,ans);typ= Ti64(None)},cd1)
        | Fbuiltin(s)
            -> raise (Error (remplace_str "typage : la fonction builtin {} n'a pas ete reconnue" [s]))
        | Fnotbuiltin (s)
        -> match Ntmap.find_opt s env with
            |None 
            -> raise (Error ( remplace_str "typage : appel d'une fonction {} non introduite" [s]))
            |Some (Tfonction (t,ltype)) 
            -> let (ans,cd1)=check s ltype l cd in ({expr=Tecall(fct,ans);typ= t},cd1)
            | Some(Type(_))
            -> raise (Error ( remplace_str "typage : fonction {} typee comme une variable" [s]))
            | Some(Touche_pas)
            -> raise (Error ( remplace_str "typage : appel de la fonction {} mais ce nom est reservé au compilateur et n'est pas une fonction" [s]))
    

let cd_expr_to_stmt (cd1:condition_sur_expr) (cd2:condition_sur_stmt) : condition_sur_stmt={mustuse=cd1;mustassign=cd2.mustassign;in_defer=cd2.in_defer;in_boucle=cd2.in_boucle;t_return=cd2.t_return}
let rec  type_stmt_liste (block : block) (env:env) (cd:condition_sur_stmt) : (typ*(stmt_type list)*env*condition_sur_stmt) =match block with
    |[]->(Tvoid,[],env,cd)
    |u::[]->let (s,loc)=u in (try (let (ts,env1,cd1)=type_stmt s env cd loc in (ts.typ,[ts],env1,cd1)) with Error s -> raise (Error ((localisation loc)^s)))
    |u::l ->let (s,loc)=u in let (ts,env1,cd1)=try (type_stmt s env cd loc) with Error s -> raise (Error ((localisation loc)^s)) in 
    if ts.typ=Tvoid then let (t,ans,env2,cd2)=type_stmt_liste l env1 cd1 in (t,ts::ans,env2,cd2)
    else raise (Error "typage : bloc contenant un non-void avant la fin")

and type_stmt (s:stmt) (env:env) (cd:condition_sur_stmt) (loc:position*position) : (stmt_type*env*condition_sur_stmt) = match s with
    |Sif (e,the,els) -> 
        let (te,mustuse1)=type_expr e env cd.mustuse in 
        let (t1,tthe,_,cd2)=type_stmt_liste the env (cd_expr_to_stmt mustuse1 cd) in
        let (t2,tels,_,cd3)=type_stmt_liste els env cd2 in
        (
        match te.typ with
            |Tbool(_) when (inf t1 Tvoid)&&(inf t2 Tvoid)
                ->({stmt=Tsif(te,tthe,tels);typ=union t1 t2},env,cd3)      
            |Tbool(_)
                -> raise (Error (remplace_str "typage : if e then b1 else b2 mais b1 est de type {} et b2 de type {} alors qu'ils devraient etre tout deux de type void ou noreturn " [typ_to_str t1;typ_to_str t2]))
            |_  -> raise (Error (remplace_str "typage : if e then ... e est de type {} mais devrait etre booléen" [typ_to_str te.typ]))
        )
    |Swhile(e,b) -> let x=cd.in_boucle in
        let (te,mustuse1)=type_expr e env cd.mustuse in
        let cd1= {mustuse=mustuse1;mustassign=cd.mustassign;in_defer=cd.in_defer;in_boucle=true;t_return=cd.t_return} in
        let (t1,tb,_,cd2)=type_stmt_liste b env cd1 in
        let cd3= {mustuse=cd2.mustuse;mustassign=cd2.mustassign;in_defer=cd2.in_defer;in_boucle=x;t_return=cd2.t_return} in
        (
        match te.typ with
            |Tbool(_) when inf t1 Tvoid
                ->({stmt = Tswhile(te,tb);typ=Tvoid},env,cd3)
            |Tbool(_) 
                -> raise (Error (remplace_str "typage : while e do b, b est de type {} alors qu'il devrait etre void ou noreturn" [typ_to_str t1]))
            |_  -> raise (Error (remplace_str "typage : while e ... , e est de type {} mais devrait etre booléen" [typ_to_str te.typ]))
        )
    |Sassign(Unnamed,e) -> 
        let (te,mustuse1)=type_expr e env cd.mustuse in
        ({stmt=Tsassign(Unnamed,te);typ=Tvoid},env,cd_expr_to_stmt mustuse1 cd )
    |Sassign(Named(x),e) ->
        (
        match Ntmap.find_opt x env with
            | None 
                -> raise (Error "typage : mutee avant d'être definie")
            | Some(Type(t)) 
                -> (
                match Ntmap.find_opt x cd.mustassign with
                    |None-> raise (Error "typage : variable mutee alors qu'elle est const")
                    |Some(_) -> let (te,mustuse1)=type_expr e env cd.mustuse in
                    if inf te.typ t then
                         ({stmt=Tsassign(Named(x),te);typ=Tvoid},env,{mustuse=mustuse1;mustassign=Ntmap.add x false cd.mustassign;in_defer=cd.in_defer;in_boucle=cd.in_boucle;t_return=cd.t_return})
                    else raise (Error "typage : type assigne non coherent avec la definition prealable")
                    )
            | Some(Tfonction(_))
                -> raise (Error "typage : assigne une variable typee comme une fonction ")
            | Some(Touche_pas)
            -> raise (Error "typage : on ne touche pas aux noms du compilateur pour assigner")
        )
    |Sbreak->if cd.in_boucle then
                ({stmt=Tsbreak;typ=Tnoreturn},env,cd)
            else raise(Error "typage : break hors d'une boucle")
    |Scontinue ->if cd.in_boucle then
                ({stmt=Tscontinue;typ=Tnoreturn},env,cd)
            else raise(Error "typage : continue hors d'une boucle")
    |Sexit -> if cd.in_defer then
                raise(Error "typage : return dans un defer")
        else
            if cd.t_return=Tvoid then
                ({stmt=Tsexit;typ=Tnoreturn},env,cd)
            else
                raise (Error (remplace_str "typage : return; dans une instruction de type de sortie {} mais ce type devrait être void pour permettre return; " [typ_to_str cd.t_return]))
    |Sreturn (e) -> if cd.in_defer then
                raise(Error "typage : return e dans un defer")
        else
        let (te,mustuse1)=type_expr e env cd.mustuse in
        (
        match te.typ with 
            |Tnoreturn
                -> raise (Error "typage : on return une expression typee noreturn")
            |t when inf t cd.t_return
                -> ({stmt=Tsreturn(te);typ=Tnoreturn},env,cd_expr_to_stmt mustuse1 cd)
            |_
                -> raise (Error (remplace_str "typage : on return e de type {} dans une instruction de type de sortie {} mais le type de e devrait devrait etre inferieur au type de sortie" [typ_to_str te.typ;typ_to_str cd.t_return]))
        )
    |Sdefine(var_ou_cst,x,st,e)->
        (match Ntmap.find_opt x env with 
            |Some(_)
                ->raise (Error (remplace_str "typage : def {} =... mais le nom {} est deja utilisé" [x;x]))
            |None -> let t= (
                match st with
                |"void"->Tvoid
                |"bool"->Tbool(None)
                |"i64"->Ti64(None)
                |"u64"->Tu64(None)
                |"noreturn"->Tnoreturn 
                |"int"->raise (Error "typage : type int non autorise pour definir une variable")
                |_->raise (Error ( remplace_str "typage : def {}:{}= ... mais {} devrait être un nom de type parmi void bool i64 u64 noreturn" [x;st;x]))
                ) 
                in (
                    match e with
                    |Evar(Named "undefined")->
                        if var_ou_cst = Avar then
                                ({stmt=Tsdefine(var_ou_cst,x,st,{expr=Tevar(Named "undefined");typ=Tnoreturn});typ=Tvoid},Ntmap.add x (Type(t)) env,{mustuse=Ntmap.add x (true,loc) cd.mustuse;mustassign=Ntmap.add x true cd.mustassign;in_defer=cd.in_defer;in_boucle=cd.in_boucle;t_return=cd.t_return})
                        else
                                ({stmt=Tsdefine(var_ou_cst,x,st,{expr=Tevar(Named "undefined");typ=Tnoreturn});typ=Tvoid},Ntmap.add x (Type(t)) env,{mustuse=Ntmap.add x (true,loc) cd.mustuse;mustassign=cd.mustassign;in_defer=cd.in_defer;in_boucle=cd.in_boucle;t_return=cd.t_return})
                    |e->let (te,mustuse1) = type_expr e env cd.mustuse in 
                        if (inf te.typ t) && (te.typ<>Tnoreturn) then
                            (if var_ou_cst =Avar then
                                ({stmt=Tsdefine(var_ou_cst,x,st,te);typ=Tvoid},Ntmap.add x (Type(t)) env,{mustuse=Ntmap.add x (true,loc) mustuse1;mustassign=Ntmap.add x true cd.mustassign;in_defer=cd.in_defer;in_boucle=cd.in_boucle;t_return=cd.t_return})
                            else
                                ({stmt=Tsdefine(var_ou_cst,x,st,te);typ=Tvoid},Ntmap.add x (Type(t)) env,{mustuse=Ntmap.add x (true,loc) mustuse1;mustassign=cd.mustassign;in_defer=cd.in_defer;in_boucle=cd.in_boucle;t_return=cd.t_return}))
                        else 
                            if te.typ=Tnoreturn then
                                raise (Error ( remplace_str "typage : def {}=e mais e est de type noreturn, c'est illicite" [x]))
                            else
                                raise (Error ( remplace_str "typage : def {}:{}=e mais e de type {} alors que son type doit etre inferieur au type delare de {}" [x;st;typ_to_str te.typ;x]))
                    )
        )
    |Sexpr(e)-> let (te,mustuse1)= type_expr e env cd.mustuse in
        (
        match te.typ with
            |t when inf t Tvoid
                ->({stmt=Tsexpr(te);typ=t},env,cd_expr_to_stmt mustuse1 cd)
            |_
                -> raise (Error (remplace_str "typage : e; comme instruction mais e est de type {} alors que son type devrait etre void ou noreturn" [typ_to_str te.typ]))
        )
    |Sdefer(l) -> let x=cd.in_defer in let y=cd.in_boucle in
        let (t,ans,env1,cd1)=type_stmt_liste l env {mustuse=cd.mustuse;mustassign=cd.mustassign;in_defer=true;in_boucle=false;t_return=cd.t_return}
        in if inf t Tvoid then
            ({stmt=Tsdefer(ans);typ=Tvoid},env1,{mustuse=cd1.mustuse;mustassign=cd1.mustassign;in_defer=x;in_boucle=y;t_return=cd.t_return})
        else
            raise (Error ( remplace_str "typage : defer b mais b est de type {} alors qu'il devrait être de type void ou noreturn" [typ_to_str t]))
    |Sprint(x,l)->let rec parcours (x:string) (l:expr list) (env:env) (cd:condition_sur_expr) : ((expr_type list)*env*condition_sur_expr) =
        ( 
        match l with
	    |[] when x=""->
                    ([],env,cd)
        |[]-> let (debut,fin)=String.cut_first 1 x in 
	        if debut="{" || debut="}" then 	
	                raise (Error "typage : std.debug.print mais il y a des { et } alors que les variables ont deja ete utilisiees")
            else
                    parcours fin l env cd
        |_ when x=""
                    ->raise (Error "typage : std.debug.print mais il y a plus de variables que de {}")
        |e::q->let (debut,fin)=String.cut_first 1 x in 
            if debut="{" then
                if fin="" then 
                        raise (Error "typage : std.debut.print s b mais { commence en dernier caractere de s ")
                else let (debut1,fin1)=String.cut_first 1 fin in 
                    if debut1 = "}" then
                        let (te,cde) = type_expr e env cd in
                        let (ans,env1,cd1)=parcours fin1 q env cde in
                        (te::ans,env1,cd1)
                    else 
                        raise (Error (remplace_str"typage : std.debug.print mais il y a \"{{}\" alors que tout { doit etre fermé immediatement par un }" [debut1]))
            else
                parcours fin l env cd
        )
        in let (ans,_,cd1)=parcours x l env cd.mustuse in ({stmt=Tsprint(x,ans);typ=Tvoid},env,cd_expr_to_stmt cd1 cd)


let str_to_typ (st:string) : typ =match st with 
    |"void"->Tvoid |"noreturn"->Tnoreturn |"bool"->Tbool(None) |"u64"->Tu64(None) |"i64"->Ti64(None) 
    |"int"->raise (Error "typage : le type int n'est pas autorise en dehors du compilateur")
    |_ ->raise (Error (remplace_str "typage : le type {} introduit n'est pas reconnu" [st]))

let type_def (d:def) (env:env) : def_type=let(pu,n,st,para,b)=(d.public,d.name,d.type_name,d.formals,d.body) in 
    let t=str_to_typ st in
    let rec add_to_env_and_cd para env cd=match para with
        |[] -> (env,cd)
        |(id,st)::l-> match id with
            |Unnamed -> add_to_env_and_cd l env cd
            |Named(x) ->
                match Ntmap.find_opt x env with
                |Some(Type(_)) -> raise (Error (remplace_str "typage : le nom de variable {} introduit dans les parametres de la fonction {} apparait a deux reprises" [x;n]))
                |Some(Tfonction(_)) ->raise (Error (remplace_str "typage : le nom de variable {} introduit dans les parametres de la fonction {} est le nom d'une fonction definie ulterieurement" [x;n]))
                |Some(Touche_pas) ->raise (Error (remplace_str "typage : le nom de variable {} introduit dans les parametres de la fonction {} ne peut pas etre utilisé, il appartient au compilateur" [x;n]))
                |None->
                    let tx=str_to_typ st in
                    add_to_env_and_cd l (Ntmap.add x (Type(tx)) env) (cd_expr_to_stmt (Ntmap.add x (true,d.pos) cd.mustuse) cd)
    in let (envb,cd)=add_to_env_and_cd para env {mustuse=Ntmap.empty;mustassign=Ntmap.empty;in_defer=false;in_boucle=false;t_return=t}
    in let (tb,ans,_,cd1)=type_stmt_liste b envb cd in
        if (tb=Tnoreturn || t=Tvoid) then
            let l=Ntmap.bindings cd1.mustuse in
            let rec verifie_utilisation_et_assign l = match l with
                |[]->{tpublic=pu;tname=n;ttype_name=st;tformals=para;ttyped_body=ans}
                |(x,(b,loc))::t->
                    if not b then
                        (match Ntmap.find_opt x cd1.mustassign with
                            |Some(b1) when b1 ->raise(Error ((localisation loc) ^ ( remplace_str "typage : la variable  var {} introduite par l'instruction {} n'a pas ete mutee " [x;n])))
                            |_->verifie_utilisation_et_assign t
                        )
                    else
                    raise(Error ((localisation loc)^( remplace_str "typage : la variable {} introduite par l'instruction {} n'a pas ete utilisée " [x;n])))
            in verifie_utilisation_et_assign l
        else 
            raise (Error (remplace_str "typage : fn {} (...):{} = b avec b de type {} mais le type de b devrait être tb ou le type suivant le fundef devrait etre void" [n;typ_to_str t;typ_to_str tb]))


let type_programme (p:program) : program_type=
    let rec init_env p env=match p with
        |[]->env
        |d::l -> let (pu,n,st,para)=(d.public,d.name,d.type_name,d.formals) in 
            if n="main" && not pu then
                        raise (Error "typage : main n'est visiblement pas publique")
            else
            match Ntmap.find_opt n env with
                |Some(_)
                    -> raise (Error ( remplace_str "typage : même nom de fonction {} utilise dans deux fundef" [n]))
                |None ->
                    let t=str_to_typ st in
                    let rec param_to_typ_list para=match para with
                        |[]->[]
                        |(_,st)::q-> (str_to_typ st)::(param_to_typ_list q)
                    in let ltyp=param_to_typ_list para in
                    init_env l (Ntmap.add n (Tfonction(t,ltyp)) env)
    in let env= init_env p (let rec ajoute l env =match l with
                |[]->env
                |h::t->ajoute t (Ntmap.add h Touche_pas env)
            in Ntmap.add "true" (Type(Tbool(Some(true)))) (Ntmap.add "false" (Type(Tbool(Some false))) (ajoute ["std";"undefined";"void";"bool";"u64";"i64";"noreturn"] Ntmap.empty))) in
    match Ntmap.find_opt "main" env with 
    |None ->raise (Error "typage : on n'a pas defini de main") 
    |_ ->
        let rec type_un_par_un_def p=match p with
            |[]->[]
            |d::l -> let td=(try type_def d env with Error s -> raise (Error ((localisation d.pos)^s))) in td::(type_un_par_un_def l)
        in type_un_par_un_def p
