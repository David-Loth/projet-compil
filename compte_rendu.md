# Rapport de première partie du projet de compilation de zigzag. Ari Afriat et David Loth

Nous avons pour cette première partie décidé de partager le travail en deux. Une personne faisait le parser et le lexer et une personne faisait le typage. Nous avons donc chacun écrit un rapport concernant notre partie. (Note: il serait justifié de considérer que cette répartition du travail n'était pas équitable (le typage étant vraiment plus long et dur que le reste) et on essaiera de compenser sur la deuxième partie)

## Lexer/parser/main: rédigé par David Loth

L'étape d'analyse lexicale et syntaxique étaient très similaires à ce qu'on avait déjà fait en td. Il n'y a donc dans la méthode générale pas grand chose de nouveau. J'ai utilisé Ocamllex pour l'analyse lexicale et Menhir pour l'analyse syntaxique.

- Le type expr est le type des expressions.
- Le type stmt est le type des instructions.
- le type block est le type des blocks d'instructionss. On associe à chacune une position de départ et de fin. C'est ainsi qu'on donne la position des erreurs lors du typage.
- Une définition de fonction a 5 champs:
	-public: Vrai si la fonction est définie comme publique, au quel cas elle peut être appelée depuis un autre fichier
	-name: le nom de la fonction
	-type: le type renvoyée par la fonction
	-formals: la liste des noms et types des paramètres de la fonction
	-body: le block de code associé à la fonction
	-pos: sa position
- Un programme est une liste de définitions de fonctions

L'analyse lexicale n'était pas d'une grande difficulté si ce n'est que je trouve la définition de \<ident\> étrange. En effet elle accepte _ comme un \<ident\> or plus tard on écrit parfois \<_ | \<ident\>\> ce qui est donc égal à \<ident\>. Cela dit il suffit de mettre d'abord la règle pour _ et ensuite celle de \<ident\> et on a pas de problèmes. J'ai d'abord essayé de transformer les constantes en entier mais cela échouait dans les cas où la constante ne tenait pas dans le type int de Ocaml, j'ai donc laissé les constantes sous forme de chaines de charactère. 

Pour ce qui est du parser il est probable que j'ai pris quelques détours mais je n'ai pas eu de grands problèmes non plus. J'avais d'abord une grammaire binop qui répertoriait les opérations binaires et leur constructeur correspondant. Les opérations binaires étaient donc reconnues ainsi: |e1=expr; b=binop; e2=expr. Or cela créait des shift/reduce conflicts, il a donc fallu écrire |e1=expr; X; e2=expr pour toutes les opérations binaires. J'ai simplifié certaines expressions en en faisant du sucre syntaxique. Par exemple !b -> b=false. J'avais aussi fait -x -> 0-x ce qui n'était enfait pas vraiment correct et que j'ai du modifier lors du typage. 

Finalement le main est plus ou moins un copié/collé du main du tp miniturtle. J'ai honnêtement eu un peu de mal à tout connecter/compiler/tester, sans doute car j'ai fait assez peu d'ocaml et donc une compréhension assez vague du fonctionnement des dépendances entre fichiers sur ocaml.

A des fins de simplifications pour le typage, true et false sont des mots clés, et le test typing/bad/const3 echoue donc a la syntaxe.

## Typage: rédigé par Ari Afriat

On commence par définir un typ comme étant soit void noreturn i64 u64 bool int en précisant pour u64,i64,int et bool qu'ils sont des constructeurs de int64 option ou bool option pour permettre de donner la valeur si c'est une constante et None sinon.

On définit ensuite les expre_typées comme une expression_t et un type, une expression_t etant une expression dont les sous_expressions sont des expressions typées.

De même pour les stmt. puis une procedure_typée est une procedure donc le corps est typés pour les instructions. et un programme typé est une liste de procédures typés.

Pour representer notre espace de noms, on consider un Map.make(String) dont les valeurs sont soit Type(typ) si la clé est une variable, Tfonction(typ,typ list) si la clé est une fonction (avec son tpe et la liste de type de ses variables). Enfin, pour les noms interdits tels que std, int,... qui sont au compilateur, Touche_pas.

On remarque aussi que des conditions se passent sur les expressions et sur les instructions:
	Pour les expressions, une expression peut utiliser une variable, et on doit verifier que toute variable est utilisée au moins une fois.
	Pour les instruction, 
 		1- on peut utiliser une variable (et on doit s'en rendre compte) 
		2- assigner une variable (et on doit s'en rendre compte)
		3- être dans un defer (et alors pas le droit au return)
		4- être dans une boucle (et alors droit au break, continue) 
		5- on est toujours dans une procedure dont le type de sortie a été specifié, et on doit verifier qu'un return est toujour coherent.

Pour representer ces conditions, on definit un type condition comme un map dont les valeurs sont booléenes. une condition sur expression est un (bool*loc) Ntmap.t, avec true sur la clé x si la variable x doit encore etre utilisée, et false si c'est déjà fait. De plus, on indique la localisation lors de la definition, afin de pouvoir l'afficher en cas d'erreur si cette variable n'est pas utilisée ou mutée. Pour les conditions sur stmt, on a {mustuse:condition_sur_expr (pareil que pour les expr); mustassign: condition (pareil, mais pour les variables mutables a assigner, et sans localisation); in_defer: bool; in_boucle:bool; t_return : typ}
On se passera alors ces conditions et cet environnement a chaque appel. remarquons aussi que pour verifier si x est mutable, il faut verifier si x est dans les cles de mustassign.

On type en premier lieu les expressions, en leur donnant e, un env et une condition sur expr. on renvoie alors une expr_typée, et une condition sur expr actualisée.
On a un pattern Matching qui couvre toute les possibilités.
Puis on type les stmt. lorsqu'une expression apparait dans un stmt, une variable peut etre utilisée et il faut donc absorber les modifications de la condition sur expr dans la condition sur stmt. donc on donne comme condition a e cd.mustuse, on obtient mustuse1, et on remplace cd.mustuse par mustuse 1 en consequence.
Si on est dans un while e b alors on se souvient de si on est déjà dans un while, puis on type b en modifiant cd.in_boucle=true, avant de revenir au cd.in_boucle anterieur.

Si on est dans un assign, on verifie si le nom existe bien, et est bien une variable . Si c'est _=e; on type facilement, et si c'est x=e; , on verifie si x est bien dans mustassign, ie mutable, et si oui on verifie si le type est coherent et on passe x a false dans mustassign ( et pas dans mustuse)

Si on est dans un break, on verifie si cd.in_boucle. idem pour continue.
pour un return, on verifie si on est pas dans un defer, et si le type de sortie cd.t_return est compatible (void si on renvoie rien, sinon que ce soit inferieur pour les types)

Si on define une variable, alors on verifie si le nom est frais, on lis le string indiquant le type, si on lui definie une valeur par une expression on verifie que le type de l'expression est compatible et pas noreturn. on ajoute x dans mustuse, dans env, et si c'est var x dans mustassign

Si on est dans un defer, on fait in_defer=true dans le bloc, avant de revenir a la valeur anterieure

Enfin pour typer un programme, on lis toutes les procédures une fois pour initialiser env, apres avoir rajouté "std","false","true","void","bool","int","i64","u64","noreturn","undefined" . ce apres quoi on type chaque procedure l'une apres l'autre, en commencant par lire les variables d'entree, en les rajoutant dans env et dans mustuse le temps du cors de la procedure, et en typant ce corps en initialisant cd={mustuse;mustassign=empty,in_def=false;in_boucle=false;treturn=type de sortie annoncé} . ce apres quoi on verifie grace a Ntmap.for_all que toutes les valeurs dans mustuse et mustassign valent false.
Un test typing/bad/u64-ajoute a ete cree pour verifier qu'une expression u64 evaluee partiellement n'est pas negative

Historique: 
	Vendredi 11 decembre : comprehension du sujet
	Samedi soir, dimanche : typage des expressions, debut du typage des stmt
	lundi soir: typage des stmt, et compilation, correction des petites erreurs. tests -2
	mardi: finalisation des tests. cas par cas. pour la plupart, des menus erreurs, notament break dans defer, en dehors de while, main doit etre public, false est dans l'espace des noms, u64 ne peut pas etre minused. de plus, je travaillais sur des ints, passage a des int64.
	jeudi: afficher la localisation dans les erreurs de non utilisation.
