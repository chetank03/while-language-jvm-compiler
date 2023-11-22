// CW3
//=====
//
// The main idea is to extend the parser form the lectures 
// (which processes strings) to a parser that processes
// tokens. For this you need to use the lexer from CW2 and
// possibly adjust the lexing regular expressions accordingly.


// parser combinators

import $file.cw02, cw02._


case class ~[+A, +B](x: A, y: B)


type IsSeq[I] = I => Seq[_]

abstract class Parser[I, T](using is: IsSeq[I])  {
  def parse(in: I): Set[(T, I)]  

  def parse_all(in: I) : Set[T] =
    for ((hd, tl) <- parse(in); 
        if is(tl).isEmpty) yield hd
}

// parser combinators

// alternative parser
class AltParser[I : IsSeq, T](p: => Parser[I, T], 
                              q: => Parser[I, T]) extends Parser[I, T] {
  def parse(in: I) = p.parse(in) ++ q.parse(in)   
}

// sequence parser
class SeqParser[I : IsSeq, T, S](p: => Parser[I, T], 
                                 q: => Parser[I, S]) extends Parser[I, ~[T, S]] {
  def parse(in: I) = 
    for ((hd1, tl1) <- p.parse(in); 
         (hd2, tl2) <- q.parse(tl1)) yield (new ~(hd1, hd2), tl2)
}

// map parser
class MapParser[I : IsSeq, T, S](p: => Parser[I, T], 
                         f: T => S) extends Parser[I, S] {
  def parse(in: I) = for ((hd, tl) <- p.parse(in)) yield (f(hd), tl)
}

case class KeywordParser(token: T_KEYWORD) extends Parser[List[Token], String] {
  def parse(tokens: List[Token]): Set[(String, List[Token])] =
    tokens match {
      case `token` :: rest => Set((token.s, rest))
      case _ => Set.empty
    }
}

case class OpParser(token: T_OP) extends Parser[List[Token], String] {
  def parse(tokens: List[Token]): Set[(String, List[Token])] =
    tokens match {
      case t :: rest if t == token => Set((token.s, rest))
      case _ => Set.empty
    }
}

def unescape(s: String): String = {
  s.foldLeft((false, new StringBuilder)) {
    case ((true, result), 'n') => (false, result.append('\n'))
    case ((true, result), _)   => (false, result.append(s))
    case ((false, result), '\\') => (true, result)
    case ((false, result), c)    => (false, result.append(c))
  }._2.toString
}


case object StringParser extends Parser[List[Token], String] {
  def parse(tokens: List[Token]): Set[(String, List[Token])] =
    tokens match {
      case (t: T_STRING) :: rest => Set((unescape(t.s.replace("\"", "")), rest))
      case _ => Set.empty
    }
}

case object SemiParser extends Parser[List[Token], Unit] {
  def parse(tokens: List[Token]): Set[(Unit, List[Token])] =
    tokens match {
      case T_SEMI :: rest => Set(((), rest))
      case _ => Set.empty
    }
}

case class ParenParser(token: T_PAREN) extends Parser[List[Token], String] {
  def parse(tokens: List[Token]): Set[(String, List[Token])] =
    tokens match {
      case `token` :: rest => Set((token.s, rest))
      case _ => Set.empty
    }
}

case object IdParser extends Parser[List[Token], String] {
  def parse(tokens: List[Token]): Set[(String, List[Token])] = tokens match {
    case T_ID(s) :: rest => Set((s, rest))
    case _ => Set.empty
  }
}

case object NumParser extends Parser[List[Token], Int] {
  def parse(tokens: List[Token]): Set[(Int, List[Token])] =
    tokens match {
      case T_NUM(n) :: rest => Set((n, rest))
      case _ => Set.empty
    }
}

case object EolParser extends Parser[List[Token], String] {
  def parse(tokens: List[Token]): Set[(String, List[Token])] =
    tokens match {
      case T_EOL(s) :: rest => Set((s, rest))
      case _ => Set.empty
    }
}

def optional[A](p: Parser[List[Token], A]): Parser[List[Token], Option[A]] = new Parser[List[Token], Option[A]] {
  def parse(tokens: List[Token]): Set[(Option[A], List[Token])] = {
    val result = p.parse(tokens)
    if (result.isEmpty) Set((None, tokens))
    else result.map { case (value, rest) => (Some(value), rest) }
  }
}

// some convenient syntax for parser combinators
extension [I: IsSeq, T](p: Parser[I, T]) {
  def ||(q : => Parser[I, T]) = new AltParser[I, T](p, q)
  def ~[S] (q : => Parser[I, S]) = new SeqParser[I, T, S](p, q)
  def map[S](f: => T => S) = new MapParser[I, T, S](p, f)
}

// Abstract Syntax Trees
abstract class Stmt
abstract class AExp
abstract class BExp

type Block = List[Stmt]

case object Skip extends Stmt
case class If(a: BExp, bl1: Block, bl2: Block) extends Stmt
case class While(b: BExp, bl: Block) extends Stmt
case class Assign(s: String, a: AExp) extends Stmt
case class Read(s: String) extends Stmt
case class WriteId(s: String) extends Stmt  // for printing values of variables
case class WriteString(s: String) extends Stmt  // for printing words
case class WriteBexp(b: BExp) extends Stmt  // for printing boolean expressions

case class Var(s: String) extends AExp
case class Num(i: Int) extends AExp
case class Aop(o: String, a1: AExp, a2: AExp) extends AExp

case object True extends BExp
case object False extends BExp
case class Bop(o: String, a1: AExp, a2: AExp) extends BExp
case class Lop(o: String, b1: BExp, b2: BExp) extends BExp


// Interpreter
// Define parsers for arithmetic expressions
lazy val AExp: Parser[List[Token], AExp] = 
  (Te ~ OpParser(T_OP("+")) ~ AExp).map[AExp]{ case x ~ _ ~ z => Aop("+", x, z) } ||
  (Te ~ OpParser(T_OP("-")) ~ AExp).map[AExp]{ case x ~ _ ~ z => Aop("-", x, z) } || Te
lazy val Te: Parser[List[Token], AExp] = 
  (Fa ~ OpParser(T_OP("*")) ~ Te).map[AExp]{ case x ~ _ ~ z => Aop("*", x, z) } || 
  (Fa ~ OpParser(T_OP("/")) ~ Te).map[AExp]{ case x ~ _ ~ z => Aop("/", x, z) } || 
  (Fa ~ OpParser(T_OP("%")) ~ Te).map[AExp]{ case x ~ _ ~ z => Aop("%", x, z) } || Fa
lazy val Fa: Parser[List[Token], AExp] = 
   (ParenParser(T_PAREN("(")) ~ AExp ~ ParenParser(T_PAREN(")"))).map{ case _ ~ y ~ _ => y } || 
   IdParser.map(Var(_)) || 
   NumParser.map(Num(_))

//Define parsers for boolean expressions
lazy val BExp: Parser[List[Token], BExp] = 
   (AExp ~ OpParser(T_OP("==")) ~ AExp).map[BExp]{ case x ~ _ ~ z => Bop("==", x, z) } || 
   (AExp ~ OpParser(T_OP("!=")) ~ AExp).map[BExp]{ case x ~ _ ~ z => Bop("!=", x, z) } || 
   (AExp ~ OpParser(T_OP("<")) ~ AExp).map[BExp]{ case x ~ _ ~ z => Bop("<", x, z) } || 
   (AExp ~ OpParser(T_OP(">")) ~ AExp).map[BExp]{ case x ~ _ ~ z => Bop(">", x, z) } ||
   (AExp ~ OpParser(T_OP(">=")) ~ AExp).map[BExp]{ case x ~ _ ~ z => Bop(">=", x, z) } ||
   (AExp ~ OpParser(T_OP("<=")) ~ AExp).map[BExp]{ case x ~ _ ~ z => Bop("<=", x, z) } ||
   (ParenParser(T_PAREN("(")) ~ BExp ~ ParenParser(T_PAREN(")")) ~ OpParser(T_OP("&&")) ~ BExp).map[BExp]{ case _ ~ y ~ _ ~ _ ~ v => Lop("And", y, v)} ||
   (ParenParser(T_PAREN("(")) ~ BExp ~ ParenParser(T_PAREN(")")) ~ OpParser(T_OP("||")) ~ BExp).map[BExp]{ case _ ~ y ~ _ ~ _ ~ v => Lop("Or", y, v) } ||
   (KeywordParser(T_KEYWORD("true")).map[BExp]{ _ => True }) || 
   (KeywordParser(T_KEYWORD("false")).map[BExp]{ _ => False }) ||
   (ParenParser(T_PAREN("(")) ~ BExp ~ ParenParser(T_PAREN(")"))).map[BExp]{ case _ ~ x ~ _ => x }

//Define parsers for statements
lazy val Stmt: Parser[List[Token], Stmt] =
  ((KeywordParser(T_KEYWORD("skip")).map[Stmt]{_ => Skip }) ||
   (IdParser ~ OpParser(T_OP(":=")) ~ AExp).map[Stmt]{ case x ~ _ ~ z => Assign(x, z) } ||
   (KeywordParser(T_KEYWORD("read")) ~ optional(ParenParser(T_PAREN("("))) ~ IdParser ~ optional(ParenParser(T_PAREN(")")))).map[Stmt]{ case _ ~ _ ~ y ~ _ => Read(y) } ||
   (KeywordParser(T_KEYWORD("write")) ~ optional(ParenParser(T_PAREN("("))) ~ IdParser ~ optional(ParenParser(T_PAREN(")")))).map[Stmt]{ case _ ~ _ ~ y ~ _ => WriteId(y) } ||
   (KeywordParser(T_KEYWORD("write")) ~ optional(ParenParser(T_PAREN("("))) ~ StringParser ~ optional(ParenParser(T_PAREN(")")))).map[Stmt]{ case _ ~ _ ~ y ~ _ => WriteString(y) } ||
   (KeywordParser(T_KEYWORD("write")) ~ BExp).map[Stmt]{ case _ ~ y => WriteBexp(y) } ||
   (KeywordParser(T_KEYWORD("if")) ~ BExp ~ KeywordParser(T_KEYWORD("then")) ~ Block ~ KeywordParser(T_KEYWORD("else")) ~ Block)
     .map[Stmt]{ case _ ~ y ~ _ ~ u ~ _ ~ w => If(y, u, w) } ||
   (KeywordParser(T_KEYWORD("while")) ~ BExp ~ KeywordParser(T_KEYWORD("do")) ~ Block).map[Stmt]{ case _ ~ y ~ _ ~ w => While(y, w) })  



//Statements
lazy val Stmts: Parser[List[Token], Block] =
  (Stmt ~ SemiParser ~ Stmts).map[Block]{ case x ~ _ ~ z => x :: z } ||
  (Stmt.map[Block]{ s => List(s) })

lazy val Block: Parser[List[Token], Block] =
  ((ParenParser(T_PAREN("{")) ~ Stmts ~ ParenParser(T_PAREN("}"))).map{ case _ ~ y ~ _ => y } || 
   (Stmt.map(s => List(s))))
  

//=============

// Import needed to take int as input from the user
import scala.io.StdIn.readInt

type Env = Map[String, Int]

def eval_aexp(a: AExp, env: Env) : Int = a match {
  case Num(i) => i
  case Var(s) => env(s)
  case Aop("+", a1, a2) => eval_aexp(a1, env) + eval_aexp(a2, env)
  case Aop("-", a1, a2) => eval_aexp(a1, env) - eval_aexp(a2, env)
  case Aop("*", a1, a2) => eval_aexp(a1, env) * eval_aexp(a2, env)
  case Aop("/", a1, a2) => eval_aexp(a1, env) / eval_aexp(a2, env)
  case Aop("%", a1, a2) => eval_aexp(a1, env) % eval_aexp(a2, env)
}

def eval_bexp(b: BExp, env: Env) : Boolean = b match {
  case True => true
  case False => false
  case Bop("==", a1, a2) => eval_aexp(a1, env) == eval_aexp(a2, env)
  case Bop("!=", a1, a2) => !(eval_aexp(a1, env) == eval_aexp(a2, env))
  case Bop(">", a1, a2) => eval_aexp(a1, env) > eval_aexp(a2, env)
  case Bop("<", a1, a2) => eval_aexp(a1, env) < eval_aexp(a2, env)
  case Bop(">=", a1, a2) => eval_aexp(a1, env) >= eval_aexp(a2, env)
  case Bop("<=", a1, a2) => eval_aexp(a1, env) <= eval_aexp(a2, env)
  case Lop("And", b1, b2) => eval_bexp(b1, env) && eval_bexp(b2, env)
  case Lop("Or", b1, b2) => eval_bexp(b1, env) || eval_bexp(b2, env)
}

def eval_stmt(s: Stmt, env: Env) : Env = s match {
  case Skip => env
  case Assign(x, a) => env + (x -> eval_aexp(a, env))
  case If(b, bl1, bl2) => if (eval_bexp(b, env)) eval_bl(bl1, env) else eval_bl(bl2, env) 
  case While(b, bl) => 
    if (eval_bexp(b, env)) eval_stmt(While(b, bl), eval_bl(bl, env))
    else env
  case WriteId(x) => { print(env(x)) ; env }  
  case WriteString(s) => { print(s) ; env }
  case WriteBexp(b) => { print(eval_bexp(b, env)) ; env }
  case Read(x) => {
    try {
      val value = scala.io.StdIn.readInt()
      env + (x -> value)
    } catch {
      case e: NumberFormatException => 
        println("Invalid input. Please enter an integer.")
        env
    }
  }
}

def eval_bl(bl: Block, env: Env) : Env = bl match {
  case Nil => env
  case s::bl => eval_bl(bl, eval_stmt(s, env))
}


def eval(bl: Block) : Env = {
  val finalEnv = eval_bl(bl, Map())
  println(finalEnv)
  finalEnv
}

// sample output for primes.while
/*
2
3
5
7
11
13
17
19
23
29
31
37
41
43
47
53
59
61
67
71
73
79
83
89
97
Map(end -> 100, n -> 100, f -> 4, tmp -> 1)
*/