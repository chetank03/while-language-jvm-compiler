// Compiler for the JVM
//====================== 
// CW3
//=====
//
// The main idea is to extend the parser form the lectures 
// (which processes strings) to a parser that processes
// tokens. For this you need to use the lexer from CW2 and
// possibly adjust the lexing regular expressions accordingly.


// parser combinators

// CW 2
//======



// Rexp
abstract class Rexp
case object ZERO extends Rexp
case object ONE extends Rexp
case class CHAR(c: Char) extends Rexp
case class ALT(r1: Rexp, r2: Rexp) extends Rexp 
case class SEQ(r1: Rexp, r2: Rexp) extends Rexp 
case class STAR(r: Rexp) extends Rexp 
case class RECD(x: String, r: Rexp) extends Rexp
case class RANGE(s: Set[Char]) extends Rexp
case class PLUS(r: Rexp) extends Rexp
case class OPTIONAL(r: Rexp) extends Rexp
case class NTIMES(r: Rexp, n: Int) extends Rexp  

// Values, you might have to extend them 
// according to which values you want to create
abstract class Val
case object Empty extends Val
case class Chr(c: Char) extends Val
case class Sequ(v1: Val, v2: Val) extends Val
case class Left(v: Val) extends Val
case class Right(v: Val) extends Val
case class Stars(vs: List[Val]) extends Val
case class Rec(x: String, v: Val) extends Val
case class Range(s: Set[Char]) extends Val
case class Plus(vs: List[Val]) extends Val
case class Optional(v: Val) extends Val
case class Ntimes(vs: List[Val]) extends Val



// Convenience for typing
def charlist2rexp(s : List[Char]): Rexp = s match {
  case Nil => ONE
  case c::Nil => CHAR(c)
  case c::s => SEQ(CHAR(c), charlist2rexp(s))
}

implicit def string2rexp(s : String) : Rexp = 
  charlist2rexp(s.toList)


extension (s: String) {
  def | (r: Rexp) = ALT(s, r)
  def | (r: String) = ALT(s, r)
  def % = STAR(s)
  def ~ (r: Rexp) = SEQ(s, r)
  def ~ (r: String) = SEQ(s, r)
  def & (r: Rexp) = RECD(s, r)
}

extension (r: Rexp) {
  def ~ (s: Rexp) = SEQ(r, s)
  def % = STAR(r)
  def | (s: Rexp) = ALT(r, s)
}


//nullable
def nullable(r: Rexp): Boolean = r match {
  case ZERO => false
  case ONE => true
  case CHAR(_) => false
  case ALT(r1, r2) => nullable(r1) || nullable(r2)
  case SEQ(r1, r2) => nullable(r1) && nullable(r2)
  case STAR(_) => true
  //Extended Regular Expressions for nullable
  case RANGE(_) => false
  case PLUS(r1) => nullable(r1)
  case OPTIONAL(_) => true
  case NTIMES(r, n) => if (n == 0) true else nullable(r)
  case RECD(_, r1) => nullable(r1)
  
}


// the derivative of a regular expression w.r.t. a character
def der(c: Char, r: Rexp): Rexp = r match {
  case ZERO => ZERO
  case ONE => ZERO
  case CHAR(d) => if (c == d) ONE else ZERO
  case ALT(r1, r2) => ALT(der(c, r1), der(c, r2))
  case SEQ(r1, r2) =>
    if (nullable(r1)) ALT(SEQ(der(c, r1), r2), der(c, r2))
    else SEQ(der(c, r1), r2)
  case STAR(r1) => SEQ(der(c, r1), STAR(r1))

  //Extended Regular Expressions for derivatives
  case RANGE(cs) => if (cs.contains(c)) ONE else ZERO
  case PLUS(r1) => SEQ(der(c, r1), STAR(r1))
  case OPTIONAL(r) => der(c,r)
  case NTIMES(r1, n) =>
    if (n == 0) ZERO
    else SEQ(der(c, r1), NTIMES(r1, n - 1))
  case RECD(_, r1) => der(c, r1)
}

// Flatten
def flatten(v: Val) : String = v match {
  case Empty => ""
  case Chr(c) => c.toString
  case Left(v) => flatten(v)
  case Right(v) => flatten(v)
  case Sequ(v1, v2) => flatten(v1) + flatten(v2)
  case Stars(vs) => vs.map(flatten).mkString
  case Range(s) => s.toString
  case Plus(vs) => vs.map(flatten).mkString
  case Optional(v) => flatten(v)
  case Ntimes(vs) => vs.flatMap(flatten).mkString
  case Rec(x, v) => flatten(v)
}

// Env
def env(v: Val) : List[(String, String)] = v match {
  case Empty => Nil
  case Chr(c) => Nil
  case Left(v) => env(v)
  case Right(v) => env(v)
  case Sequ(v1, v2) => env(v1) ::: env(v2)
  case Stars(vs) => vs.flatMap(env)
  case Range(v) => Nil
  case Rec(x, v) => (x, flatten(v))::env(v)
  case Plus(vs) => vs.flatMap(env)
  case Optional(v) => env(v)
  case Ntimes(vs) => vs.flatMap(env)
}

// Mkeps
def mkeps(r: Rexp) : Val = r match {
  case ONE => Empty
  case ALT(r1, r2) => 
    if (nullable(r1)) Left(mkeps(r1)) else Right(mkeps(r2))
  case SEQ(r1, r2) => Sequ(mkeps(r1), mkeps(r2))
  case STAR(r) => Stars(Nil)
  // Extended mkeps clauses
  case RECD(x, r) => Rec(x, mkeps(r))
  case PLUS(r) => Stars(List(mkeps(r)))
  case OPTIONAL(r) => Stars(Nil)
  case NTIMES(r, n) => Stars(List.fill(n)(mkeps(r)))
}


// Inj
def inj(r: Rexp, c: Char, v: Val) : Val = (r, v) match {
  case (STAR(r), Sequ(v1, Stars(vs))) => Stars(inj(r, c, v1)::vs)
  case (SEQ(r1, r2), Sequ(v1, v2)) => Sequ(inj(r1, c, v1), v2)
  case (SEQ(r1, r2), Left(Sequ(v1, v2))) => Sequ(inj(r1, c, v1), v2)
  case (SEQ(r1, r2), Right(v2)) => Sequ(mkeps(r1), inj(r2, c, v2))
  case (ALT(r1, r2), Left(v1)) => Left(inj(r1, c, v1))
  case (ALT(r1, r2), Right(v2)) => Right(inj(r2, c, v2))
  case (CHAR(d), Empty) => Chr(c) 
  // Extended Inj clauses
  case (RECD(x, r1), _) => Rec(x, inj(r1, c, v))
  case (RANGE(_), Empty) => Chr(c)
  case (PLUS(r), Sequ(v1, Stars(vs))) => Stars(inj(r, c, v1)::vs)
  case (OPTIONAL(r), v) => Stars(inj(r, c, v)::Nil)
  case (NTIMES(r, n), Sequ(v1, Stars(vs))) => Stars(inj(r, c, v1)::vs)
}


// Rectification functions
def F_ID(v: Val): Val = v
def F_RIGHT(f: Val => Val) = (v:Val) => Right(f(v))
def F_LEFT(f: Val => Val) = (v:Val) => Left(f(v))
def F_ALT(f1: Val => Val, f2: Val => Val) = (v:Val) => v match {
  case Right(v) => Right(f2(v))
  case Left(v) => Left(f1(v))
}
def F_SEQ(f1: Val => Val, f2: Val => Val) = (v:Val) => v match {
  case Sequ(v1, v2) => Sequ(f1(v1), f2(v2))
}
def F_SEQ_Empty1(f1: Val => Val, f2: Val => Val) = 
  (v:Val) => Sequ(f1(Empty), f2(v))
def F_SEQ_Empty2(f1: Val => Val, f2: Val => Val) = 
  (v:Val) => Sequ(f1(v), f2(Empty))
def F_RECD(f: Val => Val) = (v:Val) => v match {
  case Rec(x, v) => Rec(x, f(v))
}
def F_ERROR(v: Val): Val = throw new Exception("error")

// Simp
def simp(r: Rexp): (Rexp, Val => Val) = r match {
  case ALT(r1, r2) => {
    val (r1s, f1s) = simp(r1)
    val (r2s, f2s) = simp(r2)
    (r1s, r2s) match {
      case (ZERO, _) => (r2s, F_RIGHT(f2s))
      case (_, ZERO) => (r1s, F_LEFT(f1s))
      case _ => if (r1s == r2s) (r1s, F_LEFT(f1s))
                else (ALT (r1s, r2s), F_ALT(f1s, f2s)) 
    }
  }
  case SEQ(r1, r2) => {
    val (r1s, f1s) = simp(r1)
    val (r2s, f2s) = simp(r2)
    (r1s, r2s) match {
      case (ZERO, _) => (ZERO, F_ERROR)
      case (_, ZERO) => (ZERO, F_ERROR)
      case (ONE, _) => (r2s, F_SEQ_Empty1(f1s, f2s))
      case (_, ONE) => (r1s, F_SEQ_Empty2(f1s, f2s))
      case _ => (SEQ(r1s,r2s), F_SEQ(f1s, f2s))
    }
  }
  case r => (r, F_ID)
}

// Lex
def lex_simp(r: Rexp, s: List[Char]) : Val = s match {
  case Nil => if (nullable(r)) mkeps(r) else 
    { throw new Exception("lexing error") } 
  case c::cs => {
    val (r_simp, f_simp) = simp(der(c, r))
    inj(r, c, f_simp(lex_simp(r_simp, cs)))
  }
}

def ders_simp(cs: List[Char], r: Rexp) : Rexp = cs match {
  case Nil => r
  case c::cs => ders_simp(cs, simp(der(c, r))._1)
} 

def lexing_simp(r: Rexp, s: String) = env(lex_simp(r, s.toList))

// Language specific code

val KEYWORD : Rexp = "while" | "if" | "then" | "else" | "do" | "to" | "true" | "false" | "read" | "write" | "skip" | "for" | "upto" | "break"
val OP : Rexp = "+" | "-" | "*" | "%" | "/" | "==" | "!=" | ">" | "<" | "<=" | ">=" | "&&" | "||" | ":="
val LET = RANGE(("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz").toSet)
val SYM : Rexp = RANGE(("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz._><=;,:\\").toSet)
val PARENS : Rexp = "(" | ")" |"{" | "}"  
val SEMI : Rexp = ";"
val WHITESPACE : Rexp = PLUS(" ") | "\n" | "\t" | "\r"
val DIGIT : Rexp = RANGE(("0123456789").toSet)
val EOL: Rexp = "\n" | "\r\n"
val COMMENT : Rexp = "//" ~ (LET | DIGIT | SYM | PARENS | " ").% ~ EOL
val ID : Rexp = LET ~ ("_" | LET | DIGIT).%
val STRING : Rexp = "\"" ~ (SYM | DIGIT | PARENS | "\n" | WHITESPACE).% ~ "\""
val NUM : Rexp = ("0" | RANGE(("123456789").toSet) ~ DIGIT.%)

val WHILE_REGS = (("k" & KEYWORD) | 
                  ("c" & COMMENT) |
                  ("o" & OP) | 
                  ("str" & STRING) |
                  ("p" & PARENS) |
                  ("s" & SEMI) | 
                  ("w" & WHITESPACE) | 
                  ("i" & ID) | 
                  ("n" & NUM) |
                  ("e" & EOL)).%  

def esc(raw: String): String = {
  import scala.reflect.runtime.universe._
  Literal(Constant(raw)).toString
}



def escape(tks: List[(String, String)]) =
  tks.map{ case (s1, s2) => (s1, esc(s2))}
// Token
abstract class Token extends Serializable 
case class T_KEYWORD(s: String) extends Token
case class T_OP(s: String) extends Token
case class T_STRING(s: String) extends Token
case class T_PAREN(s: String) extends Token
case object T_SEMI extends Token
case class T_SYM(s: String) extends Token
case class T_WHITESPACE(s: String) extends Token
case class T_ID(s: String) extends Token
case class T_NUM(n: Int) extends Token
case class T_COMMENT(s: String) extends Token
case class T_EOL(s: String) extends Token

val token : PartialFunction[(String, String), Token] = {
  case ("k", s) => T_KEYWORD(s)
  case ("o", s) => T_OP(s)
  case ("str", s) => T_STRING(s)
  case ("p", s) => T_PAREN(s)
  case ("s", _) => T_SEMI
  case ("i", s) => T_ID(s)
  case ("n", s) => T_NUM(s.toInt)
}
// Tokenise
def tokenise(s: String) : List[Token] = 
  lexing_simp(WHILE_REGS, s).collect(token)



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
case class WriteId(s: String) extends Stmt  
case class WriteString(s: String) extends Stmt 
case class WriteBexp(b: BExp) extends Stmt  
case class For(s: String, start: AExp, end: AExp, bl: Block) extends Stmt

case object Break extends Stmt
case object BreakException extends Exception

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
   (KeywordParser(T_KEYWORD("while")) ~ BExp ~ KeywordParser(T_KEYWORD("do")) ~ Block).map[Stmt]{ case _ ~ y ~ _ ~ w => While(y, w) } ||
   (KeywordParser(T_KEYWORD("for")) ~ IdParser ~ OpParser(T_OP(":=")) ~ AExp ~ KeywordParser(T_KEYWORD("upto")) ~ AExp ~ KeywordParser(T_KEYWORD("do")) ~ Block).map[Stmt]{
     case _ ~ id ~ _ ~ start ~ _ ~ end ~ _ ~ block => For(id, start, end, block)} ||
   (KeywordParser(T_KEYWORD("break")).map[Stmt]{ _ => Break }))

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

// Evaluate an arithmetic expression with an environment
def eval_aexp(a: AExp, env: Env) : Int = a match {
  case Num(i) => i
  case Var(s) => env(s)
  case Aop("+", a1, a2) => eval_aexp(a1, env) + eval_aexp(a2, env)
  case Aop("-", a1, a2) => eval_aexp(a1, env) - eval_aexp(a2, env)
  case Aop("*", a1, a2) => eval_aexp(a1, env) * eval_aexp(a2, env)
  case Aop("/", a1, a2) => eval_aexp(a1, env) / eval_aexp(a2, env)
  case Aop("%", a1, a2) => eval_aexp(a1, env) % eval_aexp(a2, env)
}

// Evaluate a boolean expression with an environment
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

// Evaluate a statement with an environment
def eval_stmt(s: Stmt, env: Env) : (Env, Boolean) = s match {
  case Skip => (env, false)
  case Break  => (env, true)
  case Assign(x, a) => (env + (x -> eval_aexp(a, env)), false)
  case If(b, bl1, bl2) => if (eval_bexp(b, env)) eval_bl(bl1, env) else eval_bl(bl2, env)
  case WriteId(x) => { print(env(x)) ; (env, false) }  
  case WriteString(s) => { print(s) ; (env, false) }
  case WriteBexp(b) => { print(eval_bexp(b, env)) ; (env, false) }
  case Read(x) => {
    try {
      val value = scala.io.StdIn.readInt()
      (env + (x -> value), false)
    } catch {
      case e: NumberFormatException => 
        println("Invalid input. Please enter an integer.")
        (env, false)
    }
  }
  case While(b, bl) => 
    if (eval_bexp(b, env)) {
      val (newEnv, breakFlag) = eval_bl(bl, env)
      if (breakFlag) (newEnv, false)
      else eval_stmt(While(b, bl), newEnv)
    } else (env, false)
  case For(x, start, end, bl) => {
    val startVal = eval_aexp(start, env)
    val endVal = eval_aexp(end, env)
    val newEnv = env + (x -> startVal)
    if (startVal <= endVal) {
      val (loopEnv, breakFlag) = eval_bl(bl, newEnv)
      if (breakFlag) (loopEnv, false)
      else eval_stmt(For(x, Num(startVal + 1), end, bl), loopEnv)
    } else (env, false)
  }
}

// Evaluate a block with an environment
def eval_bl(bl: Block, env: Env) : (Env, Boolean) = bl match {
  case Nil => (env, false)
  case s::bl => 
    val (newEnv, breakFlag) = eval_stmt(s, env)
    if (breakFlag) (newEnv, true)
    else eval_bl(bl, newEnv)
}

// Evaluate a block with an empty environment
def eval(bl: Block) : Env = {
  val (finalEnv, _) = eval_bl(bl, Map())
  finalEnv
}

// Evaluate a file
def eval_file(filename: String) : Env = {
  val tokens = tokenise(os.read(os.pwd / filename))
  val blocks = Stmts.parse_all(tokens)
  val envs = for block <- blocks yield eval(block)
  if (envs.isEmpty) Map() else envs.last
}


// compiler headers needed for the JVM
// (contains a method for write)
val beginning = """
.class public XXX.XXX
.super java/lang/Object

.method public static write(I)V
    .limit locals 1
    .limit stack 2
    getstatic java/lang/System/out Ljava/io/PrintStream;
    iload 0
    invokevirtual java/io/PrintStream/println(I)V
    return
.end method

.method public static writes(Ljava/lang/String;)V
    .limit stack 2
    .limit locals 1
    getstatic java/lang/System/out Ljava/io/PrintStream;
    aload 0
    invokevirtual java/io/PrintStream/println(Ljava/lang/String;)V
    return
.end method

.method public static read()I
    .limit locals 10
    .limit stack 10

    ldc 0
    istore 1  ; this will hold our final integer
Label1:
    getstatic java/lang/System/in Ljava/io/InputStream;
    invokevirtual java/io/InputStream/read()I
    istore 2
    iload 2
    ldc 10   ; the newline delimiter
    isub
    ifeq Label2
    iload 2
    ldc 32   ; the space delimiter 
    isub
    ifeq Label2
    iload 2
    ldc 13   ; the carriage return delimiter
    isub
    ifeq Label2

    iload 2
    ldc 48   ; we have our digit in ASCII, have to subtract it from 48 
    isub
    ldc 10
    iload 1
    imul
    iadd
    istore 1
    goto Label1
Label2:
    ; when we come here we have our integer computed in local variable 1
    iload 1
    ireturn
.end method

.method public static main([Ljava/lang/String;)V
   .limit locals 200
   .limit stack 200

; COMPILED CODE STARTS

"""

val ending = """
; COMPILED CODE ENDS
   return

.end method
"""


// fresh variables
var counter = -1

def Fresh(x: String) = {
  counter += 1
  x ++ "_" ++ counter.toString()
}

// for JVM instructions and labels
extension (sc: StringContext) {
    def i(args: Any*): String = "   " ++ sc.s(args:_*) ++ "\n"
    def l(args: Any*): String = sc.s(args:_*) ++ ":\n"
}


def compile_op(op: String) = op match {
  case "+" => i"iadd"
  case "-" => i"isub"
  case "*" => i"imul"
  case "/" => i"idiv"
  case "%" => i"irem"
}



// you can make changes to the arguments of the compile_*
// functions, but compile needs to take a block and a
// class_name as argument, and produce the j-file as 
// string.
// arithmetic expression compilation
def compile_aexp(a: AExp, env: Env): String = a match {
  case Num(i) => i"ldc $i"
  case Var(s) => i"iload ${env(s)} \t\t; $s"
  case Aop(op, a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ compile_op(op)
}

// boolean expression compilation
def compile_bexp(b: BExp, env: Env, jmp: String): String = b match {
  case True => ""
  case False => i"goto $jmp"
  case Bop("==", a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ i"if_icmpne $jmp"
  case Bop("!=", a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ i"if_icmpeq $jmp"
  case Bop("<", a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ i"if_icmpge $jmp"
  case Bop(">", a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ i"if_icmple $jmp"
  case Bop("<=", a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ i"if_icmpgt $jmp"
  case Bop(">=", a1, a2) =>
    compile_aexp(a1, env) ++ compile_aexp(a2, env) ++ i"if_icmplt $jmp"
  case Lop("&&", b1, b2) =>
    compile_bexp(b1, env, jmp) ++ compile_bexp(b2, env, jmp)
  case Lop("||", b1, b2) =>
    val check_next = Fresh("l_or")
    val end_T = Fresh("l_or_end")
    compile_bexp(b1, env, check_next) ++ i"goto $end_T" ++ i"$check_next:" ++ compile_bexp(b2, env, jmp) ++ i"$end_T"
}

// statement compilation
def compile_stmt(s: Stmt, env: Env, break_end: String): (String, Env) = s match {
  case Skip => ("", env)
  case Assign(x, a) => {
    val index = env.getOrElse(x, env.keys.size)
    (compile_aexp(a, env) ++ i"istore $index \t\t; $x", env + (x -> index))
  }
  case If(b, bl1, bl2) => {
    val if_else = Fresh("If_else")
    val if_end = Fresh("If_end")
    val (instrs1, env1) = compile_block(bl1, env, break_end)
    val (instrs2, env2) = compile_block(bl2, env1, break_end)
    (compile_bexp(b, env, if_else) ++
      instrs1 ++
      i"goto $if_end" ++
      l"$if_else" ++
      instrs2 ++
      l"$if_end", env2)
  }
  case WriteId(x) => {
    (i"iload ${env(x)} \t\t; $x" ++
      i"invokestatic XXX/XXX/write(I)V", env)
  }
  case WriteString(x) => {
    (i"""ldc "$x" \t\t; $x""" ++
      i"invokestatic XXX/XXX/writes(Ljava/lang/String;)V", env)
  }
  case Read(x) => {
    val index = env.getOrElse(x, env.keys.size)
    (i"invokestatic XXX/XXX/read()I" ++
      i"istore $index \t\t; $x", env + (x -> index))
  }
  case While(b, bl) => {
    val loop_begin = Fresh("Loop_begin")
    val loop_end = Fresh("Loop_end")
    val break_end = Fresh("Break_end")
    val (instrs1, env1) = compile_block(bl, env, break_end)
    (l"$loop_begin" ++
      compile_bexp(b, env, loop_end) ++
      instrs1 ++
      i"goto $loop_begin" ++
      l"$loop_end" ++
      l"$break_end", env1)
  }
  case For(x, a1, a2, bl) => { 
    val loop_begin = Fresh("Loop_begin")
    val loop_end = Fresh("Loop_end")
    val newEnv = env + (x -> (env.keys.size + 1))
    val (instrs1, env1) = compile_block(bl, newEnv, loop_end)
    (
      compile_aexp(a1, env) ++
      i"istore ${newEnv(x)} \t\t; $x" ++
      l"$loop_begin" ++
      i"iload ${newEnv(x)} \t\t; $x" ++
      compile_aexp(a2, newEnv) ++
      i"if_icmpgt $loop_end" ++
      instrs1 ++
      i"iinc ${newEnv(x)} 1" ++
      i"goto $loop_begin" ++
      l"$loop_end", env1
    )
  }
  case Break => (i"goto $break_end", env)
}

// compilation of a block (i.e. list of instructions)
def compile_block(bl: Block, env: Env, break_end: String) : (String, Env) = bl match {
  case Nil => ("", env)
  case s::bl => {
    val (instrs1, env1) = compile_stmt(s, env, break_end)
    val (instrs2, env2) = compile_block(bl, env1, break_end)
    (instrs1 ++ instrs2, env2)
  }
}

// main compilation function for blocks
def compile(bl: Block, class_name: String) : String = {
  val program_end = Fresh("Program_end")
  val instructions = compile_block(bl, Map.empty, program_end)._1
  (beginning ++ instructions ++ l"$program_end" ++ ending).replaceAllLiterally("XXX", class_name)
}

// running the compiler
def run(bl: Block, class_name: String) = {
    val code = compile(bl, class_name)
    os.write.over(os.pwd / s"$class_name.j", code)
    os.proc("java", "-jar", "jasmin.jar", s"$class_name.j").call()
    os.proc("java", s"$class_name/$class_name").call(stdout = os.Inherit, stdin = os.Inherit)
    ()
}


// val file = os.read(os.pwd / "break.while")
// val tokens = tokenise(file)
// val blocks = Stmts.parse_all(tokens)

//  @main
//  def test() = 
//    run(blocks.head, "break")
   