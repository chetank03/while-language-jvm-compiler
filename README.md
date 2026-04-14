# WHILE Language Interpreter and JVM Compiler

This repository contains Scala implementations for a small WHILE-like programming language, covering both interpretation and compilation workflows. The project was originally developed as part of compiler coursework at King's College London and is presented here as a portfolio project because it demonstrates language tooling, parser construction, execution semantics, and JVM code generation.

## Overview

The repository is split across two main parts:

- **CW3**: token-based parsing and interpretation for a WHILE-like language
- **CW4**: compilation of WHILE programs to JVM-oriented assembly output

Together, the project demonstrates a pipeline that starts with lexing and parser combinators, builds abstract syntax trees for arithmetic, boolean, and statement-level constructs, and then executes or compiles programs written in the source language.

## Key Features

- **Custom token-based parser combinators**
  Extends parser-combinator techniques to operate on token streams rather than raw strings.

- **WHILE-language interpreter**
  Supports assignments, arithmetic expressions, boolean expressions, `if`/`else`, `while`, I/O-style operations, and block-based execution.

- **Regular-expression derivative lexer**
  Reuses and extends a lexer built from first principles using regular-expression derivatives and token capture.

- **JVM compilation**
  Generates JVM-oriented assembly output for WHILE programs, with sample `.j` files included in the repository.

- **Representative benchmark programs**
  Includes Collatz, Fibonacci, factorization, prime generation, factorial, and loop examples.

## Repository Layout

```text
cw3/
  cw02.sc          Lexer support reused by the parser
  cw03.sc          Parser and interpreter implementation
  *.while          Sample WHILE-language programs

cw4/
  cw04.sc          JVM compiler implementation
  *.while          Source programs
  *.j              Generated JVM assembly output
  jasmin.jar       Assembler dependency included in repo
```

## What This Project Demonstrates

- parser combinator design in Scala
- token-based parsing on top of a custom lexer
- AST construction for arithmetic, boolean, and statement-level languages
- interpreter implementation for a small imperative language
- code generation targeting the JVM through Jasmin-style assembly

## Sample Programs

- `collatz.while`, `collatz2.while`
- `fib.while`
- `factors.while`
- `primes.while`
- `factorial.while`
- `forloop1.while`, `forloop2.while`
- `break.while`

The `cw4` directory also includes generated `.j` outputs for several programs.

## Main Files

- [`cw3/cw03.sc`](./cw3/cw03.sc): parser combinators, ASTs, and interpreter logic
- [`cw4/cw04.sc`](./cw4/cw04.sc): compiler and JVM code-generation logic

## Notes

- This is a cleaned public version of an academic project.
- The code is useful as a portfolio artifact for compiler, PL, and language-tooling work because it includes both execution and code-generation components.
