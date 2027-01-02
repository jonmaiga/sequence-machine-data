#!/usr/bin/env python3
"""Quick checks of the proof files and tactics of a pull request, without Lean: the rules of CONTRIBUTING.md that can
be read from the text. Building the files, checking their axioms and trying the tactics are separate steps.

usage: check_proofs.py [--repo DIR] [--base REV] [--head REV] [--author LOGIN] [FILE ...]

Without FILEs it checks the files that --head (default HEAD) changes from --base (default HEAD^1). With FILEs it
checks those files, e.g. before a commit. --author is the GitHub login of the author of a pull request: changing a
proof file that lean/contributors.tsv of --base lists for that login is not reported.

A proof file holds one theorem, the one its path names: lean/Proof/Axxx/Axxxxxx.lean the anchor of the sequence,
lean/Proof/Axxx/Axxxxxx/P<hash>.lean the proof of the Spec of one of its programs. So a proof that no longer builds
takes no other theorem with it, and two pull requests do not change the same file. lean/Proof/Axxx/Axxxxxx/Facts.lean
holds facts, theorems about the sequence whose statements name no program: what other files use of it. Files depend
on each other through anchors and facts only, the helpers of an anchor or a facts file are private.

A refutation is lean/Refuted/Axxx/Axxxxxx/P<hash>.lean, with one theorem `Axxxxxx.P<hash>.incorrect`, the negation of
the Spec of the program. It is checked once and the program is removed after that: the file is the record.

A tactic is lean/Tactics/<name>.tactic, a script with slots that the release fills in for each claim it tries the
tactic on, and lean/Tactics/tactics.tsv lists the tactics by number. A pull request appends tactics to the list, the
script of a tactic is never changed: it is part of the keys of the proofs that the tactic found. A listed tactic
without such a file is a function of Lean, lean/Tactics/<name>.lean, that writes the script for a claim, with what
these functions share in lean/Tactics/Shared/: the project's own, a pull request adds or changes none.

A lemma file is lean/Tactics/Lib/<Name>.lean, definitions and theorems for the scripts of tactics, which name it in
lines `import Tactics.Lib.<Name>` between their description and the script. It is added with its tactic and, as the
script, never changed: it is part of the same keys. Every module with a proof by the tactic imports it, next to the
proofs of other tactics, so it must not change what these see: it brings no module of Mathlib that they do not have,
no attributes, instances or notation, and its names are in the namespace Tactics.Lib.<Name>.

It looks up programs and sequences in lean/Prog and lean/Seq of --repo (default: the repository of the working
directory), from the working tree or, when a file is not checked out, from --head.

Under GitHub Actions it writes annotations and a summary ($GITHUB_STEP_SUMMARY). The exit code is 1 when there is an
error.

Compiling a Lean file can run code. The script reports the syntax it knows to do that, but a list of words is never
complete: build a file that passed in a sandbox all the same.

Three readers of a file must agree: Lean, this script, and the release, which finds the theorems with regular
expressions (lean::findSpecProofs, findAnchors and namedPrograms in sequencedb). Where they could read a file
differently, so that one sees code or a theorem that another does not, the file is rejected, e.g. for a `"` in a `«»`
name or a command that does not start its line.
"""

import argparse
import bisect
import functools
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field

# ---- Tables, printed by lean_tables.lean from the syntax of Lean and Mathlib. Paste its output here.

# The words that start a command.
COMMAND_WORDS = r"""
abbrev add_aesop_rules alias assert_no_sorry assert_not_exists assert_not_imported attribute axiom binder_predicate
builtin_cbv_simproc builtin_cbv_simproc_decl builtin_cbv_simproc_pattern% builtin_dsimproc builtin_dsimproc_decl
builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl builtin_simproc_pattern% cbv_simproc
cbv_simproc_decl cbv_simproc_pattern% class coinductive compile_def% compile_inductive% declare_aesop_exception
declare_aesop_rule_sets declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab
declare_command_config_elab_legacy declare_config_elab declare_config_elab_legacy declare_core_config_elab
declare_int_theorems declare_simp_like_tactic declare_sint_simprocs declare_syntax_cat declare_term_config_elab
declare_uint_simprocs declare_uint_theorems def def_eval_config_item def_wanted deprecate deprecated_module
deprecated_syntax derive_eval_expr_instance_using_meta_eval deriving docs_to_verso dsimproc dsimproc_decl elab
elab_rules elab_stx_quot end end_local_scope ensure_eval_expr_instance ensure_eval_term_expr_instances
ensure_eval_term_instance erase_aesop_rules example export extend_docs gen_injective_theorems% grind_annotated
grind_pattern grind_propagator guard_min_heartbeats import include inductive infix infixl infixr init_grind_norm
init_quot initialize initialize_simps_projections initialize_simps_projections? insert_to_additive_translation
insert_to_dual_translation instance instance_wanted irreducible_def lemma library_note local lrat_proof macro
macro_rules meta mk_iff_of_inductive_prop mutual name_poly_vars name_power_vars namespace noncomputable nonrec
norm_cast_add_elim notation notation3 omit opaque open partial postfix prefix private proof_wanted protected public
recall recall? recommended_spelling register_builtin_option register_error_explanation register_grind_attr register_hint
register_label_attr register_linter_set register_option register_simp_attr register_sym_dsimp register_sym_simp
register_tactic_tag register_try?_tactic reset_grind_attrs% run_cmd run_elab run_meta scoped seal section
set_library_suggestions set_option show_panel_widgets simproc simproc_decl simproc_pattern% structure sudo
suppress_compilation syntax tactic_extension theorem theorem_wanted to_additive_name_hint to_dual_insert_cast
to_dual_insert_cast_fun to_dual_name_hint unif_hint universe unlock_limits unsafe unseal unset_option
unsuppress_compilation variable variable? variables whatsnew with_weak_namespace
""".split()

# Notations that end in the letters or digits of a name: Lean reads `≤max` as `≤m` and `ax`.
GLUE_TOKENS = r"""
<i <m <r =Q =QL [MOD [PMOD [SMOD [X]_ [ZMOD \displaymath \math d⁄dX |_ |_ₕ |_ₗ ~m ~r ×ℂ λ_ ⁻¹'o ₂F₁ ℕ∞ω ℚ≥0 ℝ≥0 →*o →*₀o
→+*o →+o →CO →CP →C_c →Co →C₀ →bᵢ →g →o →qᵢ →r →ⁱL →ₐc →ₗc ↪g ↪o ↪r ∂L ∂R ∂𝔻 ∘L ∘SL ∣_ ∫⋯∫⁻_ ≃*o ≃+*o ≃+o ≃g ≃o ≃r ≤c ≤i
≤m ≤r ≤s ≺i ≼i ⊕g ⊤_ ⊥_ ⋙q ⋙rq ⟫_ ⥤q ⥤rq 𝟙_ 𝟙rq 𝟭q 𝟭rq
""".split()

# Notations that end in `'`, no names.
QUOTE_TOKENS = r"""
#' #check' '' =' ×' Σ' Σₗ' ⁻¹' ∀' ∃' ∏' ∑' ∘' ⊕' ⊗' ⟧'
""".split()

# ---- Rules

NOT_ALLOWED = 'A command that is not allowed, see "Allowed commands" in CONTRIBUTING.md'
RUNS_CODE = 'Nothing that runs code, reads files or uses the network while Lean compiles the file'

# The rule that a word breaks wherever it is: a word that starts a command, or one with a rule of its own. Many of
# the latter are tactics and terms, no reserved words in Lean: a hypothesis of such a name needs another name.
# `open` is allowed anywhere, also as `open ... in` in a proof. `scoped` comes after it, or before a command that is
# reported itself.
RULES = {word: NOT_ALLOWED for word in COMMAND_WORDS if word not in ('open', 'scoped')}
RULES.update((word, rule) for rule, words in (
    ('No `sorry` or `admit`', 'sorry admit stop sorryAx lcProof'),
    ('No `axiom`', 'axiom'),
    ('No `native_decide` (plain `decide` is fine)',
     'native_decide native bv_decide ofReduceBool ofReduceNat trustCompiler'),
    # They search Mathlib again in every build, slowly and with many threads, and can find another step after an
    # upgrade. Not `hint`, a name of hypotheses (`hint : 0 < n`).
    ('No search tactic: write the step it prints, "Try this: ..."', 'exact? apply? rw? rw_search observe observe?'),
    # The last four are the first part of a name, e.g. `IO.Process.run` or `open Lean`.
    (RUNS_CODE, 'run_cmd run_elab run_meta run_tac run_tacq run_conv by_elab by_elabq eval% include_str idbg trace '
                'success_if_fail_with_msg mk_rpc_widget% with_panel_widgets plausible polyrith '
                'Lean IO System ProofWidgets'),
    ('No macros or metaprograms', 'macro macro_rules syntax elab elab_rules declare_syntax_cat simproc dsimproc '
                                  'simproc_decl dsimproc_decl initialize builtin_initialize'),
    ('No instances', 'instance deriving'),
    ('No attributes', 'attribute'),
    ('No notation but `local notation`', 'infix infixl infixr prefix postfix notation3'),
    ('No `unsafe`, `partial` or `opaque`', 'unsafe partial opaque'),
    ('No `_root_`: write the theorem at the top level instead', '_root_'),
) for word in words.split())

# Command words that are allowed, but only where COMMAND below has them: at the start of a line.
LINE_START_WORDS = {'import', 'theorem', 'lemma', 'def', 'abbrev', 'private', 'noncomputable', 'local', 'notation',
                    'namespace', 'end'}

# ---- Lean as text

# The characters of a Lean name (isIdFirst and isIdRest in Init/Meta/Defs.lean): ASCII letters and `_`, Greek but
# λ Π Σ, letter-like symbols such as ℕ and Latin letters with accents, then also digits, subscripts, ' ! and ?.
# Python's \w is another set, e.g. it has λ.
LETTER = (r'a-zA-Z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe'
          r'\u2100-\u214f\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff\u0100-\u017f')
REST = LETTER + r"0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
NAME = f'[{LETTER}][{REST}]*(?:\\.[{LETTER}][{REST}]*)*'
# A number ends where its digits end, `2sorry` is `2 sorry`.
NUMBER = (r'0[bB](?:_*[01])+|0[oO](?:_*[0-7])+|0[xX](?:_*[0-9a-fA-F])+'
          r'|[0-9](?:_*[0-9])*(?:\.[0-9](?:_*[0-9])*)?(?:[eE][+-]?[0-9](?:_*[0-9])*)?')


def alternatives(tokens):
    """A pattern for one of the tokens, the longest first."""
    return '|'.join(re.escape(token) for token in sorted(tokens, key=len, reverse=True))


# A `'` after a name is part of the name. Else Lean reads a character, and where there is none it stops and goes on
# two characters later: that can be inside a comment of this script, or inside a name. So a `'` is only allowed
# - in a character such as 'a', after a space, `(`, `,` or `[`: no notation ends in a `'` after one of these,
# - in `xs[i]'h` of Lean itself,
# - in a notation of QUOTE_TOKENS with QUOTE_AFTER after it: Lean has the notation only with the right import or
#   `open`, without it the two characters are the space and the first one of a plain name, or a bracket.
CHARACTER = r"(?<=[ \n(,\[])'(?:[^\\'\"\n]|\\[nt\\'])'"
QUOTE_AFTER = re.compile(rf' (?:[({{⟨\[↑¬0-9]|([{LETTER}][{LETTER}0-9]*)(?![{REST}.]))')
# The names of a text, in group 1. Numbers and characters are matched so that no name is found inside them. Group 2
# is a notation of QUOTE_TOKENS, group 3 any other `'`.
LEXEME = re.compile(f"({NAME})|{NUMBER}|\\]'|({alternatives(QUOTE_TOKENS)})|{CHARACTER}|(')")
# A notation of GLUE_TOKENS, in group 1, with more characters of a name after it.
GLUE = re.compile(f'({alternatives(GLUE_TOKENS)})[{REST}]+')

# An allowed command at the start of a line: its keywords, and after them what the command needs.
COMMAND = re.compile(rf'''
    (?P<head> import (?= [ ]+ (?P<module>\S+) \s* $ )
            | namespace (?= [ ]+ (?P<namespace>{NAME}) \s* $ )
            | end (?= (?: [ ]+ (?P<end>{NAME}) )? \s* $ )
            | (?: (?:private[ ]+)? (?:theorem|lemma)
                | (?:private[ ]+|(?P<public>)) (?:noncomputable[ ]+)? (?:def|abbrev) )  # public: in lemma files only
              (?= [ ]+ (?: (?P<declared>{NAME}) | \S ) )
            | local[ ]+notation
            | open
            | set_option )
    (?! [{REST}.] )''', re.X)
# A line that continues a declaration may also start at the margin with one of these.
CONTINUATION = re.compile(rf'(?:where|termination_by|decreasing_by)(?![{REST}.])|[|)\]}}⟩]')
# `module` and `prelude` are words of the header of a file, later `module` is a tactic.
HEADER_WORD = re.compile(rf'\s*(module|prelude)(?![{REST}.])')

ALLOWED_IMPORT = re.compile(
    r'(?:Mathlib(?:\.[\w.]+)?|Batteries(?:\.[\w.]+)?|SequenceMachineLib(?:\.[\w.]+)?|Seq\.[\w.]+'
    r'|Prog\.A[0-9]{3}\.A[0-9]{4}|Proof\.Lib(?:\.[\w.]+)?)', re.A)
# Of a lemma file: what the modules with the proofs of tactics have anyway.
LEMMA_IMPORT = re.compile(r'Mathlib\.Tactic|SequenceMachineLib(?:\.\w+)?|Tactics\.Lib\.\w+', re.A)
SET_OPTION = re.compile(rf'set_option\s+maxHeartbeats\s+[1-9][0-9]*\s+in(?![{REST}.])')
# A string may only be the symbol of a `local notation`: a name, symbols, or a name and then symbols. A symbol with
# letters after other characters, a quote or the start or end of a comment would change how Lean reads the text after
# it.
NOTATION_SYMBOL = re.compile(rf' *(?=\S)(?!.*(?:--|/-|-/))(?:[{LETTER}][{REST}]*)?[^{REST}\s"\\`«»{{]* *')
# Symbols that are not allowed anywhere, with their rule.
SYMBOL_RULES = (
    (re.compile(r'#[A-Za-z_]{2,}'), 'No commands that start with `#` (for the card of a Finset, write `Finset.card`)'),
    (re.compile(r'@\['), 'No attributes'),
    (re.compile('`.*'), 'No quoted names or syntax, they are for metaprograms'),
    (re.compile('[«»]'), 'No `«»` names'),
)
# Tabs (Lean rejects them), control characters and characters that do not show, e.g. the ones that reorder text.
INVISIBLE = re.compile('[\x00-\x09\x0b\x0c\x0e-\x1f\x7f-\x9f\xa0\xad\u061c\u1680\u180e\u2000-\u200f\u2028-\u202f'
                       '\u205f-\u206f\u3000\ufeff\ufff9-\ufffb\U000e0000-\U000e007f]|\r(?!\n)')

# A proof file: the anchor of a sequence, the proof of one of its programs (group 3, the hash), or its facts (group
# 4). The folder is the start of the id of the sequence.
PROOF_PATH = re.compile(r'lean/Proof/(A[0-9]{3})/(\1[0-9]{3})(?:/(?:P([0-9]+)|(Facts)))?\.lean$')
# A refutation: the proof that a program (group 3, the hash) is wrong for its sequence. No file imports one.
REFUTED_PATH = re.compile(r'lean/Refuted/(A[0-9]{3})/(\1[0-9]{3})/P([0-9]+)\.lean$')
# A lemma file of tactics.
LEMMA_PATH = re.compile(r'lean/Tactics/Lib/([A-Z][A-Za-z0-9]{0,39})\.lean$')
PROOF_PATHS = ('`lean/Proof/Axxx/Axxxxxx.lean` (the anchor of a sequence), `lean/Proof/Axxx/Axxxxxx/P<hash>.lean` '
               '(the proof of a program), `lean/Proof/Axxx/Axxxxxx/Facts.lean` (facts about a sequence) and '
               '`lean/Refuted/Axxx/Axxxxxx/P<hash>.lean` (the proof that a program is wrong)')
# The kinds of proof files that other files may import, for their anchor or their facts: all else in them is private.
# Nothing imports the proof of a program, so that one that breaks blocks no other file.
IMPORTABLE = ('anchor', 'facts')
ONE_THEOREM = 'A proof file holds one theorem, the one of its path'
# The theorem of a refutation as this script finds it, in the text without comments.
REFUTED_THEOREM = re.compile(r'theorem\s+(A\d{6})\.P(\d+)\.incorrect\b', re.A)
# A comment of a refutation: the n of the Spec where the program differs from the sequence, for the site.
REFUTED_INDEX = re.compile(r'^-- n = ([0-9]+)[ \t]*$', re.M)
# A line of lean/contributors.tsv: the file, in lean/, and the GitHub login.
LEDGER_LINE = re.compile(r'((?:Proof|Refuted|Tactics)/[^\t\n]+)\t([^\t\n]+)(?:\t|$)', re.M)
# The theorems and programs as the release finds them, the theorems in the text without comments. re.ASCII:
# std::regex reads bytes, its \d, \s and \b know ASCII only.
RELEASE_THEOREM = re.compile(r'theorem\s+(A\d{6})\.(?:P(\d+)\.correct|anchor)\b', re.A)
RELEASE_PROGRAM = re.compile(r'(A\d{6})\.P(\d+)', re.A)
# What opens the definition of a sequence: its name in the lemmas of a tactic such as `simp [A000045]`, or after
# `unfold` and `delta`. A name with a dot after it is one of its theorems, e.g. `A000045.anchor`.
LEMMA_LIST = re.compile(r'\b(?:simp|simp_all|simp_arith|dsimp|simp_rw|rw|rwa|erw|rewrite|nth_rw|nth_rewrite|norm_num|'
                        r'field_simp|push_cast)\b(?:\s+only|\s+\d+|\s*\([^()\n]*\))*\s*\[([^\[\]]*)\]')
UNFOLD = re.compile(r'\b(?:unfold|delta)\b((?:[ \t]+[\w.]+)+)')
SEQUENCE_NAME = re.compile(r'(?<![\w.])(A\d{6})(?![\w.])', re.A)
# The names of lean/Seq: a program, or a sequence with a definition (`def`) or without one (`opaque`).
SEQ_NAME = re.compile(r'^(?:namespace (A\d{6}\.P\d+)$|(def|opaque) (A\d{6}) )', re.M)
# The index of the first term of a sequence, in the comment of its definition.
SEQ_OFFSET = re.compile(r'^Offset (-?\d+), canonical program `(A\d{6})\.P', re.M)

# The standard forms of the statement of an anchor (anchor_form), {A} is its sequence and {n} the variable.
BOUND = r'(?P<bound>\d+ [≤<] {n}|{n} [≥>] \d+)'
EQUATION = (r'\((?P<n>[a-z]) : ℕ\)(?: \([^\s:()]+ : ' + BOUND + r'\))? : '
            r'(?P<cast>\()?{A} (?:{n}|\({n} ?\+ ?(?P<shift>\d+)\))(?(cast) : [ℤℚℝ]\)) = (?P<right>.+)')
RECURRENCE = (r': (?P<values>(?:{A} \d+ = (?:-?\d+|\(-\d+\)) ∧ )+)∀ (?P<n>[a-z])(?: : ℕ)?, (?:' + BOUND + r' → )?'
              r'{A} \({n} ?\+ ?(?P<shift>\d+)\) = (?P<right>.+)')
# The right side of the equation. Outside of brackets, of `if ... then` and of `∑ ... ,` it has only operators that bind
# stronger than `=`: with `∨`, `∈`, `||` or `|>` the claim is another one, `A n = 0 ∨ 0 = 0` is true for every sequence.
CLOSING = {'(': ')', '[': ']', '{': '}', '⟨': '⟩', '⌊': '⌋', '⌈': '⌉', '∑': ',', '∏': ',', 'if': 'then'}
RIGHT_SIDE = re.compile(rf'(?P<open>[(\[{{⟨⌊⌈∑∏]|if(?![{REST}.]))|(?P<name>{NAME})'
                        rf'|(?P<close>[)\]}}⟩⌋⌉])(?:\.(?:{NAME}|[0-9]+))?'  # with a function: `(Nat.digits 2 n).sum`
                        r'|: ?(?:(?:Finset|List|Multiset|Set) )?[ℕℤℚℝℂ] ?(?=[)\]}|,]|=>)'
                        rf'|{NUMBER}|\s+|\^\^\^|⁻¹|[-+*/%!‼√•↑]|\^(?!\^)|(?P<other>.)')
# Words that are no function: they can take the place of the claim or of its proof.
CLAIM_WORDS = set('_ by calc from have let match matches nofun nomatch show suffices where'.split())
# Types that are no numbers, or where different integers are equal: `A n = (0 : ZMod 1)` is true for every sequence. With
# one of them the type of the right side has to be written around it.
OTHER_TYPES = re.compile(r'ZMod|Fin(?![a-z])|BitVec|U?Int[0-9]|USize|ISize|Unit|GaloisField|Quot')
TYPED = re.compile(r': ?[ℕℤℚℝℂ]\)$')

SPECIAL = re.compile(r'/-|--|"')
COMMENT_EDGE = re.compile(r'/-|-/')
STRING_END = re.compile(r'(?:[^"\\]|\\.)*"', re.S)
NOT_NEWLINE = re.compile(r'[^\n]')


def blank(text):
    return NOT_NEWLINE.sub(' ', text)


def strip(text):
    """Reads the comments and strings of a Lean file. Returns
    - code: the text with comments and the contents of strings replaced by spaces, positions and lines stay,
    - kept: the same with the strings kept, what the release reads (lean::withoutComments),
    - strings: (position, content) of each string,
    - problems: (position, rule, detail) of what Lean, the release or this function could read in another way, so
      that code could hide in it."""
    code, kept, strings, problems = [], [], [], []
    n = len(text)
    done = 0
    while (m := SPECIAL.search(text, done)):
        i = m.start()
        if m.group() == '"':
            # r"..." and r#"..."# have no escapes, '"' and '\"' start no string.
            before = text[max(0, i - 2):i]
            if before.endswith(('r', '#')):
                problems.append((i, 'No raw strings', ''))
            if before.endswith(("'", "'\\")):
                problems.append((i, 'No `"` after a `\'`', ''))
            end = STRING_END.match(text, i + 1)
            if end:
                j = end.end()
                strings.append((i, text[i + 1:j - 1]))
                code.append(text[done:i + 1] + blank(text[i + 1:j - 1]) + '"')
            else:
                problems.append((i, 'A string without an end', ''))
                j = n
                code.append(text[done:i + 1] + blank(text[i + 1:]))
            kept.append(text[done:j])
        else:
            # Lean starts a comment only between tokens: `<--` is `<-` and `-`.
            if i > 0 and text[i - 1] not in ' \n':
                problems.append((i, 'Write a space before a comment', f'`{text[i - 1:i + 2]}`'))
            if m.group() == '--':
                j = text.find('\n', i)
                j = n if j < 0 else j
            else:
                # Lean skips the character after `/-`: `/--/` is no whole comment and `/-/-` opens one comment.
                if text[i + 2:i + 4] in ('-/', '/-'):
                    problems.append((i, 'Write a space after the start of a comment', f'`{text[i:i + 4]}`'))
                depth, j = 1, i + 2
                while depth:
                    edge = COMMENT_EDGE.search(text, j)
                    if not edge:
                        problems.append((i, 'A comment without an end', ''))
                        j = n
                        break
                    depth += 1 if edge.group() == '/-' else -1
                    j = edge.end()
            code.append(text[done:i] + blank(text[i:j]))
            kept.append(text[done:i] + blank(text[i:j]))
        done = j
    return ''.join(code) + text[done:], ''.join(kept) + text[done:], strings, problems


def anchor_claim(statement):
    """The claim of the statement of an anchor, `(n : ℕ) : A000045 n = ...`: binders, a colon and the claim. None
    when it has another form, the release leaves such an anchor out (lean::anchorProposition)."""
    opening, closing = '({[⦃', ')}]⦄'
    s = statement.strip()
    i = 0
    while i < len(s) and s[i] in opening:
        # A binder, to the bracket that closes it.
        depth = 0
        while i < len(s):
            depth += (s[i] in opening) - (s[i] in closing)
            i += 1
            if depth == 0:
                break
        if depth:
            return None
        while s[i:i + 1] == ' ':
            i += 1
    if s[i:i + 1] != ':' or s.startswith(':=', i):
        return None
    return s[i + 1:].strip() or None


def right_side(text, seq):
    """What is wrong with the right side of the equation of an anchor, '' for a number that does not depend on the
    sequence."""
    inside = []  # what closes the open brackets
    whole = text.startswith('(')  # whether the first bracket closes at the end
    numbers = True  # whether all types are numbers
    for m in RIGHT_SIDE.finditer(text):
        token, kind = m.group(m.lastgroup or 0), m.lastgroup
        if kind == 'name':
            first = token.split('.')[0]
            if first == seq:
                return 'the sequence is on both sides'
            if re.fullmatch(r'P[0-9]+', first) or re.fullmatch(r'A[0-9]{6}\..+', token):
                return f'it names {tick(token)}, a program or a theorem'
            if first in CLAIM_WORDS:
                return f'it has {tick(first)}'
            numbers = numbers and not OTHER_TYPES.search(token)
        if kind == 'open':
            inside.append(CLOSING[token])
        elif inside and token == inside[-1]:
            inside.pop()
            whole = whole and (bool(inside) or m.end() == len(text))
        elif kind == 'close':
            return 'its brackets do not match'
        elif kind == 'other' and not inside:
            return f'it has {tick(token)} outside of brackets'
        elif token == ':':
            numbers = False
    if inside:
        return 'its brackets do not match'
    if not numbers and not (whole and TYPED.search(text)):
        return 'the type of its right side is not clear, write `(... : ℤ)` around it'
    return ''


def anchor_form(seq, statement, offset, opens=()):
    """Why the statement of an anchor needs a closer look, '' when it has a standard form. Both forms say what every
    term of the sequence is, from its first one (offset) on, so they are not true for any other sequence:
    - an equation, `(n : ℕ) (hn : 1 ≤ n) : A000005 n = ...`, the sequence is not on the right side,
    - first values and a recurrence, `: A000045 0 = 0 ∧ A000045 1 = 1 ∧ ∀ n, A000045 (n + 2) = ...`, with the terms
      before on the right side.
    That the right side is what the OEIS calls the sequence is for a reader. opens are the `open` lines of the file."""
    for line in opens:
        if re.search(r'\bA\d{6}(?:\.P\d+)?(?![\w.])', line, re.A):
            return f'the file has {tick(line)}, with it the statement can use programs by short names'
    equation, recurrence = (re.fullmatch(form.replace('{A}', seq).replace('{n}', '(?P=n)'), statement, re.A)
                            for form in (EQUATION, RECURRENCE))
    m = equation or recurrence
    if not m:
        return 'it is no equation for the n-th term and no recurrence with first values'
    n, bound, shift, right = m.group('n'), m.group('bound') or '0 ≤ n', int(m.group('shift') or 0), m.group('right')
    start = int(re.search(r'\d+', bound).group()) + ('<' in bound or '>' in bound)
    if recurrence:
        # The first step uses shift terms, the values are these and maybe more.
        given = [int(i) for i in re.findall(rf'{seq} (\d+) =', m.group('values'))]
        if len(given) < shift or given != list(range(start, start + len(given))):
            return 'its first values are not the ones that the recurrence starts from'
        # A bound variable can have the name of n.
        if re.search(r'\bfun\b|[∑∏∃∀λ{]', right):
            return 'its recurrence is more than arithmetic'
        # A number for each term before the one on the left side.
        before = '|'.join(map(str, range(shift)))
        right = re.sub(rf'\b{seq} (?:{n}(?![{REST}.])|\({n} ?\+ ?(?:{before})\))', '0', right)
    first = start + shift if equation else start
    if first > offset:
        return f'it says nothing about the terms before n = {first}, the first one is n = {offset}'
    return right_side(right, seq)


# ---- Findings


# The levels of the findings, in the order of the summary, with their marks there. A notice is advice.
MARKS = {'error': '❌', 'warning': '⚠️', 'notice': 'ℹ️'}


@dataclass
class Finding:
    level: str  # one of MARKS
    path: str
    line: int
    rule: str  # the same for all findings of a kind, the summary groups by it
    detail: str = ''  # what this finding is about

    def __str__(self):
        return f'{self.path}:{self.line}: {self.level}: {self.rule}' + (f' ({self.detail})' if self.detail else '')


@dataclass
class Theorem:
    path: str
    line: int
    name: str
    kind: str  # 'spec', 'anchor' or 'refuted'
    statement: str
    program: str = ''
    unusual: str = ''  # of an anchor: why its statement needs a closer look (anchor_form)


@dataclass
class Report:
    findings: dict = field(default_factory=dict)  # by (path, line, rule): one finding of a rule per line
    theorems: list = field(default_factory=list)
    outdated: set = field(default_factory=set)  # the files of proofs whose claim is not open, without their theorems
    facts: list = field(default_factory=list)  # (path, line, name)
    tactics: list = field(default_factory=list)  # (path, description, script) of the tactics that were checked
    new_tactics: list = field(default_factory=list)  # the names of the tactics that the files add

    def add(self, level, path, line, rule, detail=''):
        self.findings.setdefault((path, line, rule), Finding(level, path, line, rule, detail))


class Source:
    """A proof file: the findings at its positions."""

    def __init__(self, path, text, report):
        self.path, self.text, self.report = path, text, report
        self.line_starts = [0] + [newline.end() for newline in re.finditer('\n', text)]
        self.sequence = self.kind = self.theorem = None
        if m := PROOF_PATH.search(path):
            self.sequence, self.kind = m.group(2), kind_of(m)
            # The theorem that the path names, the only one of the file that the release may find. A facts file has
            # none.
            self.theorem = None if self.kind == 'facts' else theorem_of(self.sequence, m.group(3))
        elif m := REFUTED_PATH.search(path):
            self.sequence, self.kind = m.group(2), 'refuted'
            self.theorem = refuted_theorem(self.sequence, m.group(3))
        elif LEMMA_PATH.search(path):
            self.kind = 'lemmas'
        # Whether a `correct` or `anchor` theorem that goes in another file was reported.
        self.misplaced = False
        # Of a facts file: its facts (position, name, statement), and the names of its private definitions.
        self.facts, self.definitions = [], set()

    def line(self, pos):
        return bisect.bisect_right(self.line_starts, pos)

    def rest_of_line(self, pos):
        end = self.text.find('\n', pos)
        return self.text[pos:len(self.text) if end < 0 else end]

    def error(self, pos, rule, detail=''):
        self.report.add('error', self.path, self.line(pos), rule, detail)

    def warning(self, pos, rule, detail=''):
        self.report.add('warning', self.path, self.line(pos), rule, detail)

    def notice(self, pos, rule, detail=''):
        self.report.add('notice', self.path, self.line(pos), rule, detail)

    def reported(self, pos, rule=None):
        """Whether the line has a finding, of this rule if one is given."""
        at = (self.path, self.line(pos))
        return any(key[:2] == at and rule in (None, key[2]) for key in self.report.findings)


def fence(text, least=1):
    """Backticks around Markdown code. The text may come from a pull request: no backticks of it end the code."""
    return '`' * max(least, 1 + max(map(len, re.findall('`+', text)), default=0))


def tick(text, limit=80):
    """The text as Markdown code on one line."""
    text = ' '.join(text.split())
    if not text:
        return ''
    if len(text) > limit:
        text = text[:limit] + '…'
    pad = ' ' if text.startswith('`') or text.endswith('`') else ''
    return f'{fence(text)}{pad}{text}{pad}{fence(text)}'


def lean_files(directory):
    for folder, _, names in os.walk(directory):
        for name in names:
            path = os.path.join(folder, name)
            if name.endswith('.lean') and not os.path.islink(path):
                yield path


# The tree without files, to compare a revision with nothing.
EMPTY_TREE = '4b825dc642cb6eb9a060e54bf8d69288fbee4904'


class Repo:
    """Reads files of the repository: from the working tree, else from the head revision. For a pull request with
    thousands of proofs it runs git a few times, not for every file, and in a partial clone, as of the workflow,
    it fetches the files with a few requests (blobs)."""

    def __init__(self, root, head):
        self.root = root
        self.head = head
        self.loaded = {}  # path -> the text of the file in the head revision, None when it is not there
        self.offsets = {}  # sequence with a definition -> the index of its first term, read with seq

    def git(self, *args, **options):
        """Runs git, the output as bytes: file names and contents of a pull request can be anything."""
        return subprocess.run(['git', '-C', self.root, *args], capture_output=True, **options)

    def blobs(self, rev, paths):
        """{path: the bytes of the file in the revision, None when it is not there}, with two runs of git. A diff
        with the empty tree first: a partial clone then fetches the files with one request, not one by one as they
        are read."""
        paths = sorted(paths)
        for i in range(0, len(paths), 1000):
            self.git('diff', '--numstat', EMPTY_TREE, rev, '--', *paths[i:i + 1000])
        out = self.git('cat-file', '--batch', input=''.join(f'{rev}:{path}\n' for path in paths).encode()).stdout
        found, pos = {}, 0
        for path in paths:
            # `<id> blob <size>` and then the file and a newline, or `<name> missing`.
            end = out.index(b'\n', pos)
            header = out[pos:end].split()
            pos = end + 1
            if len(header) == 3 and header[1] == b'blob':
                found[path] = out[pos:pos + int(header[2])]
                pos += int(header[2]) + 1
            else:
                found[path] = None
        return found

    def load(self, paths):
        """Reads the files that are not in the working tree from the head revision at once, for read."""
        missing = {path for path in paths if path not in self.loaded and not os.path.isfile(os.path.join(self.root, path))}
        for path, data in self.blobs(self.head, missing).items() if missing else ():
            self.loaded[path] = None if data is None else data.decode('utf-8', 'replace')

    @functools.lru_cache(maxsize=None)
    def read(self, path):
        full = os.path.join(self.root, path)
        if os.path.isfile(full):
            with open(full, encoding='utf-8') as f:
                return f.read()
        self.load([path])
        return self.loaded[path]

    @functools.cached_property
    def head_paths(self):
        """The files of lean/ in the head revision."""
        return set(self.git('ls-tree', '-r', '--name-only', '-z', self.head, '--', 'lean').stdout.decode('utf-8', 'replace').split('\0'))

    def exists(self, path):
        return os.path.isfile(os.path.join(self.root, path)) or path in self.head_paths

    @functools.cached_property
    def seq(self):
        """The names of lean/Seq: 'program' for `Axxxxxx.P<hash>`, 'def' or 'opaque' for a sequence."""
        directory = os.path.join(self.root, 'lean', 'Seq')
        if not os.path.isdir(directory):
            raise SystemExit(f'{directory} is not checked out')
        names = {}
        for path in lean_files(directory):
            with open(path, encoding='utf-8') as f:
                text = f.read()
            for program, kind, sequence in SEQ_NAME.findall(text):
                names[program or sequence] = kind or 'program'
            self.offsets.update((sequence, int(offset)) for offset, sequence in SEQ_OFFSET.findall(text))
        return names

    def definition(self, seq):
        """'def' for a sequence with a definition, 'opaque' for an undefined one, None for one that is not there."""
        return self.seq.get(seq)

    def prog_path(self, seq):
        return f'lean/Prog/{seq[:4]}/{seq[:5]}.lean'

    def prog_block(self, seq, hash_):
        """The section of a program in the Prog module of its sequence: its Spec and its proof or a note."""
        text = self.read(self.prog_path(seq))
        start = text.find(f'/-! ## {seq}.P{hash_}\n') if text else -1
        if start < 0:
            return None
        end = text.find('\n/-! ## ', start + 1)
        return text[start:] if end < 0 else text[start:end]

    def program_exists(self, seq, hash_):
        text = self.read(self.prog_path(seq))
        return bool(text and f'\nnamespace {seq}.P{hash_}\n' in text) or self.seq.get(f'{seq}.P{hash_}') == 'program'

    @functools.cached_property
    def proofs(self):
        """The theorems that the release finds in lean/Proof of the working tree, with their files."""
        proofs = {}
        for path in lean_files(os.path.join(self.root, 'lean', 'Proof')):
            with open(path, encoding='utf-8', errors='replace') as f:
                text = f.read()
            # Most files have one in a comment at most: look before the slower strip.
            if RELEASE_THEOREM.search(text):
                for m in RELEASE_THEOREM.finditer(strip(text)[1]):
                    proofs.setdefault(theorem_name(m), []).append(os.path.relpath(path, self.root).replace(os.sep, '/'))
        return proofs

    def other_proofs(self, name, checked):
        """The files of lean/Proof, but the checked ones, where the release finds this theorem."""
        return [path for path in self.proofs.get(name, []) if path not in checked]


def is_proof(path):
    """Whether the path in the repository is one of a proof file or of a refutation."""
    return bool(PROOF_PATH.fullmatch(path) or REFUTED_PATH.fullmatch(path))


def kind_of(m):
    """The kind of the proof file of a match of PROOF_PATH."""
    return 'facts' if m.group(4) else 'program' if m.group(3) else 'anchor'


def statement_of(kept, end):
    """The statement of a theorem: from the end of its name to the first `:=`, as the release reads it."""
    stop = kept.find(':=', end)
    return ' '.join(kept[end:len(kept) if stop < 0 else stop].split())


def theorem_of(seq, hash_):
    """The name of the `correct` theorem of a program, of the anchor of the sequence without a hash."""
    return f'{seq}.P{hash_}.correct' if hash_ else f'{seq}.anchor'


def theorem_name(m):
    """The theorem of a match of RELEASE_THEOREM."""
    return theorem_of(m.group(1), m.group(2))


def proof_path(seq, hash_):
    """The proof file of the `correct` theorem of a program, of the anchor of the sequence without a hash."""
    return f'lean/Proof/{seq[:4]}/{seq}' + (f'/P{hash_}.lean' if hash_ else '.lean')


def refuted_theorem(seq, hash_):
    """The name of the `incorrect` theorem of a program."""
    return f'{seq}.P{hash_}.incorrect'


def refuted_path(seq, hash_):
    """The file of the `incorrect` theorem of a program."""
    return f'lean/Refuted/{seq[:4]}/{seq}/P{hash_}.lean'


# ---- The checks of a file


def read_code(src):
    """The code of a file (strip) with what it cannot have anywhere reported: characters that do not show, and
    comments and strings that Lean, this script or the release could read in another way. Returns code, kept and
    strings."""
    for hit in INVISIBLE.finditer(src.text):
        src.error(hit.start(), 'No tabs, control characters or characters that do not show',
                  f'U+{ord(hit.group()):04X}')
    code, kept, strings, problems = strip(src.text)
    for problem in problems:
        src.error(*problem)
    return code, kept, strings


def check_file(repo, path, text, report):
    """All checks of a proof file or a lemma file, the findings and the `correct` and `anchor` theorems go into the
    report."""
    src = Source(path, text, report)
    code, kept, strings = read_code(src)
    for pos, content in strings:
        if not NOTATION_SYMBOL.fullmatch(content):
            src.error(pos, 'A string is only the symbol of a `local notation`: a name, symbols, or a name and then '
                           'symbols', tick(f'"{content}"'))

    in_place, margin, declared = check_commands(repo, src, code, kept)
    check_words(src, code, in_place)
    if src.kind == 'facts':
        check_facts(src, strings)
    release = list(RELEASE_THEOREM.finditer(kept))
    refutations = list(REFUTED_THEOREM.finditer(kept))
    names = [theorem_name(found) for found in release] + [refuted_theorem(*found.groups()) for found in refutations]
    # A file with another theorem is reported with the path where that one goes.
    if src.theorem and not src.misplaced and src.theorem not in names:
        src.error(0, 'The file does not have the theorem of its path', f'`theorem {src.theorem}`')
    for pos in margin:
        if not src.reported(pos):
            src.error(pos, 'Indent the lines of a command after its first', tick(src.rest_of_line(pos)))

    # What the release finds must be one of the theorems above. One that does not start its line is reported already.
    for found in release + refutations:
        if found.start() not in declared and not src.reported(found.start(), NOT_ALLOWED):
            src.error(found.start(), 'The release would take this for a `correct`, `incorrect` or `anchor` theorem, '
                                     'write it at the start of a line', tick(src.rest_of_line(found.start())))

    if path in report.outdated or src.kind == 'lemmas':
        return
    if src.kind == 'refuted':
        if not REFUTED_INDEX.search(text):
            src.notice(0, 'No comment line `-- n = <index>`, the n of the Spec where the program differs from the '
                          'sequence: the site then cannot say where the program fails')
    else:
        # A refutation is checked once, it does not have to last.
        check_opened(src, code)

    # Programs named in the file must exist, else it does not build. Also in a comment: the release keeps them.
    named = {}
    for hit in RELEASE_PROGRAM.finditer(text):
        named.setdefault(hit.groups(), hit.start())
    for (seq, hash_), pos in named.items():
        if not repo.program_exists(seq, hash_):
            src.error(pos, 'The file names a program that is not in Prog or Seq, in its code or in a comment: it may '
                           'have been replaced in a release, work on the current main', f'`{seq}.P{hash_}`')


def check_opened(src, code):
    """A notice for the other sequences whose definitions or programs the file opens: a new program of one of them
    breaks the proof, the facts and the anchor of a sequence last."""
    opened = [(m.start(), m.group(1)) for m in RELEASE_PROGRAM.finditer(code)]
    opened += [(m.start(1) + name.start(), name.group(1)) for m in [*LEMMA_LIST.finditer(code), *UNFOLD.finditer(code)]
               for name in SEQUENCE_NAME.finditer(m.group(1))]
    opened = [(pos, seq) for pos, seq in opened if seq != src.sequence]
    if opened:
        src.notice(min(opened)[0], 'Opens the definition or a program of another sequence: prefer its facts or its '
                                   'anchor, they last when it gets another program',
                   ', '.join(f'`{seq}`' for seq in sorted({seq for _, seq in opened})))


def check_commands(repo, src, code, kept):
    """The commands at the start of a line: imports, namespaces and theorems. Returns the positions of the command
    keywords that are where they are allowed, of the other lines that start at the margin, and of the `theorem` and
    `lemma` keywords."""
    in_place, margin, declared = set(), [], set()
    namespaces = []  # the open ones, (name, position)
    seen_command = False
    for line in re.finditer(r'^\S.*', code, re.M):
        pos, m = line.start(), COMMAND.match(line.group())
        if not m or (m.group('public') is not None and src.kind != 'lemmas'):
            # A continuation, or a command that the checks below report.
            if not CONTINUATION.match(line.group()):
                margin.append(pos)
            continue
        keyword = m.group('head').split()[-1]
        in_place.update(pos + word.start() for word in re.finditer(r'\S+', m.group('head')))
        if keyword == 'import':
            module, what = m.group('module'), tick('import ' + m.group('module'))
            if seen_command:
                src.error(pos, 'Imports go at the top of the file', what)
            file = 'lean/' + module.replace('.', '/') + '.lean'
            # A proof file by its path, the path of the module unless that is written with a `/`.
            proof = None if '/' in module else PROOF_PATH.fullmatch(file)
            if src.kind == 'lemmas' and not LEMMA_IMPORT.fullmatch(module):
                src.error(pos, 'A lemma file imports only Mathlib.Tactic, SequenceMachineLib and other lemma files', what)
            elif proof and kind_of(proof) not in IMPORTABLE:
                src.error(pos, 'Do not import the proof of a program, of lean/Proof only anchors, facts and `Proof.Lib`',
                          what)
            elif src.kind != 'lemmas' and not proof and not ALLOWED_IMPORT.fullmatch(module):
                src.error(pos, 'Import only Mathlib, Batteries and the modules of this repository', what)
            elif not module.startswith(('Mathlib', 'Batteries')) and not repo.exists(file):
                src.error(pos, 'The imported module does not exist', what)
            continue
        seen_command = True
        if keyword == 'namespace':
            namespaces.append((m.group('namespace'), pos))
        elif keyword == 'end' and not namespaces:
            src.error(pos, '`end` without a `namespace`')
        elif keyword == 'end':
            closed, opened = m.group('end'), namespaces.pop()[0]
            if closed and closed != opened:
                src.error(pos, '`end` closes another namespace', f'`end {closed}` closes `namespace {opened}`')
        elif src.kind == 'lemmas' and m.group('declared'):
            full = '.'.join([name for name, _ in namespaces] + [m.group('declared')])
            own = 'Tactics.Lib.' + LEMMA_PATH.search(src.path).group(1)
            if not m.group('head').startswith('private') and not full.startswith(own + '.'):
                src.error(pos, 'A public definition or theorem of a lemma file is in the namespace of the file',
                          f'`{full}` is not in `namespace {own}`')
        elif keyword in ('theorem', 'lemma') and m.group('declared'):
            declared.add(pos + m.end('head') - len(keyword))
            check_theorem(repo, src, kept, pos, m, [name for name, _ in namespaces])
        elif keyword in ('def', 'abbrev') and m.group('declared'):
            src.definitions.add(m.group('declared'))
    for name, pos in namespaces:
        src.error(pos, '`namespace` without `end`', f'`namespace {name}`')
    return in_place, margin, declared


def check_theorem(repo, src, kept, pos, m, namespaces):
    """A `theorem` or `lemma` at the start of a line, in these namespaces: a helper, or a `correct`, `incorrect` or
    `anchor` theorem with the name, the statement and the program that the release needs. m is its COMMAND match, pos
    its line."""
    words = m.group('head').split()
    private, keyword, name = words[0] == 'private', words[-1], m.group('declared')
    end = pos + m.end('declared')
    full = '.'.join(namespaces + [name])
    intended = re.search(r'(?:^|\.)(?:(A[0-9]{6})\.)?(?:P([0-9]+)\.(correct|incorrect)|anchor)$', full)
    if not intended:
        # The release finds `theorem A000045.anchor` also in `private theorem A000045.anchor'`.
        start = pos + m.end('head') - len(keyword)
        if RELEASE_THEOREM.match(kept, start) or REFUTED_THEOREM.match(kept, start):
            src.error(pos, 'Give the helper another name: the release takes a name that starts with '
                           '`Axxxxxx.P<hash>.correct`, `Axxxxxx.P<hash>.incorrect` or `Axxxxxx.anchor` for that theorem',
                      f'`{name}`')
        elif src.kind == 'facts' and not private:
            check_fact(src, kept, pos, name, end, namespaces)
        elif src.kind in IMPORTABLE and not private:
            src.error(pos, 'Make the helpers of an anchor file `private`: other files use its anchor only', f'`{name}`')
        elif not private and not namespaces:
            src.warning(pos, 'Make helpers `private` or put them in a namespace of their own', f'`{name}`')
        return
    seq, hash_, word = intended.groups()
    if seq is None:
        src.error(pos, 'Name the sequence in the theorem: `theorem Axxxxxx.P<hash>.correct`, '
                       '`theorem Axxxxxx.P<hash>.incorrect` or `theorem Axxxxxx.anchor`', f'`{full}`')
        return
    expected = refuted_theorem(seq, hash_) if word == 'incorrect' else theorem_of(seq, hash_)
    if namespaces or name != expected:
        src.error(pos, 'Write `correct`, `incorrect` and `anchor` theorems outside any namespace, with their full name: '
                       'the release only finds that form. The short names of the namespace still work in the theorem.',
                  f'write `theorem {expected}`' + (f' outside `namespace {".".join(namespaces)}`' if namespaces
                                                    else f', not `{name}`'))
        return
    if private or keyword != 'theorem':
        src.error(pos, 'Write `theorem`, not `lemma` or `private theorem`', f'`{" ".join(words)} {name}`')
        return
    if kept[end:end + 1].strip() not in ('', ':', '(', '{', '[', '⦃'):
        src.error(pos, 'Write a space after the name of the theorem, it has no universe parameters', f'`{name}`')
        return
    statement = statement_of(kept, end)
    if word == 'incorrect':
        check_refutation(repo, src, pos, name, statement, seq, hash_)
        return
    if src.kind == 'facts':
        src.error(pos, 'A facts file holds facts, no `correct` or `anchor` theorem',
                  f'`{name}` goes in {proof_path(seq, hash_)}')
    if src.theorem and name != src.theorem:
        src.misplaced = True
        src.error(pos, ONE_THEOREM,
                  f'`{name}` goes in {proof_path(seq, hash_)}, this is the file of `{src.theorem}`')
    if not hash_:
        definition, unusual = repo.definition(seq), ''
        if definition != 'def':
            src.error(pos, 'An undefined (opaque) sequence cannot have an anchor' if definition
                      else 'The sequence has no definition in lean/Seq', seq)
        # Else the release leaves the anchor out.
        if not anchor_claim(statement) or not re.search(rf'\b{seq}\b', statement, re.A):
            src.error(pos, 'The statement of an anchor is binders and a claim about its sequence, e.g. '
                           '`(n : ℕ) : A000045 n = (Nat.fib n : ℤ)`', f'`{name}` states {tick(statement, 60)}')
        elif definition == 'def':
            unusual = anchor_form(seq, statement, repo.offsets[seq], re.findall(r'^open\b.*', kept, re.M))
            if unusual:
                src.warning(pos, 'The statement of the anchor has no standard form, see "The statement of an anchor" in '
                                 'CONTRIBUTING.md: it could be true for any sequence, we have to read it closely',
                            f'`{name}`: {unusual}')
        src.report.theorems.append(Theorem(src.path, src.line(pos), name, 'anchor', statement, unusual=unusual))
        return
    # Lean reads the statement of `theorem A.P.correct` in the namespaces `A.P` and `A`.
    if statement not in (f': {seq}.P{hash_}.Spec', f': P{hash_}.Spec', ': Spec'):
        src.error(pos, 'The statement of a `correct` theorem is the `Spec` of its program',
                  f'`{name}` states {tick(statement.lstrip(": "), 60)}, not `{seq}.P{hash_}.Spec`')
    block = repo.prog_block(seq, hash_) or ''
    # A release since the author wrote the proof can do both. It leaves the file out and no other file imports it: no
    # reason to fail the rest of a pull request.
    outdated = ''
    if f'def P{hash_}.Spec' not in block:
        outdated = 'The claim is not in Prog, a release may have replaced the program: remove the file, or correct its hash'
    elif re.search(rf'^theorem P{hash_}\.correct\b', block, re.M):
        outdated = 'The release already proves the claim itself: remove the file'
    if outdated and name == src.theorem:
        src.warning(pos, outdated, f'`{seq}.P{hash_}.Spec` in {repo.prog_path(seq)}')
        src.report.outdated.add(src.path)
        return
    formula = re.search(r'^`(.*)`$', block, re.M)
    src.report.theorems.append(Theorem(src.path, src.line(pos), name, 'spec', statement,
                                       formula.group(1) if formula else ''))


def check_refutation(repo, src, pos, name, statement, seq, hash_):
    """An `incorrect` theorem with the name that the release finds: the refutation of the program, in the file of its
    path in lean/Refuted, with the negation of the Spec as its statement, about a claim that is open."""
    if src.kind != 'refuted':
        src.error(pos, 'An `incorrect` theorem is a refutation, it goes in a file of lean/Refuted',
                  f'`{name}` goes in {refuted_path(seq, hash_)}')
        return
    if name != src.theorem:
        src.misplaced = True
        src.error(pos, ONE_THEOREM, f'`{name}` goes in {refuted_path(seq, hash_)}, this is the file of `{src.theorem}`')
        return
    # Lean reads the statement of `theorem A.P.incorrect` in the namespaces `A.P` and `A`.
    negated = statement[1:].strip() if statement.startswith(':') else ''
    if not negated.startswith('¬') or negated[1:].strip() not in (f'{seq}.P{hash_}.Spec', f'P{hash_}.Spec', 'Spec'):
        src.error(pos, 'The statement of an `incorrect` theorem is the negation of the `Spec` of its program',
                  f'`{name}` states {tick(statement.lstrip(": "), 60)}, not `¬ {seq}.P{hash_}.Spec`')
    block = repo.prog_block(seq, hash_) or ''
    claim = f'`{seq}.P{hash_}.Spec` in {repo.prog_path(seq)}'
    if f'def P{hash_}.Spec' not in block:
        src.error(pos, 'The claim is not in Prog, a release may have replaced or removed the program: remove the file, '
                       'or correct its hash', claim)
        return
    if re.search(rf'^theorem P{hash_}\.correct\b', block, re.M) or repo.exists(proof_path(seq, hash_)):
        src.error(pos, 'The claim has a proof, so the file cannot build on the current main: remove it. A release may '
                       'have changed the definition of the sequence', claim)
        return
    formula = re.search(r'^`(.*)`$', block, re.M)
    src.report.theorems.append(Theorem(src.path, src.line(pos), name, 'refuted', statement,
                                       formula.group(1) if formula else ''))


def check_fact(src, kept, pos, name, end, namespaces):
    """A public theorem of a facts file, a fact: named for the sequence of the file, with a statement about the
    sequence that names no program. So the statement stays as it is when the sequence gets another canonical program,
    and only the proof of the fact needs an update."""
    if namespaces or not name.startswith(src.sequence + '.'):
        src.error(pos, 'A public theorem of a facts file is a fact of its sequence, outside any namespace: '
                       '`theorem Axxxxxx.<name>`. Make the helpers `private`.',
                  f'`{".".join(namespaces + [name])}` in the facts of {src.sequence}')
        return
    statement = statement_of(kept, end)
    if not re.search(rf'\b{src.sequence}\b', statement, re.A):
        src.error(pos, 'The statement of a fact is about its sequence', f'`{name}` does not mention {src.sequence}')
    if re.search(r'(?<![A-Za-z0-9_])P[0-9]+\b', statement, re.A):
        src.error(pos, 'The statement of a fact names no program, only its proof may', f'`{name}`')
    src.facts.append((pos, name, statement))
    src.report.facts.append((src.path, src.line(pos), name))


def check_facts(src, strings):
    """The facts of a facts file together: there is one, and no statement hides a program behind a local notation
    or a private definition of the file, which other files do not have."""
    if not src.facts:
        src.error(0, 'A facts file has no fact', f'a public `theorem {src.sequence}.<name>`')
    hidden = {content for _, content in strings} | src.definitions
    # Any of these names on its own, the longest first: `ab` is not `a` and then something else.
    words = '|'.join(re.escape(word) for word in sorted(hidden, key=len, reverse=True))
    pattern = re.compile(rf'(?<![{REST}.])(?:{words})(?![{REST}])') if hidden else None
    for pos, name, statement in src.facts:
        used = sorted(set(pattern.findall(statement))) if pattern else []
        if used:
            src.error(pos, 'The statement of a fact uses no local notation and no private definition of its file',
                      f'`{name}` uses ' + ', '.join(tick(word) for word in used))


def check_words(src, code, in_place, options=True):
    """Every name and symbol of the text: none with a rule against it, and the allowed commands only in their
    place. Without options no `set_option` at all."""
    header = HEADER_WORD.match(code)
    if header:
        src.error(header.start(1), NOT_ALLOWED, f'`{header.group(1)}`')
    for lexeme in LEXEME.finditer(code):
        (name, notation, quote), (pos, end) = lexeme.groups(), lexeme.span()
        if quote:
            src.error(pos, "A `'` is part of a name such as `h'`, of a character such as `'a'` after a space or "
                           "`(`, or of a notation such as `∑'`", tick(src.rest_of_line(pos)))
        elif notation:
            # Without the notation Lean goes on after the first character of the name: `∑' xrun_cmd` runs code.
            after = QUOTE_AFTER.match(code, end)
            rest = after.group(1)[1:] if after and after.group(1) else ''
            if not after or any(inner.group(1) in RULES for inner in LEXEME.finditer(rest)):
                src.error(pos, "After a notation that ends in `'`, e.g. `∑'`, write a space and a plain name or `(`",
                          tick(src.rest_of_line(pos)))
        elif name:
            word = name.split('.')[0]  # of `Nat.sorry` only `Nat` can be a keyword
            if name + '%' in RULES and code.startswith('%', end):
                word = name = name + '%'  # Lean reads `eval%` as one word
            if word in LINE_START_WORDS:
                if pos not in in_place:
                    alone = pos == 0 or code[pos - 1] == '\n'
                    src.error(pos, NOT_ALLOWED,
                              tick(src.rest_of_line(pos)) + ('' if alone else ': a command starts its line'))
            elif word == 'set_option':
                if not options:
                    src.error(pos, 'A tactic runs with the heartbeats of the release: no `set_option`',
                              tick(src.rest_of_line(pos)))
                elif not SET_OPTION.match(code, pos):
                    src.error(pos, 'The only option is `set_option maxHeartbeats <n> in`, with a number above 0',
                              tick(src.rest_of_line(pos)))
            elif word in RULES or word.startswith('unsafe'):
                src.error(pos, RULES.get(word, RUNS_CODE), tick(name))
    for pattern, rule in SYMBOL_RULES:
        for hit in pattern.finditer(code):
            src.error(hit.start(), rule, tick(hit.group()))
    for hit in GLUE.finditer(code):
        src.error(hit.start(), 'Write a space between a symbol and a name where Mathlib has a notation of both',
                  f'{tick(hit.group())}: Lean can read {tick(hit.group(1))} as one symbol')


def check_duplicates(repo, report, checked):
    """A theorem is in one file only, and once."""
    first = {}
    for t in report.theorems:
        others = repo.other_proofs(t.name, checked)
        if t.name in first:
            others.append('this file' if first[t.name].path == t.path else first[t.name].path)
        first.setdefault(t.name, t)
        for other in others:
            report.add('error', t.path, t.line, 'The theorem is also in another proof file, or twice in this one',
                       f'`{t.name}` in {other}')


# ---- Tactics

TACTIC_PATH = re.compile(r'lean/Tactics/([a-z][a-z0-9_]{0,39})\.tactic$')
TACTIC_LIST = 'lean/Tactics/tactics.tsv'
TACTIC_ROW = re.compile(r'([0-9]+)\t([a-z][a-z0-9_]{0,39})')
TACTIC_PATHS = '`lean/Tactics/<name>.tactic`, `lean/Tactics/Lib/<Name>.lean` and `lean/Tactics/tactics.tsv`'
# The lines at the start of a script that import its lemma files.
LEMMA_LINES = re.compile(r'(?:import Tactics\.Lib\.[A-Z][A-Za-z0-9]*\r?\n)*')
# The slots of a script.
TACTIC_SLOTS = ('{sequence}', '{definitions}', '{references}')
SLOT = re.compile(r'\{[a-z_]+\}')


def tactic_parts(text):
    """(description, script) of a tactic file: the comment lines it starts with, then the lines of the script, with
    the blank lines at its end left out. The script starts with the imports of its lemma files (split_lemmas)."""
    lines = text.split('\n')
    i = 0
    while i < len(lines) and lines[i].startswith('--'):
        i += 1
    return '\n'.join(lines[:i]), '\n'.join(lines[i:]).rstrip()


def split_lemmas(script):
    """(lemma files, script) of a script: the modules that its first lines import, and the lines after them."""
    end = LEMMA_LINES.match(script).end()
    return script[:end].split()[1::2], script[end:]


def check_tactic(repo, path, text, report):
    """A tactic file: a description, then the imports of its lemma files and a script with known slots that is only
    tactics. The release runs the script in the proof of a claim, in its theorem, where only tactics have a place."""
    # Each slot as a name of its length, so that positions stay.
    src = Source(path, SLOT.sub(lambda m: '_' + m.group()[1:-1] + '_', text), report)
    description, script = tactic_parts(text)
    lemmas, tactics = split_lemmas(script)
    # Where the script starts, and the tactics after its imports.
    first = len(description) + 1 if description else 0
    start = first + len(script) - len(tactics)
    if not description:
        src.error(0, 'A tactic file starts with comment lines (`-- `) that say what the tactic does')
    if tactics and tactics[0].isspace():
        src.error(start, 'The script starts at the start of its line, the release indents it',
                  tick(src.rest_of_line(start)))
    imports = [first + line.start() for line in re.finditer('^import', text[first:start], re.M)]
    for pos, module in zip(imports, lemmas):
        if not repo.exists('lean/' + module.replace('.', '/') + '.lean'):
            src.error(pos, 'The imported module does not exist', tick('import ' + module))
    for hit in SLOT.finditer(text):
        if hit.group() not in TACTIC_SLOTS:
            src.error(hit.start(), 'Unknown slot', f'{tick(hit.group())}, the slots are ' +
                      ', '.join(map(tick, TACTIC_SLOTS)))
    code, _, strings = read_code(src)
    for pos, _ in strings:
        src.error(pos, 'No strings in a tactic', tick(src.rest_of_line(pos)))
    # No command is in its place in a script, and it runs with the heartbeats of the release.
    check_words(src, code, set(imports), options=False)
    report.tactics.append((path, ' '.join(line[2:].strip() for line in description.split('\n')), script))


def new_tactic(path, text, report):
    """Notes a tactic that the files add. It has a script."""
    report.new_tactics.append(TACTIC_PATH.fullmatch(path).group(1))
    description, script = tactic_parts(text)
    if not script:
        report.add('error', path, description.count('\n') + 2,
                   'A tactic has a script after its description')


def tactic_rows(text, path, report):
    """The tactics of the text of tactics.tsv, [(number, name)], lines starting with # are comments."""
    rows = []
    for line_number, line in enumerate(text.split('\n'), 1):
        if not line.strip() or line.startswith('#'):
            continue
        m = TACTIC_ROW.fullmatch(line)
        if not m:
            report.add('error', path, line_number, 'A line of the list of tactics is `<number>\\t<name>`', tick(line))
            continue
        rows.append((int(m.group(1)), m.group(2), line_number))
    return rows


def check_tactic_list(text, path, report, base_text=None):
    """The list of tactics: numbered from 0 in order, each name once. With base_text (a pull request) it only appends
    to the list of base, the tactics that it appends are the ones that the files add (report.new_tactics), and these
    are all appended. Returns its rows (tactic_rows)."""
    rows = tactic_rows(text, path, report)
    for i, (number, name, line) in enumerate(rows):
        if number != i:
            report.add('error', path, line, 'The tactics are numbered from 0 in their order', f'{name} has {number}, '
                                                                                               f'the next number is {i}')
    names = [name for _, name, _ in rows]
    for name in {n for n in names if names.count(n) > 1}:
        report.add('error', path, 1, 'A tactic is listed once', tick(name))
    if base_text is None:
        return rows
    base = [row[:2] for row in tactic_rows(base_text, path, Report())]
    appended = {}
    if [row[:2] for row in rows[:len(base)]] != base:
        report.add('error', path, 1, 'Append tactics to the list, do not change, reorder or remove one: the number of a '
                                     'tactic is part of the keys of the proofs that it found')
    else:
        appended = {name: line for _, name, line in rows[len(base):]}
    for name, line in appended.items():
        if name not in report.new_tactics:
            report.add('error', path, line, 'A tactic that the pull request appends is a file that it adds',
                       f'lean/Tactics/{name}.tactic')
    for name in report.new_tactics:
        if name not in appended:
            report.add('error', f'lean/Tactics/{name}.tactic', 1, 'Append the tactic to lean/Tactics/tactics.tsv', '')
    return rows


# ---- The files to check


def decode(data, path, report):
    try:
        return data.decode('utf-8')
    except UnicodeDecodeError:
        report.add('error', path, 1, 'The file is not UTF-8')
        return None


@functools.lru_cache(maxsize=None)
def own_files(repo, base, author):
    """The proof files that lean/contributors.tsv of base lists for the login, in any case of its letters. The ledger
    of base: a pull request cannot list its author for the files of others."""
    if not author:
        return set()
    ledger = repo.blobs(base, ['lean/contributors.tsv'])['lean/contributors.tsv'] or b''
    return {'lean/' + path for path, login in LEDGER_LINE.findall(ledger.decode('utf-8', 'replace'))
            if login.lower() == author.lower()}


def changed_files(repo, base, head, report, author=None):
    """The proof and tactic files that head changes from base, as (path, text), with the list of the tactics if it
    changes, which it checks. Other changes are errors. The author of the pull request may change the proof files that
    are theirs, e.g. to repair one, and the description of their tactics. A tactic is only appended, its script never
    changes."""
    r = repo.git('diff', '--raw', '--no-abbrev', '--no-renames', '-z', base, head)
    if r.returncode != 0:
        raise SystemExit(f'git diff {base} {head} failed: {r.stderr.decode("utf-8", "replace").strip()}')
    # The lines that the changed proof files lose: <added> <removed> <path>, with `-` for a file that is no text.
    numstat = repo.git('diff', '--numstat', '--no-renames', '-z', base, head, '--', 'lean/Proof',
                       'lean/Refuted').stdout.decode('utf-8', 'replace')
    removed = {}
    for entry in numstat.split('\0'):
        fields = entry.split('\t', 2)
        if len(fields) == 3 and fields[1].isdigit():
            removed[fields[2]] = int(fields[1])
    files = []
    fields = r.stdout.decode('utf-8', 'replace').split('\0')
    tactic_paths = [path for path in fields[1::2] if TACTIC_PATH.fullmatch(path) or LEMMA_PATH.fullmatch(path)
                    or path == TACTIC_LIST]
    blobs = repo.blobs(head, [path for path in fields[1::2] if is_proof(path)] + tactic_paths)
    base_blobs = repo.blobs(base, tactic_paths)
    tactic_list = None
    # :<old mode> <new mode> <old id> <new id> <status>, then the path.
    for meta, path in zip(fields[0::2], fields[1::2]):
        mode, status = meta.split()[1], meta.split()[4]
        kind = 'tactic' if path in tactic_paths else 'proof' if is_proof(path) else None
        if kind is None:
            report.add('error', path, 1, 'Change only proof files and tactics, see CONTRIBUTING.md',
                       'they are ' + PROOF_PATHS + ', and ' + TACTIC_PATHS)
        elif status == 'D':
            report.add('error', path, 1, 'Do not delete proof files' if kind == 'proof' else
                       'Do not delete a lemma file: it is part of the keys of the proofs that its tactics found'
                       if LEMMA_PATH.fullmatch(path) else
                       'Do not delete a tactic or the list of them: the number of a tactic is part of the keys of the '
                       'proofs that it found')
        elif mode != '100644':
            report.add('error', path, 1, f'A {kind} file is a plain file: no link, not executable', f'mode {mode}')
        elif blobs[path] is None:
            report.add('error', path, 1, 'Cannot read the file')
        elif (text := decode(blobs[path], path, report)) is not None:
            files.append((path, text))
            old = base_blobs[path].decode('utf-8', 'replace') if kind == 'tactic' and base_blobs[path] is not None else None
            # The ledger is read for the first file that needs it.
            if path == TACTIC_LIST:
                tactic_list = (text, old or '')
            elif kind == 'proof':
                if status == 'M' and removed.get(path, 0) > 0 and path not in own_files(repo, base, author):
                    report.add('warning', path, 1, 'Changes a proof file that is not one of the author of the pull '
                                                   'request in lean/contributors.tsv',
                               plural(removed[path], 'line') + ' changed or removed')
            elif LEMMA_PATH.fullmatch(path):
                if old is not None:
                    report.add('error', path, 1, 'Do not change a lemma file, add a new one: it is part of the keys of the '
                                                 'proofs that its tactics found')
            elif old is None:
                new_tactic(path, text, report)
            elif tactic_parts(old)[1] != tactic_parts(text)[1]:
                report.add('error', path, 1, 'Do not change the script of a tactic, add a new one: the script is part '
                                             'of the keys of the proofs that it found')
            elif path not in own_files(repo, base, author):
                report.add('warning', path, 1, 'Changes the description of a tactic that is not one of the author of '
                                               'the pull request in lean/contributors.tsv')
    # Without a changed list nothing is appended: each new tactic is reported.
    text, old = tactic_list or ('', '')
    check_tactic_list(text, TACTIC_LIST, report, old)
    for path, _ in files:
        # The trial of a new tactic compiles all lemma files, nothing else does before a release.
        if LEMMA_PATH.fullmatch(path) and base_blobs[path] is None and not report.new_tactics:
            report.add('error', path, 1, 'Add a lemma file with the tactic that imports it')
    return files


def named_files(repo, names, report):
    """The files given on the command line, as (path in the repository, text). It checks the list of tactics, a
    tactic that is not in head is new."""
    files = []
    for name in names:
        # From any directory: lean/ is where one works with lake.
        full = os.path.abspath(name).replace(os.sep, '/')
        m = (PROOF_PATH.search(full) or REFUTED_PATH.search(full) or TACTIC_PATH.search(full) or LEMMA_PATH.search(full)
             or re.search(re.escape(TACTIC_LIST) + '$', full))
        if not m:
            # Only this, as on a pull request: the checks of a kind would follow from a path the file does not have.
            report.add('error', name, 1, 'Not a proof file or a tactic',
                       'they are ' + PROOF_PATHS + ', and ' + TACTIC_PATHS)
            continue
        path = m.group()
        with open(name, 'rb') as f:
            text = decode(f.read(), path, report)
        if text is None:
            continue
        files.append((path, text))
        if path == TACTIC_LIST:
            # Every tactic it lists has its file next to it: its script, or the function of Lean that writes it.
            for _, tactic, line in check_tactic_list(text, path, report):
                if not any(os.path.isfile(os.path.join(os.path.dirname(name), tactic + ending))
                           for ending in ('.tactic', '.lean')):
                    report.add('error', path, line, 'A listed tactic has a file',
                               f'lean/Tactics/{tactic}.tactic, or lean/Tactics/{tactic}.lean for a function of Lean')
        elif TACTIC_PATH.fullmatch(path) and path not in repo.head_paths:
            new_tactic(path, text, report)
    return files


def check_files(repo, files, report):
    """The checks of the files by their kind (changed_files, named_files): proof files, tactics, and that a theorem is
    in one file only. The list of the tactics is checked already."""
    # The Prog modules of the programs that the files name: the checks read them.
    repo.load({repo.prog_path(seq) for path, text in files if is_proof(path)
               for seq, _ in RELEASE_PROGRAM.findall(text)})
    for path, text in files:
        if TACTIC_PATH.fullmatch(path):
            check_tactic(repo, path, text, report)
        elif path != TACTIC_LIST:
            check_file(repo, path, text, report)
    check_duplicates(repo, report, {path for path, _ in files})


# ---- Output


def plural(n, noun):
    return f'{n} {noun}' + ('' if n == 1 else 's')


def escape(text, also=''):
    """A message or, with also=':,', a property of a GitHub Actions workflow command."""
    for c in '%\r\n' + also:
        text = text.replace(c, f'%{ord(c):02X}')
    return text


def shown(path):
    """A path in Markdown. A pull request can name a file anything."""
    return path if re.fullmatch(r'[\w./+-]+', path, re.A) else tick(path)


def capped(lines, limit):
    """The first lines, and one that says how many are left out: a summary has a size limit."""
    return lines[:limit] + (['', f'… and {len(lines) - limit} more.'] if len(lines) > limit else [])


def summarize(counts, findings, theorems, tactics=()):
    """The summary of a run in Markdown: the findings by rule, then the theorems for the review."""
    summary = ['## Proof checks', '', counts + ' These checks read the text, they do not run Lean.', '']
    by_rule = {}
    for f in findings:
        by_rule.setdefault((f.level, f.rule), []).append(f)
    for (level, rule), of_rule in sorted(by_rule.items(), key=lambda item: list(MARKS).index(item[0][0])):
        summary += [f'### {MARKS[level]} {rule}', '', f'{plural(len(of_rule), level)}:', '']
        summary += capped([f'- {shown(f.path)}:{f.line}' + (f': {f.detail}' if f.detail else '') for f in of_rule],
                          100)
        summary.append('')
    for kind, title in (('spec', 'Spec proofs'), ('refuted', 'Refutations: proofs that a program is wrong')):
        of_kind = [t for t in theorems if t.kind == kind]
        if of_kind:
            summary += [f'### {title}', '', '| Theorem | Program |', '|---|---|']
            # A `|` in a formula would end the cell.
            summary += capped(['| `{}` | {} |'.format(t.name, tick(t.program, 200).replace('|', '\\|')) for t in of_kind],
                              500)
            summary.append('')
    # The unusual ones first, they need it most.
    anchors = sorted((t for t in theorems if t.kind == 'anchor'), key=lambda t: not t.unusual)
    if anchors:
        summary += ['### Anchors, to review by hand', '']
        summary += capped(['{0}lean\ntheorem {1} {2}\n{0}\n'.format(fence(t.statement, 3), t.name, t.statement)
                           for t in anchors], 100)
    if tactics:
        summary += ['### Tactics, to try on a sample of the claims', '']
        summary += capped(['{1}: {2}\n\n{0}lean\n{3}\n{0}\n'.format(fence(script, 3), shown(path), description, script)
                           for path, description, script in tactics], 20)
    return '\n'.join(summary) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--repo', help='the repository, default: the one of the working directory')
    parser.add_argument('--base', default='HEAD^1')
    parser.add_argument('--head', default='HEAD')
    parser.add_argument('--author', help='the GitHub login of the author of the pull request')
    parser.add_argument('files', nargs='*')
    args = parser.parse_args()

    root = args.repo or subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True,
                                       check=True).stdout.strip()
    repo = Repo(root, args.head)
    report = Report()
    if args.files:
        files = named_files(repo, args.files, report)
    else:
        files = changed_files(repo, args.base, args.head, report, args.author)
    check_files(repo, files, report)

    findings = sorted(report.findings.values(), key=lambda f: (f.path, f.line))
    errors, warnings, notices = ([f for f in findings if f.level == level] for level in MARKS)
    kinds = [t.kind for t in report.theorems]
    counts = (f'{plural(len(files), "file")}. The release finds {plural(kinds.count("spec"), "Spec proof")} and '
              f'{plural(kinds.count("anchor"), "anchor")} in them'
              + (f', and they have {plural(len(report.facts), "fact")}' if report.facts else '')
              + (f'. {plural(kinds.count("refuted"), "refutation")}' if 'refuted' in kinds else '')
              + (f'. {plural(len(report.tactics), "tactic")}' if report.tactics else '')
              + (f'. {plural(len(report.outdated), "file")} outdated' if report.outdated else '')
              + f'. {plural(len(errors), "error")}, {plural(len(warnings), "warning")}'
              + (f', {plural(len(notices), "notice")}' if notices else '') + '.')
    if os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_STEP_SUMMARY'):
        # GitHub shows ten annotations of a kind, the summary has all findings.
        for f in errors[:50] + warnings[:50] + notices[:50]:
            message = f.rule + (f'\n{f.detail[0].upper()}{f.detail[1:]}' if f.detail else '')
            print(f'::{f.level} file={escape(f.path, ":,")},line={f.line}::{escape(message)}')
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf-8') as f:
            f.write(summarize(counts, findings, report.theorems, report.tactics))
    else:
        for f in findings:
            print(f)
        print(counts)
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
