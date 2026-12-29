# Language coverage of the experimental source checker

**Provisional Boat diagnostics on 2026-12-27 at [`9653740ef`](https://github.com/vrai-lang/vrai/tree/9653740eff948bacc56314271e3bb88ab26f2e72).** Reviews of the measured revision and harness are pending. No current coverage or proof credit.

Checked / catalogued by set · Combinations 4/13 · Core 360/434 · Extensions 1/8.

Each checked cell requires both a complete proof and a checked counterexample to the same duty. Counts describe fixed examples only. Each link below opens the pair and its first blocker.

| Set | Area | Checked / catalogued | Unsupported | Partial | Resource | Unknown | Untested | Examples |
|---|---|---:|---:|---:|---:|---:|---:|---|
| Core | Actions | 20 / 21 | 0 | 0 | 0 | 0 | 1 | [AnyBody.Arms](#anybodyarms) (checked), [AnyBody.Block](#anybodyblock) (checked), [ExprKind.Random](#exprkindrandom) (checked), [Step.Any](#stepany) (checked), [Step.Bind](#stepbind) (checked), [Step.If](#stepif) (checked), [Step.Match](#stepmatch) (checked), [Step.OneOf](#steponeof) (checked), [Step.Stop](#stepstop) (checked), [Step.Yield](#stepyield) (checked), [Stmt.Let](#stmtlet) (checked), [Stmt.Require](#stmtrequire) (checked), [Stmt.RequireLet](#stmtrequirelet) (checked), [any.bound](#anybound) (checked), [any.nonliteral](#anynonliteral) (checked), [free-action-call](#free-action-call) (checked), [guard.implies](#guardimplies) (checked), [guard.or](#guardor) (checked), [guarded-require](#guarded-require) (checked), [step.change](#stepchange) (checked) |
| Core | Declarations | 14 / 24 | 0 | 0 | 0 | 0 | 10 | [ClosureStyle.Fn](#closurestylefn) (checked), [FnKind.Action](#fnkindaction) (checked), [FnKind.Fn](#fnkindfn) (checked), [Item.Const](#itemconst) (checked), [Item.Impl](#itemimpl) (checked), [Item.Model](#itemmodel) (checked), [Item.Spec](#itemspec) (checked), [Item.Struct](#itemstruct) (checked), [Item.Type](#itemtype) (checked), [SelfMode.Borrow](#selfmodeborrow) (checked), [SelfMode.Move](#selfmodemove) (checked), [derived-field](#derived-field) (checked), [primitive-impl](#primitive-impl) (checked), [recursive-variant](#recursive-variant) (checked) |
| Core | Expressions | 42 / 48 | 0 | 0 | 0 | 0 | 6 | [Domain.In](#domainin) (checked), [Domain.Seq](#domainseq) (checked), [Domain.Type](#domaintype) (checked), [ExprKind.BitVec](#exprkindbitvec) (checked), [ExprKind.Block](#exprkindblock) (checked), [ExprKind.Bool](#exprkindbool) (checked), [ExprKind.Call](#exprkindcall) (checked), [ExprKind.Char](#exprkindchar) (checked), [ExprKind.Closure](#exprkindclosure) (checked), [ExprKind.Component](#exprkindcomponent) (checked), [ExprKind.Const](#exprkindconst) (checked), [ExprKind.Ctor](#exprkindctor) (checked), [ExprKind.Enabled](#exprkindenabled) (checked), [ExprKind.Field](#exprkindfield) (checked), [ExprKind.Float](#exprkindfloat) (checked), [ExprKind.If](#exprkindif) (checked), [ExprKind.Index](#exprkindindex) (checked), [ExprKind.Local](#exprkindlocal) (checked), [ExprKind.Map](#exprkindmap) (checked), [ExprKind.MapOf](#exprkindmapof) (checked), [ExprKind.Match](#exprkindmatch) (checked), [ExprKind.Method](#exprkindmethod) (checked), [ExprKind.Path](#exprkindpath) (checked), [ExprKind.Rational](#exprkindrational) (checked), [ExprKind.SelfValue](#exprkindselfvalue) (checked), [ExprKind.Seq](#exprkindseq) (checked), [ExprKind.SeqOf](#exprkindseqof) (checked), [ExprKind.Set](#exprkindset) (checked), [ExprKind.SetOf](#exprkindsetof) (checked), [ExprKind.Str](#exprkindstr) (checked), [ExprKind.Struct](#exprkindstruct) (checked), [ExprKind.Try](#exprkindtry) (checked), [ExprKind.Tuple](#exprkindtuple) (checked), [PathStep.Field](#pathstepfield) (checked), [PathStep.Index](#pathstepindex) (checked), [Quant.All](#quantall) (checked), [Quant.Choose](#quantchoose) (checked), [Quant.Exists](#quantexists) (checked), [Quant.Sum](#quantsum) (checked), [filtered-comprehension](#filtered-comprehension) (checked), [shorthand](#shorthand) (checked), [spread](#spread) (checked) |
| Core | Imports | 8 / 8 | 0 | 0 | 0 | 0 | 0 | [Given.Const](#givenconst) (checked), [Given.Type](#giventype) (checked), [Item.Use](#itemuse) (checked), [UseImports.Glob](#useimportsglob) (checked), [UseImports.List](#useimportslist) (checked), [UseImports.Path](#useimportspath) (checked), [renamed-module](#renamed-module) (checked), [transitive-import](#transitive-import) (checked) |
| Core | Library | 102 / 106 | 0 | 0 | 0 | 0 | 4 | [Builtin.Elements](#builtinelements) (checked), [Builtin.HasKey](#builtinhaskey) (checked), [Builtin.Head](#builtinhead) (checked), [Builtin.Keys](#builtinkeys) (checked), [Builtin.Maps](#builtinmaps) (checked), [Builtin.Max](#builtinmax) (checked), [Builtin.Min](#builtinmin) (checked), [Builtin.Push](#builtinpush) (checked), [Builtin.RangeSet](#builtinrangeset) (checked), [Builtin.RangeSetExcl](#builtinrangesetexcl) (checked), [Builtin.Remove](#builtinremove) (checked), [Builtin.Slice](#builtinslice) (checked), [Builtin.Subsets](#builtinsubsets) (checked), [Builtin.Tail](#builtintail) (checked), [Builtin.UnionAll](#builtinunionall) (checked), [RationalOp.Abs](#rationalopabs) (checked), [RationalOp.Add](#rationalopadd) (checked), [RationalOp.Ceil](#rationalopceil) (checked), [RationalOp.Den](#rationalopden) (checked), [RationalOp.Div](#rationalopdiv) (checked), [RationalOp.Floor](#rationalopfloor) (checked), [RationalOp.FromInt](#rationalopfromint) (checked), [RationalOp.Ge](#rationalopge) (checked), [RationalOp.Gt](#rationalopgt) (checked), [RationalOp.IsInt](#rationalopisint) (checked), [RationalOp.Le](#rationalople) (checked), [RationalOp.Lt](#rationaloplt) (checked), [RationalOp.Mul](#rationalopmul) (checked), [RationalOp.Neg](#rationalopneg) (checked), [RationalOp.New](#rationalopnew) (checked), [RationalOp.Num](#rationalopnum) (checked), [RationalOp.Round](#rationalopround) (checked), [RationalOp.Sub](#rationalopsub) (checked), [RationalOp.Trunc](#rationaloptrunc) (checked), [TextOp.CharCode](#textopcharcode) (checked), [TextOp.CharFromCode](#textopcharfromcode) (checked), [TextOp.CharIsAscii](#textopcharisascii) (checked), [TextOp.CharLenUtf8](#textopcharlenutf8) (checked), [TextOp.CharToString](#textopchartostring) (checked), [TextOp.Ge](#textopge) (checked), [TextOp.Gt](#textopgt) (checked), [TextOp.Le](#textople) (checked), [TextOp.Lt](#textoplt) (checked), [TextOp.StrByteLen](#textopstrbytelen) (checked), [TextOp.StrBytes](#textopstrbytes) (checked), [TextOp.StrChars](#textopstrchars) (checked), [TextOp.StrConcat](#textopstrconcat) (checked), [TextOp.StrContains](#textopstrcontains) (checked), [TextOp.StrEndsWith](#textopstrendswith) (checked), [TextOp.StrFromChars](#textopstrfromchars) (checked), [TextOp.StrIndex](#textopstrindex) (checked), [TextOp.StrLen](#textopstrlen) (checked), [TextOp.StrSlice](#textopstrslice) (checked), [TextOp.StrStartsWith](#textopstrstartswith) (checked), [int.to_nat](#intto_nat) (checked), [int.to_rational](#intto_rational) (checked), [map.is_empty](#mapis_empty) (checked), [map.len](#maplen) (checked), [map.update](#mapupdate) (checked), [method.map.all](#methodmapall) (checked), [method.map.any](#methodmapany) (checked), [method.map.filter](#methodmapfilter) (checked), [method.map.map_values](#methodmapmap_values) (checked), [method.option.and_then](#methodoptionand_then) (checked), [method.option.filter](#methodoptionfilter) (checked), [method.option.is_none](#methodoptionis_none) (checked), [method.option.map](#methodoptionmap) (checked), [method.option.unwrap_or](#methodoptionunwrap_or) (checked), [method.result.and_then](#methodresultand_then) (checked), [method.result.is_err](#methodresultis_err) (checked), [method.result.is_ok](#methodresultis_ok) (checked), [method.result.map](#methodresultmap) (checked), [method.result.map_err](#methodresultmap_err) (checked), [method.result.unwrap_or](#methodresultunwrap_or) (checked), [method.seq.count](#methodseqcount) (checked), [method.seq.filter](#methodseqfilter) (checked), [method.seq.find](#methodseqfind) (checked), [method.seq.flat_map](#methodseqflat_map) (checked), [method.set.all](#methodsetall) (checked), [method.set.any](#methodsetany) (checked), [method.set.closure](#methodsetclosure) (checked), [method.set.count](#methodsetcount) (checked), [method.set.domain](#methodsetdomain) (checked), [method.set.filter](#methodsetfilter) (checked), [method.set.flat_map](#methodsetflat_map) (checked), [method.set.join](#methodsetjoin) (checked), [method.set.map](#methodsetmap) (checked), [method.set.range](#methodsetrange) (checked), [method.set.rclosure](#methodsetrclosure) (checked), [method.set.reachable](#methodsetreachable) (checked), [method.set.transpose](#methodsettranspose) (checked), [nat.to_rational](#natto_rational) (checked), [option-qualified-some](#option-qualified-some) (checked), [option.present](#optionpresent) (checked), [range.to_nat](#rangeto_nat) (checked), [range.to_rational](#rangeto_rational) (checked), [seq.is_empty](#seqis_empty) (checked), [seq.len](#seqlen) (checked), [seq.update](#sequpdate) (checked), [set.is_empty](#setis_empty) (checked), [set.len](#setlen) (checked), [string.is_empty](#stringis_empty) (checked) |
| Core | Numbers | 65 / 65 | 0 | 0 | 0 | 0 | 0 | [ArithMode.Checked](#arithmodechecked) (checked), [ArithMode.Saturating](#arithmodesaturating) (checked), [ArithMode.Wrapping](#arithmodewrapping) (checked), [ArithOp.Add](#arithopadd) (checked), [ArithOp.Mul](#arithopmul) (checked), [ArithOp.Sub](#arithopsub) (checked), [BitOp.And](#bitopand) (checked), [BitOp.Or](#bitopor) (checked), [BitOp.Shl](#bitopshl) (checked), [BitOp.Shr](#bitopshr) (checked), [BitOp.WrappingShl](#bitopwrappingshl) (checked), [BitOp.WrappingShr](#bitopwrappingshr) (checked), [BitOp.Xor](#bitopxor) (checked), [BvOp.Cast](#bvopcast) (checked), [BvOp.Ge](#bvopge) (checked), [BvOp.Gt](#bvopgt) (checked), [BvOp.Le](#bvople) (checked), [BvOp.Lt](#bvoplt) (checked), [BvOp.Neg](#bvopneg) (checked), [BvOp.Not](#bvopnot) (checked), [BvOp.ToInt](#bvoptoint) (checked), [DivRemOp.Div](#divremopdiv) (checked), [DivRemOp.Rem](#divremoprem) (checked), [FloatOp.Abs](#floatopabs) (checked), [FloatOp.Add](#floatopadd) (checked), [FloatOp.Cast](#floatopcast) (checked), [FloatOp.Ceil](#floatopceil) (checked), [FloatOp.Div](#floatopdiv) (checked), [FloatOp.Eq](#floatopeq) (checked), [FloatOp.Floor](#floatopfloor) (checked), [FloatOp.FromBits](#floatopfrombits) (checked), [FloatOp.FromInt](#floatopfromint) (checked), [FloatOp.Ge](#floatopge) (checked), [FloatOp.Gt](#floatopgt) (checked), [FloatOp.Inf](#floatopinf) (checked), [FloatOp.IsFinite](#floatopisfinite) (checked), [FloatOp.IsInfinite](#floatopisinfinite) (checked), [FloatOp.IsNan](#floatopisnan) (checked), [FloatOp.Le](#floatople) (checked), [FloatOp.Lt](#floatoplt) (checked), [FloatOp.Max](#floatopmax) (checked), [FloatOp.Min](#floatopmin) (checked), [FloatOp.Mul](#floatopmul) (checked), [FloatOp.Nan](#floatopnan) (checked), [FloatOp.Ne](#floatopne) (checked), [FloatOp.Neg](#floatopneg) (checked), [FloatOp.NegInf](#floatopneginf) (checked), [FloatOp.Rem](#floatoprem) (checked), [FloatOp.Round](#floatopround) (checked), [FloatOp.Sqrt](#floatopsqrt) (checked), [FloatOp.Sub](#floatopsub) (checked), [FloatOp.ToBits](#floatoptobits) (checked), [FloatOp.ToInt](#floatoptoint) (checked), [FloatOp.TotalEq](#floatoptotaleq) (checked), [FloatOp.Trunc](#floatoptrunc) (checked), [FloatType.F16](#floattypef16) (checked), [FloatType.F32](#floattypef32) (checked), [FloatType.F64](#floattypef64) (checked), [FloatType.F8](#floattypef8) (checked), [IntWidth.W16](#intwidthw16) (checked), [IntWidth.W32](#intwidthw32) (checked), [IntWidth.W64](#intwidthw64) (checked), [IntWidth.W8](#intwidthw8) (checked), [Signedness.Signed](#signednesssigned) (checked), [Signedness.Unsigned](#signednessunsigned) (checked) |
| Core | Operators | 29 / 29 | 0 | 0 | 0 | 0 | 0 | [BinaryOp.Add](#binaryopadd) (checked), [BinaryOp.And](#binaryopand) (checked), [BinaryOp.Concat](#binaryopconcat) (checked), [BinaryOp.Diff](#binaryopdiff) (checked), [BinaryOp.Div](#binaryopdiv) (checked), [BinaryOp.Eq](#binaryopeq) (checked), [BinaryOp.Ge](#binaryopge) (checked), [BinaryOp.Gt](#binaryopgt) (checked), [BinaryOp.Implies](#binaryopimplies) (checked), [BinaryOp.In](#binaryopin) (checked), [BinaryOp.Intersect](#binaryopintersect) (checked), [BinaryOp.Le](#binaryople) (checked), [BinaryOp.Lt](#binaryoplt) (checked), [BinaryOp.Mul](#binaryopmul) (checked), [BinaryOp.Ne](#binaryopne) (checked), [BinaryOp.Or](#binaryopor) (checked), [BinaryOp.Rem](#binaryoprem) (checked), [BinaryOp.Shl](#binaryopshl) (checked), [BinaryOp.Shr](#binaryopshr) (checked), [BinaryOp.Sub](#binaryopsub) (checked), [BinaryOp.Subset](#binaryopsubset) (checked), [BinaryOp.Union](#binaryopunion) (checked), [BinaryOp.Xor](#binaryopxor) (checked), [UnaryOp.Neg](#unaryopneg) (checked), [UnaryOp.Not](#unaryopnot) (checked), [inferred-bitvec-set](#inferred-bitvec-set) (checked), [int-min-literal](#int-min-literal) (checked), [try-in-expression](#try-in-expression) (checked), [try-option](#try-option) (checked) |
| Core | Patterns | 16 / 17 | 0 | 0 | 0 | 0 | 1 | [Pattern.Bind](#patternbind) (checked), [Pattern.Ctor](#patternctor) (checked), [Pattern.Rational](#patternrational) (checked), [Pattern.Struct](#patternstruct) (checked), [PatternKind.BitVec](#patternkindbitvec) (checked), [PatternKind.Bool](#patternkindbool) (checked), [PatternKind.Char](#patternkindchar) (checked), [PatternKind.Float](#patternkindfloat) (checked), [PatternKind.Int](#patternkindint) (checked), [PatternKind.Named](#patternkindnamed) (checked), [PatternKind.Or](#patternkindor) (checked), [PatternKind.Path](#patternkindpath) (checked), [PatternKind.Positional](#patternkindpositional) (checked), [PatternKind.Str](#patternkindstr) (checked), [PatternKind.Tuple](#patternkindtuple) (checked), [PatternKind.Wild](#patternkindwild) (checked) |
| Core | Settings | 9 / 37 | 1 | 0 | 0 | 0 | 27 | [ModelEntry.Const](#modelentryconst) (checked), [ModelEntry.Spec](#modelentryspec) (checked), [constraint.edge](#constraintedge) (unsupported), [fairness.weak](#fairnessweak) (checked), [model.extension](#modelextension) (checked), [setting.deadlock](#settingdeadlock) (checked), [setting.init](#settinginit) (checked), [setting.invariants](#settinginvariants) (checked), [setting.next](#settingnext) (checked), [setting.terminal](#settingterminal) (checked) |
| Core | Temporal | 32 / 52 | 0 | 1 | 0 | 0 | 19 | [PastFormula.And](#pastformulaand) (checked), [PastFormula.Historically](#pastformulahistorically) (checked), [PastFormula.Implies](#pastformulaimplies) (checked), [PastFormula.Not](#pastformulanot) (checked), [PastFormula.Once](#pastformulaonce) (checked), [PastFormula.Or](#pastformulaor) (checked), [PastFormula.PrevDistinct](#pastformulaprevdistinct) (checked), [PastFormula.Previously](#pastformulapreviously) (checked), [PastFormula.Since](#pastformulasince) (checked), [PastFormula.State](#pastformulastate) (checked), [PastFormula.WeakPreviously](#pastformulaweakpreviously) (checked), [Temporal.All](#temporalall) (checked), [Temporal.Always](#temporalalways) (checked), [Temporal.And](#temporaland) (checked), [Temporal.Any](#temporalany) (checked), [Temporal.Eventually](#temporaleventually) (checked), [Temporal.Implies](#temporalimplies) (checked), [Temporal.LeadsTo](#temporalleadsto) (checked), [Temporal.Not](#temporalnot) (checked), [Temporal.Or](#temporalor) (checked), [Temporal.State](#temporalstate) (checked), [bounded.leads_to](#boundedleads_to) (checked), [branch.recover](#branchrecover) (checked), [chance.retry](#chanceretry) (partial), [fair.property](#fairproperty) (checked), [fairness.strong-formula](#fairnessstrong-formula) (checked), [fairness.weak-formula](#fairnessweak-formula) (checked), [helper.qualified](#helperqualified) (checked), [predicate.closure](#predicateclosure) (checked), [predicate.explicit-return](#predicateexplicit-return) (checked), [property.free](#propertyfree) (checked), [property.inline](#propertyinline) (checked), [within.deadline](#withindeadline) (checked) |
| Core | Types | 23 / 27 | 0 | 0 | 0 | 0 | 4 | [Option](#option) (checked), [Payload.Named](#payloadnamed) (checked), [Payload.None](#payloadnone) (checked), [Payload.Positional](#payloadpositional) (checked), [Result](#result) (checked), [Type.BitVec](#typebitvec) (checked), [Type.Bool](#typebool) (checked), [Type.Char](#typechar) (checked), [Type.Float](#typefloat) (checked), [Type.Int](#typeint) (checked), [Type.Map](#typemap) (checked), [Type.Nat](#typenat) (checked), [Type.Range](#typerange) (checked), [Type.Rational](#typerational) (checked), [Type.Seq](#typeseq) (checked), [Type.Set](#typeset) (checked), [Type.String](#typestring) (checked), [Type.Tuple](#typetuple) (checked), [TypeDef.Alias](#typedefalias) (checked), [TypeDef.Variant](#typedefvariant) (checked), [TypeExprKind.Path](#typeexprkindpath) (checked), [TypeExprKind.Range](#typeexprkindrange) (checked), [TypeExprKind.Tuple](#typeexprkindtuple) (checked) |
| Extensions | Flagged | 1 / 8 | 0 | 0 | 0 | 0 | 7 | [flag.experimental-struct-lets](#flagexperimental-struct-lets) (checked) |
| Combinations | Interactions | 4 / 13 | 0 | 1 | 0 | 0 | 8 | [constrained.fair.visits](#constrainedfairvisits) (checked), [fair.moves](#fairmoves) (partial), [fair.visits](#fairvisits) (checked), [option.try-callback](#optiontry-callback) (checked), [result.try-callback](#resulttry-callback) (checked) |

## Changes on common IDs

No cleared reference yet. Comparison uses the provisional pilot of 2026-12-27 at `2687d745a`. Both observations are historical. Neither establishes coverage of a later head.

93 unchanged. Added IDs constrained.fair.visits, fair.visits.
Retired IDs none.
Lost checked pairs none.

- partial → checked (1) · fair.property
- untested → checked (359) · AnyBody.Arms, AnyBody.Block, ArithMode.Checked, ArithMode.Saturating, ArithMode.Wrapping, ArithOp.Add, ArithOp.Mul, ArithOp.Sub, BinaryOp.Add, BinaryOp.And, BinaryOp.Concat, BinaryOp.Diff, BinaryOp.Div, BinaryOp.Eq, BinaryOp.Ge, BinaryOp.Gt, BinaryOp.Implies, BinaryOp.In, BinaryOp.Intersect, BinaryOp.Le, BinaryOp.Lt, BinaryOp.Mul, BinaryOp.Ne, BinaryOp.Or, BinaryOp.Rem, BinaryOp.Shl, BinaryOp.Shr, BinaryOp.Sub, BinaryOp.Subset, BinaryOp.Union, BinaryOp.Xor, BitOp.And, BitOp.Or, BitOp.Shl, BitOp.Shr, BitOp.WrappingShl, BitOp.WrappingShr, BitOp.Xor, Builtin.Elements, Builtin.HasKey, Builtin.Head, Builtin.Keys, Builtin.Maps, Builtin.Max, Builtin.Min, Builtin.Push, Builtin.RangeSet, Builtin.RangeSetExcl, Builtin.Remove, Builtin.Slice, Builtin.Subsets, Builtin.Tail, Builtin.UnionAll, BvOp.Cast, BvOp.Ge, BvOp.Gt, BvOp.Le, BvOp.Lt, BvOp.Neg, BvOp.Not, BvOp.ToInt, ClosureStyle.Fn, DivRemOp.Div, DivRemOp.Rem, Domain.In, Domain.Seq, Domain.Type, ExprKind.BitVec, ExprKind.Block, ExprKind.Bool, ExprKind.Call, ExprKind.Char, ExprKind.Closure, ExprKind.Component, ExprKind.Const, ExprKind.Ctor, ExprKind.Enabled, ExprKind.Field, ExprKind.Float, ExprKind.If, ExprKind.Index, ExprKind.Local, ExprKind.Map, ExprKind.MapOf, ExprKind.Match, ExprKind.Method, ExprKind.Path, ExprKind.Random, ExprKind.Rational, ExprKind.SelfValue, ExprKind.Seq, ExprKind.SeqOf, ExprKind.Set, ExprKind.SetOf, ExprKind.Str, ExprKind.Struct, ExprKind.Try, ExprKind.Tuple, FloatOp.Abs, FloatOp.Add, FloatOp.Cast, FloatOp.Ceil, FloatOp.Div, FloatOp.Eq, FloatOp.Floor, FloatOp.FromBits, FloatOp.FromInt, FloatOp.Ge, FloatOp.Gt, FloatOp.Inf, FloatOp.IsFinite, FloatOp.IsInfinite, FloatOp.IsNan, FloatOp.Le, FloatOp.Lt, FloatOp.Max, FloatOp.Min, FloatOp.Mul, FloatOp.Nan, FloatOp.Ne, FloatOp.Neg, FloatOp.NegInf, FloatOp.Rem, FloatOp.Round, FloatOp.Sqrt, FloatOp.Sub, FloatOp.ToBits, FloatOp.ToInt, FloatOp.TotalEq, FloatOp.Trunc, FloatType.F16, FloatType.F32, FloatType.F64, FloatType.F8, FnKind.Action, FnKind.Fn, Given.Const, Given.Type, IntWidth.W16, IntWidth.W32, IntWidth.W64, IntWidth.W8, Item.Const, Item.Impl, Item.Model, Item.Spec, Item.Struct, Item.Type, Item.Use, ModelEntry.Const, ModelEntry.Spec, Option, PastFormula.And, PastFormula.Historically, PastFormula.Implies, PastFormula.Not, PastFormula.Once, PastFormula.Or, PastFormula.PrevDistinct, PastFormula.Previously, PastFormula.Since, PastFormula.State, PastFormula.WeakPreviously, PathStep.Field, PathStep.Index, Pattern.Bind, Pattern.Ctor, Pattern.Rational, Pattern.Struct, PatternKind.BitVec, PatternKind.Bool, PatternKind.Char, PatternKind.Float, PatternKind.Int, PatternKind.Named, PatternKind.Or, PatternKind.Path, PatternKind.Positional, PatternKind.Str, PatternKind.Tuple, PatternKind.Wild, Payload.Named, Payload.None, Payload.Positional, Quant.All, Quant.Choose, Quant.Exists, Quant.Sum, RationalOp.Abs, RationalOp.Add, RationalOp.Ceil, RationalOp.Den, RationalOp.Div, RationalOp.Floor, RationalOp.FromInt, RationalOp.Ge, RationalOp.Gt, RationalOp.IsInt, RationalOp.Le, RationalOp.Lt, RationalOp.Mul, RationalOp.Neg, RationalOp.New, RationalOp.Num, RationalOp.Round, RationalOp.Sub, RationalOp.Trunc, Result, SelfMode.Borrow, SelfMode.Move, Signedness.Signed, Signedness.Unsigned, Step.Any, Step.Bind, Step.If, Step.Match, Step.OneOf, Step.Stop, Step.Yield, Stmt.Let, Stmt.Require, Stmt.RequireLet, Temporal.All, Temporal.Always, Temporal.And, Temporal.Any, Temporal.Eventually, Temporal.Implies, Temporal.LeadsTo, Temporal.Not, Temporal.Or, Temporal.State, TextOp.CharCode, TextOp.CharFromCode, TextOp.CharIsAscii, TextOp.CharLenUtf8, TextOp.CharToString, TextOp.Ge, TextOp.Gt, TextOp.Le, TextOp.Lt, TextOp.StrByteLen, TextOp.StrBytes, TextOp.StrChars, TextOp.StrConcat, TextOp.StrContains, TextOp.StrEndsWith, TextOp.StrFromChars, TextOp.StrIndex, TextOp.StrLen, TextOp.StrSlice, TextOp.StrStartsWith, Type.BitVec, Type.Bool, Type.Char, Type.Float, Type.Int, Type.Map, Type.Nat, Type.Range, Type.Rational, Type.Seq, Type.Set, Type.String, Type.Tuple, TypeDef.Alias, TypeDef.Variant, TypeExprKind.Path, TypeExprKind.Range, TypeExprKind.Tuple, UnaryOp.Neg, UnaryOp.Not, UseImports.Glob, UseImports.List, UseImports.Path, any.bound, any.nonliteral, bounded.leads_to, derived-field, fairness.strong-formula, fairness.weak, fairness.weak-formula, filtered-comprehension, flag.experimental-struct-lets, free-action-call, guard.implies, guard.or, guarded-require, helper.qualified, inferred-bitvec-set, int-min-literal, int.to_nat, int.to_rational, map.is_empty, map.len, map.update, method.map.all, method.map.any, method.map.filter, method.map.map_values, method.option.and_then, method.option.filter, method.option.is_none, method.option.map, method.option.unwrap_or, method.result.and_then, method.result.is_err, method.result.is_ok, method.result.map, method.result.map_err, method.result.unwrap_or, method.seq.count, method.seq.filter, method.seq.find, method.seq.flat_map, method.set.all, method.set.any, method.set.closure, method.set.count, method.set.domain, method.set.filter, method.set.flat_map, method.set.join, method.set.map, method.set.range, method.set.rclosure, method.set.reachable, method.set.transpose, model.extension, nat.to_rational, option-qualified-some, option.try-callback, predicate.closure, predicate.explicit-return, primitive-impl, property.free, property.inline, range.to_nat, range.to_rational, recursive-variant, renamed-module, result.try-callback, seq.is_empty, seq.len, seq.update, set.is_empty, set.len, setting.deadlock, setting.init, setting.invariants, setting.next, setting.terminal, shorthand, spread, string.is_empty, transitive-import, try-in-expression, try-option, within.deadline

## Open requests by cause

Each request is one entry and model with one target. Counts overlap. Omissions describe additional open settings, so the rows cannot be summed.

| Cause or exclusion | Requests | Models | Also blocked by (shared requests) |
|---|---:|---|---|
| Omitted fairness | 2 | `missing`, `moving` | The binder contains a step predicate (2), Omitted properties (2) |
| Omitted properties | 2 | `missing`, `moving` | The binder contains a step predicate (2), Omitted fairness (2) |
| The binder contains a step predicate | 2 | `missing`, `moving` | Omitted fairness (2), Omitted properties (2) |
| Delivery proved and refuted as requested. Test-only expect@4 remains outside the negative claim | 1 | `scheduler_can_refuse` | None |
| The checker cannot certify a violation at an excluded successor | 1 | `beyond` | None |

## Inventory v2

All 599 extracted symbols mapped, 0 unclassified within the scan. 89 crosswalk entries are excluded (internal representations, test plumbing or grouping nodes). Every [catalog](../../ci/language_coverage/catalog.tsv) entry outside the measured pairs and exclusions is untested. Lowering-only forms and combinations remain a partial inventory. No language-wide percentage.

See the [method and exclusions](../../ci/language_coverage/README.md) and [compact evidence](../../ci/language_coverage/snapshot.json). The examples vary context with source declarations only. These checks give no credit for Pipeline, the fixed 294, blind or large instances, scale, every-size families or invariant discovery. The [fragment census](https://github.com/vrai-lang/vrai/issues/606) measures eligibility separately.

Boat collection took 2712.1 seconds after the Rust builds. Peak child RSS was 1287.6 MiB. The hosted job reports its own runner minutes. No forecast from this observation.

## Paired requests

The Rust columns show default and experimental lowering, then the ordinary checker. The last column names the experimental certificate engine and any exclusions. A projection leaves the row open. Witnesses below describe source dependence, not translation proofs.

### option.present

**checked**. Option.is_some in an invariant (`State::present`). Both duties answered.

0 → 1 → 0 yields Some(0), Some(1). Jumping to 2 yields None.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`option`](../../ci/language_coverage/pilot.spock#L21) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`absent`](../../ci/language_coverage/pilot.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### step.change

**checked**. Changing step property (`State::unit`). Both duties answered.

0 → 1 → 0 satisfies the step equation in both directions. 0 → 2 breaks it on a changing edge.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`step`](../../ci/language_coverage/pilot.spock#L28) | yes / yes | ok | verified-full · induction [`StepStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/StepStatementV11.lean) |
| [`skip`](../../ci/language_coverage/pilot.spock#L33) | yes / yes | step_property | refuted · finite [`StepStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/StepStatementV11.lean) |

### constraint.edge

**unsupported**. Invariant at a constrained boundary (`State::wider`). The checker cannot certify a violation at an excluded successor.

Counting through 1 still checks excluded successor 2. Admitting 2 makes 3 the excluded successor and breaks wider.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`boundary`](../../ci/language_coverage/pilot.spock#L35) | yes / yes | ok | verified-full-constrained · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · under `constraints@2` |
| [`beyond`](../../ci/language_coverage/pilot.spock#L41) | yes / yes | invariant | unverified · no certificate · under `constraints@2` |

### fair.property

**checked**. Fairness function requested as a property (`State::schedule`). Both duties answered.

The toggle is always enabled. Weak fairness excludes stuttering at 0 forever. Removing the assumption admits that run.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fair`](../../ci/language_coverage/pilot.spock#L43) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`unfair`](../../ci/language_coverage/pilot.spock#L49) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### branch.recover

**checked**. Always a possible route to recovery (`State::routes_exist`). Both duties answered.

Every site can reach Serving. Making StandbySync a sink strands the path from PrimaryDown even though direct service remains possible.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`every_site_recoverable`](../../spock/examples/recovery_routes.spock#L26) | yes / yes | ok | verified-full · finite [`BranchStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BranchStatementV11.lean) |
| [`every_site_recoverable`](../../ci/language_coverage/stranded.spock#L20) | yes / yes | property | refuted · finite [`BranchStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BranchStatementV11.lean) |

### chance.retry

**partial**. Almost sure eventual delivery under scheduling (`State::delivery_guaranteed`). Delivery proved and refuted as requested. Test-only expect@4 remains outside the negative claim.

Each retry can deliver. Infinite misses have probability zero. A scheduler allowed to refuse can stay undelivered forever.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fair_coin`](../../spock/examples/retry_delivery.spock#L28) | yes / yes | ok | verified-full · finite [`ProbStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ProbStatementV11.lean) |
| [`scheduler_can_refuse`](../../spock/examples/retry_delivery.spock#L36) | yes / yes | property | refuted · finite [`ProbStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ProbStatementV11.lean) · omitted `expect@4` |

### fair.moves

**partial**. Quantified two-state recurrence under weak fairness (`State::moves`). The binder contains a step predicate.

Fair toggling leaves both 0 and 1 infinitely often. Fair jumps between 0 and 2 never leave 1 because they never visit it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`moving`](../../ci/language_coverage/pilot.spock#L55) | yes / yes | ok | verified-projected · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · omitted `fairness@2`, `properties@3` |
| [`missing`](../../ci/language_coverage/pilot.spock#L61) | yes / yes | property | verified-projected · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) · omitted `fairness@2`, `properties@3` |

### Builtin.Max

**checked**. Set.max (`State::largest`). Both duties answered.

The maximum is n, which exceeds one at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`largest_ok`](../../ci/language_coverage/sets.spock#L57) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`largest_bad`](../../ci/language_coverage/sets.spock#L62) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Min

**checked**. Set.min (`State::smallest`). Both duties answered.

The filter leaves n as the minimum. Only 2 exceeds one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`smallest_ok`](../../ci/language_coverage/sets.spock#L64) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`smallest_bad`](../../ci/language_coverage/sets.spock#L69) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Subsets

**checked**. Set.subsets (`State::power_set`). Both duties answered.

The singleton and full set are subsets. The pair containing 2 is absent.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`power_set_ok`](../../ci/language_coverage/sets.spock#L71) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`power_set_bad`](../../ci/language_coverage/sets.spock#L76) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.UnionAll

**checked**. Set.flatten (`State::flattened`). Both duties answered.

Flattening removes overlap at 0 and 1 but adds 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`flattened_ok`](../../ci/language_coverage/sets.spock#L78) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`flattened_bad`](../../ci/language_coverage/sets.spock#L83) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### set.is_empty

**checked**. Set.is_empty (`State::empty_set`). Both duties answered.

Only 2 survives the difference.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_set_ok`](../../ci/language_coverage/sets.spock#L85) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_set_bad`](../../ci/language_coverage/sets.spock#L90) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### set.len

**checked**. Set.len (`State::set_size`). Both duties answered.

Repeating either member preserves the size. Adding 2 raises it to three.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`set_size_ok`](../../ci/language_coverage/sets.spock#L92) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`set_size_bad`](../../ci/language_coverage/sets.spock#L97) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.all

**checked**. set.all (`State::every_member`). Both duties answered.

All members are below two until 2 joins the set.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`every_member_ok`](../../ci/language_coverage/sets.spock#L99) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`every_member_bad`](../../ci/language_coverage/sets.spock#L104) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.any

**checked**. set.any (`State::some_member`). Both duties answered.

A different member matches each toggle state. Neither matches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`some_member_ok`](../../ci/language_coverage/sets.spock#L106) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`some_member_bad`](../../ci/language_coverage/sets.spock#L111) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.count

**checked**. set.count (`State::member_count`). Both duties answered.

The predicate counts one, two and then three members.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`member_count_ok`](../../ci/language_coverage/sets.spock#L113) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`member_count_bad`](../../ci/language_coverage/sets.spock#L118) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.filter

**checked**. set.filter (`State::kept_members`). Both duties answered.

The filter keeps 1 on both toggle states and also 2 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`kept_members_ok`](../../ci/language_coverage/sets.spock#L120) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`kept_members_bad`](../../ci/language_coverage/sets.spock#L125) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.flat_map

**checked**. set.flat_map (`State::expanded`). Both duties answered.

The overlapping images stay within the bound until 2 contributes 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`expanded_ok`](../../ci/language_coverage/sets.spock#L127) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`expanded_bad`](../../ci/language_coverage/sets.spock#L132) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.map

**checked**. set.map (`State::images`). Both duties answered.

Shifting by 0 or 1 stays in bounds. Shifting by 2 produces 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`images_ok`](../../ci/language_coverage/sets.spock#L134) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`images_bad`](../../ci/language_coverage/sets.spock#L139) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.HasKey

**checked**. Map.contains_key (`State::has_key`). Both duties answered.

Both toggle values are keys. The jump lands on a missing key.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`has_key_ok`](../../ci/language_coverage/maps.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`has_key_bad`](../../ci/language_coverage/maps.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Keys

**checked**. Map.keys (`State::key_set`). Both duties answered.

The keys include 3 and n. Only 2 falls outside the allowed set.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`key_set_ok`](../../ci/language_coverage/maps.spock#L56) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`key_set_bad`](../../ci/language_coverage/maps.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Remove

**checked**. Map.remove (`State::removed`). Both duties answered.

Removing either existing key leaves one entry. Removing 2 leaves both.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`removed_ok`](../../ci/language_coverage/maps.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`removed_bad`](../../ci/language_coverage/maps.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### map.is_empty

**checked**. Map.is_empty (`State::empty_map`). Both duties answered.

Removing both allowed keys leaves an entry only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_map_ok`](../../ci/language_coverage/maps.spock#L70) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_map_bad`](../../ci/language_coverage/maps.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### map.len

**checked**. Map.len (`State::map_size`). Both duties answered.

Replacing a value preserves two entries. Inserting key 2 adds a third.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`map_size_ok`](../../ci/language_coverage/maps.spock#L77) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`map_size_bad`](../../ci/language_coverage/maps.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### map.update

**checked**. Map.update (`State::replaced`). Both duties answered.

The overwritten value stays below two on the toggle and reaches 2 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`replaced_ok`](../../ci/language_coverage/maps.spock#L84) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`replaced_bad`](../../ci/language_coverage/maps.spock#L89) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.all

**checked**. map.all (`State::every_entry`). Both duties answered.

Both values are bounded by their keys until key 1 holds 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`every_entry_ok`](../../ci/language_coverage/maps.spock#L91) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`every_entry_bad`](../../ci/language_coverage/maps.spock#L96) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.any

**checked**. map.any (`State::some_entry`). Both duties answered.

A matching entry exists for each toggle state but no entry has key 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`some_entry_ok`](../../ci/language_coverage/maps.spock#L98) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`some_entry_bad`](../../ci/language_coverage/maps.spock#L103) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.filter

**checked**. map.filter (`State::kept_entries`). Both duties answered.

Only key 0 survives until the value at key 1 rises to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`kept_entries_ok`](../../ci/language_coverage/maps.spock#L105) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`kept_entries_bad`](../../ci/language_coverage/maps.spock#L110) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.map.map_values

**checked**. map.map_values (`State::shifted`). Both duties answered.

The shifted value at key 4 is 2 or 3 on the toggle and 4 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shifted_ok`](../../ci/language_coverage/maps.spock#L112) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shifted_bad`](../../ci/language_coverage/maps.spock#L117) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.closure

**checked**. set.closure (`State::transitive`). Both duties answered.

A two-edge path connects 3 to 4 through either 0 or 1. Node 2 has no exit.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`transitive_ok`](../../ci/language_coverage/relations.spock#L37) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`transitive_bad`](../../ci/language_coverage/relations.spock#L42) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.domain

**checked**. set.domain (`State::sources`). Both duties answered.

Only the jump adds source 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`sources_ok`](../../ci/language_coverage/relations.spock#L44) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`sources_bad`](../../ci/language_coverage/relations.spock#L49) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.join

**checked**. set.join (`State::composed`). Both duties answered.

Either toggle value links the two relations. At 2 the join is empty.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`composed_ok`](../../ci/language_coverage/relations.spock#L51) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`composed_bad`](../../ci/language_coverage/relations.spock#L56) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.range

**checked**. set.range (`State::destinations`). Both duties answered.

The destinations stay in bounds until 2 appears.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`destinations_ok`](../../ci/language_coverage/relations.spock#L58) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`destinations_bad`](../../ci/language_coverage/relations.spock#L63) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.rclosure

**checked**. set.rclosure (`State::reflexive`). Both duties answered.

The declared nodes gain diagonal edges. Node 2 has none.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reflexive_ok`](../../ci/language_coverage/relations.spock#L65) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reflexive_bad`](../../ci/language_coverage/relations.spock#L70) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.reachable

**checked**. set.reachable (`State::connected`). Both duties answered.

Both 0 and 1 reach 4 via 3. Starting at 2 cannot reach 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`connected_ok`](../../ci/language_coverage/relations.spock#L72) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`connected_bad`](../../ci/language_coverage/relations.spock#L77) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.set.transpose

**checked**. set.transpose (`State::reversed`). Both duties answered.

The reversed edges connect 4 to both toggle values but never to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reversed_ok`](../../ci/language_coverage/relations.spock#L79) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reversed_bad`](../../ci/language_coverage/relations.spock#L84) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.init

**checked**. init (`State::initial_bound`). Both duties answered.

Reflection fixes the initial 1. Starting at 0 instead reaches 2 on the first step.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`initial_bound_ok`](../../ci/language_coverage/settings.spock#L22) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`initial_bound_bad`](../../ci/language_coverage/settings.spock#L27) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.next

**checked**. next (`State::unit_interval`). Both duties answered.

From 0 the toggle stays in the unit interval. The jump reaches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`unit_interval_ok`](../../ci/language_coverage/settings.spock#L29) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`unit_interval_bad`](../../ci/language_coverage/settings.spock#L34) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.invariants

**checked**. invariants (`State::avoids_two`). Both duties answered.

Stuttering at 0 satisfies the invariant. Jumping to 2 breaks it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`avoids_two_ok`](../../ci/language_coverage/settings.spock#L36) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`avoids_two_bad`](../../ci/language_coverage/settings.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### model.extension

**checked**. model.extension (`State::near_start`). Both duties answered.

The child replaces the failing step with a toggle. The grandchild restores it and breaks the inherited bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`near_start_ok`](../../ci/language_coverage/settings.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`near_start_bad`](../../ci/language_coverage/settings.spock#L50) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ModelEntry.Spec

**checked**. ModelEntry / Spec (`State::stays_small`). Both duties answered.

Both specs start at 0. Only the second spec supplies a step to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`stays_small_ok`](../../ci/language_coverage/settings.spock#L54) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`stays_small_bad`](../../ci/language_coverage/settings.spock#L59) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ModelEntry.Const

**checked**. ModelEntry / Const (`State::narrow`). Both duties answered.

The first step subtracts 0 from WIDTH. A binding of 1 satisfies the bound and 2 breaks it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`narrow_ok`](../../ci/language_coverage/bindings.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`narrow_bad`](../../ci/language_coverage/bindings.spock#L16) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Domain.In

**checked**. Domain / In (`State::member`). Both duties answered.

The set contains witnesses for 0 and 1 but none for 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`member_ok`](../../ci/language_coverage/quantified_domains.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`member_bad`](../../ci/language_coverage/quantified_domains.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Domain.Seq

**checked**. Domain / Seq (`State::repeated`). Both duties answered.

Counting both occurrences gives 0 or 2 on the toggle and 4 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`repeated_ok`](../../ci/language_coverage/quantified_domains.spock#L26) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`repeated_bad`](../../ci/language_coverage/quantified_domains.spock#L31) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Domain.Type

**checked**. Domain / Type (`State::typed`). Both duties answered.

Both Boolean values are needed to cover the toggle. Neither gives 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`typed_ok`](../../ci/language_coverage/quantified_domains.spock#L33) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`typed_bad`](../../ci/language_coverage/quantified_domains.spock#L38) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.All

**checked**. Quant / All (`State::universal`). Both duties answered.

Both pairs sum to 1. At 2 the universal bound fails.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`universal_ok`](../../ci/language_coverage/quantified_domains.spock#L40) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`universal_bad`](../../ci/language_coverage/quantified_domains.spock#L45) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.Exists

**checked**. Quant / Exists (`State::witness`). Both duties answered.

A different tuple witnesses each toggle state. No tuple starts with 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`witness_ok`](../../ci/language_coverage/quantified_domains.spock#L47) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`witness_bad`](../../ci/language_coverage/quantified_domains.spock#L52) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.Choose

**checked**. Quant / Choose (`State::chosen`). Both duties answered.

Each state has one choice. Only the choice at 2 breaks the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`chosen_ok`](../../ci/language_coverage/quantified_domains.spock#L54) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`chosen_bad`](../../ci/language_coverage/quantified_domains.spock#L59) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Quant.Sum

**checked**. Quant / Sum (`State::total`). Both duties answered.

The sum is 0 or 3 on the toggle and 6 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`total_ok`](../../ci/language_coverage/quantified_domains.spock#L61) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`total_bad`](../../ci/language_coverage/quantified_domains.spock#L66) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Index

**checked**. ExprKind / Index (`State::indexed`). Both duties answered.

Only index 2 selects false. All three indices are in bounds.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`indexed_ok`](../../ci/language_coverage/collections.spock#L17) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`indexed_bad`](../../ci/language_coverage/collections.spock#L22) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Seq

**checked**. ExprKind / Seq (`State::ordered`). Both duties answered.

Only the jump produces the forbidden ordered pair.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`ordered_ok`](../../ci/language_coverage/collections.spock#L24) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`ordered_bad`](../../ci/language_coverage/collections.spock#L29) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Set

**checked**. ExprKind / Set (`State::dedup`). Both duties answered.

Inserting 0 or 1 leaves the set unchanged. Inserting 2 adds an element.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`dedup_ok`](../../ci/language_coverage/collections.spock#L31) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`dedup_bad`](../../ci/language_coverage/collections.spock#L36) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Map

**checked**. ExprKind / Map (`State::table`). Both duties answered.

The map swaps 0 and 1 but fixes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`table_ok`](../../ci/language_coverage/collections.spock#L38) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`table_bad`](../../ci/language_coverage/collections.spock#L43) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.SeqOf

**checked**. ExprKind / SeqOf (`State::sequence`). Both duties answered.

The last repeated element maps to 1 or 2 on the toggle and 3 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`sequence_ok`](../../ci/language_coverage/collections.spock#L45) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`sequence_bad`](../../ci/language_coverage/collections.spock#L50) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.SetOf

**checked**. ExprKind / SetOf (`State::image`). Both duties answered.

The tuple sums include 0 and 1 but exclude 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`image_ok`](../../ci/language_coverage/collections.spock#L52) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`image_bad`](../../ci/language_coverage/collections.spock#L57) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### filtered-comprehension

**checked**. filtered comprehension (`State::filtered`). Both duties answered.

Filtering leaves two elements at 0, one at 1 and none at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`filtered_ok`](../../ci/language_coverage/collections.spock#L59) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`filtered_bad`](../../ci/language_coverage/collections.spock#L64) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PathStep.Index

**checked**. PathStep / Index (`State::updated`). Both duties answered.

The indexed update clears slot 2 only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`updated_ok`](../../ci/language_coverage/collections.spock#L66) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`updated_bad`](../../ci/language_coverage/collections.spock#L71) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.SelfValue

**checked**. ExprKind / SelfValue (`State::receiver`). Both duties answered.

The whole receiver equals the forbidden state only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`receiver_ok`](../../ci/language_coverage/records.spock#L28) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`receiver_bad`](../../ci/language_coverage/records.spock#L33) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Field

**checked**. ExprKind / Field (`State::selected`). Both duties answered.

The right field exceeds the left only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`selected_ok`](../../ci/language_coverage/records.spock#L35) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`selected_bad`](../../ci/language_coverage/records.spock#L40) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Struct

**checked**. ExprKind / Struct (`State::built`). Both duties answered.

Only the record built at 2 equals the forbidden record.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`built_ok`](../../ci/language_coverage/records.spock#L42) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`built_bad`](../../ci/language_coverage/records.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Tuple

**checked**. ExprKind / Tuple (`State::tupled`). Both duties answered.

The first tuple component reaches 2 only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`tupled_ok`](../../ci/language_coverage/records.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`tupled_bad`](../../ci/language_coverage/records.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Component

**checked**. ExprKind / Component (`State::component`). Both duties answered.

Reading component 1 gives 0 or 1 on the toggle and 2 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`component_ok`](../../ci/language_coverage/records.spock#L56) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`component_bad`](../../ci/language_coverage/records.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### shorthand

**checked**. shorthand (`State::shortened`). Both duties answered.

The shorthand field reads the local value, which is negative only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shortened_ok`](../../ci/language_coverage/records.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shortened_bad`](../../ci/language_coverage/records.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### spread

**checked**. Record update with spread (`State::preserved`). Both duties answered.

The spread preserves the left field. Only 2 exceeds the new right field.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`preserved_ok`](../../ci/language_coverage/records.spock#L70) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`preserved_bad`](../../ci/language_coverage/records.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PathStep.Field

**checked**. PathStep / Field (`State::replaced`). Both duties answered.

Updating the left field breaks the ordering only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`replaced_ok`](../../ci/language_coverage/records.spock#L77) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`replaced_bad`](../../ci/language_coverage/records.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Const

**checked**. Item / Const (`State::permitted`). Both duties answered.

The declared ceiling accepts both 0 and 1 but rejects 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`permitted_ok`](../../ci/language_coverage/values.spock#L21) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`permitted_bad`](../../ci/language_coverage/values.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.If

**checked**. ExprKind / If (`State::branch`). Both duties answered.

The toggle uses both arms. At 2 the nonzero arm fails.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`branch_ok`](../../ci/language_coverage/values.spock#L28) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`branch_bad`](../../ci/language_coverage/values.spock#L33) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Mul

**checked**. BinaryOp / Mul (`State::square`). Both duties answered.

Squaring 0 and 1 preserves them. Squaring 2 gives 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`square_ok`](../../ci/language_coverage/values.spock#L35) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`square_bad`](../../ci/language_coverage/values.spock#L40) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Div

**checked**. BinaryOp / Div (`State::half`). Both duties answered.

Integer halves of 0 and 1 are zero. The half of 2 is one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`half_ok`](../../ci/language_coverage/values.spock#L42) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`half_bad`](../../ci/language_coverage/values.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Rem

**checked**. BinaryOp / Rem (`State::residue`). Both duties answered.

0 and 1 equal their residues modulo two. 2 has residue zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`residue_ok`](../../ci/language_coverage/values.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`residue_bad`](../../ci/language_coverage/values.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Add

**checked**. BinaryOp / Add (`State::incremented`). Both duties answered.

Adding one gives 1 or 2 on the toggle and 3 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`incremented_ok`](../../ci/language_coverage/integer_ops.spock#L13) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`incremented_bad`](../../ci/language_coverage/integer_ops.spock#L18) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Sub

**checked**. BinaryOp / Sub (`State::remaining`). Both duties answered.

The remaining allowance goes negative only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`remaining_ok`](../../ci/language_coverage/integer_ops.spock#L20) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`remaining_bad`](../../ci/language_coverage/integer_ops.spock#L25) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### UnaryOp.Neg

**checked**. UnaryOp / Neg (`State::negated`). Both duties answered.

Negation takes 2 below the lower bound of -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`negated_ok`](../../ci/language_coverage/integer_ops.spock#L27) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`negated_bad`](../../ci/language_coverage/integer_ops.spock#L32) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### int-min-literal

**checked**. int min literal (`State::minimum`). Both duties answered.

The minimum Int has room for one increment before crossing the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`minimum_ok`](../../ci/language_coverage/integer_ops.spock#L34) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`minimum_bad`](../../ci/language_coverage/integer_ops.spock#L39) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Eq

**checked**. BinaryOp / Eq (`State::equal`). Both duties answered.

Only 2 equals the forbidden value.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`equal_ok`](../../ci/language_coverage/comparison_ops.spock#L15) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`equal_bad`](../../ci/language_coverage/comparison_ops.spock#L20) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Ne

**checked**. BinaryOp / Ne (`State::distinct`). Both duties answered.

Only the jump reaches the excluded value.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`distinct_ok`](../../ci/language_coverage/comparison_ops.spock#L22) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`distinct_bad`](../../ci/language_coverage/comparison_ops.spock#L27) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Ge

**checked**. BinaryOp / Ge (`State::at_least`). Both duties answered.

The ceiling equals the toggle maximum and lies below 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`at_least_ok`](../../ci/language_coverage/comparison_ops.spock#L29) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`at_least_bad`](../../ci/language_coverage/comparison_ops.spock#L34) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Gt

**checked**. BinaryOp / Gt (`State::above`). Both duties answered.

The ceiling of 2 is greater than 0 and 1 but equals the jump destination.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`above_ok`](../../ci/language_coverage/comparison_ops.spock#L36) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`above_bad`](../../ci/language_coverage/comparison_ops.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Le

**checked**. BinaryOp / Le (`State::at_most`). Both duties answered.

The inclusive upper bound admits 1 and excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`at_most_ok`](../../ci/language_coverage/comparison_ops.spock#L43) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`at_most_bad`](../../ci/language_coverage/comparison_ops.spock#L48) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Lt

**checked**. BinaryOp / Lt (`State::below_two`). Both duties answered.

The strict upper bound excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_two_ok`](../../ci/language_coverage/comparison_ops.spock#L50) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_two_bad`](../../ci/language_coverage/comparison_ops.spock#L55) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.And

**checked**. BinaryOp / And (`State::both`). Both duties answered.

At 0 the left test fails, at 1 the right fails and at 2 both hold.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`both_ok`](../../ci/language_coverage/boolean_ops.spock#L13) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`both_bad`](../../ci/language_coverage/boolean_ops.spock#L18) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Or

**checked**. BinaryOp / Or (`State::either`). Both duties answered.

Each toggle state satisfies a different arm. Neither holds at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`either_ok`](../../ci/language_coverage/boolean_ops.spock#L20) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`either_bad`](../../ci/language_coverage/boolean_ops.spock#L25) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Implies

**checked**. BinaryOp / Implies (`State::implied`). Both duties answered.

The antecedent holds at 1 and 2. Only 1 satisfies the consequent.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`implied_ok`](../../ci/language_coverage/boolean_ops.spock#L27) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`implied_bad`](../../ci/language_coverage/boolean_ops.spock#L32) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### UnaryOp.Not

**checked**. UnaryOp / Not (`State::excluded`). Both duties answered.

Negation excludes the jump destination.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`excluded_ok`](../../ci/language_coverage/boolean_ops.spock#L34) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`excluded_bad`](../../ci/language_coverage/boolean_ops.spock#L39) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Concat

**checked**. BinaryOp / Concat (`State::joined`). Both duties answered.

The appended element at index one exceeds the bound only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`joined_ok`](../../ci/language_coverage/set_and_seq_ops.spock#L15) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`joined_bad`](../../ci/language_coverage/set_and_seq_ops.spock#L20) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Diff

**checked**. BinaryOp / Diff (`State::difference`). Both duties answered.

Removing the reached number preserves 2 until the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`difference_ok`](../../ci/language_coverage/set_and_seq_ops.spock#L22) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`difference_bad`](../../ci/language_coverage/set_and_seq_ops.spock#L27) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Intersect

**checked**. BinaryOp / Intersect (`State::intersection`). Both duties answered.

Only the singleton containing 2 has empty intersection.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`intersection_ok`](../../ci/language_coverage/set_and_seq_ops.spock#L29) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`intersection_bad`](../../ci/language_coverage/set_and_seq_ops.spock#L34) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Union

**checked**. BinaryOp / Union (`State::united`). Both duties answered.

Union adds a new element only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`united_ok`](../../ci/language_coverage/set_and_seq_ops.spock#L36) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`united_bad`](../../ci/language_coverage/set_and_seq_ops.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Subset

**checked**. BinaryOp / Subset (`State::included`). Both duties answered.

The left set is first a proper subset, then equal. At 2 it has an extra element.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`included_ok`](../../ci/language_coverage/set_and_seq_ops.spock#L43) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`included_bad`](../../ci/language_coverage/set_and_seq_ops.spock#L48) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.In

**checked**. BinaryOp / In (`State::member`). Both duties answered.

Both toggle states are members. The jump destination is absent.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`member_ok`](../../ci/language_coverage/set_and_seq_ops.spock#L50) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`member_bad`](../../ci/language_coverage/set_and_seq_ops.spock#L55) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Xor

**checked**. BinaryOp / Xor (`State::flipped`). Both duties answered.

Flipping the low bit swaps 0 and 1 but turns 2 into 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`flipped_ok`](../../ci/language_coverage/bit_ops.spock#L13) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`flipped_bad`](../../ci/language_coverage/bit_ops.spock#L18) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Shl

**checked**. BinaryOp / Shl (`State::shift_left`). Both duties answered.

The shifted toggle values are 0 and 2. The jump yields 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shift_left_ok`](../../ci/language_coverage/bit_ops.spock#L20) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shift_left_bad`](../../ci/language_coverage/bit_ops.spock#L25) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BinaryOp.Shr

**checked**. BinaryOp / Shr (`State::shift_right`). Both duties answered.

Shifting right clears 1 but leaves 2 shifted to 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shift_right_ok`](../../ci/language_coverage/bit_ops.spock#L27) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shift_right_bad`](../../ci/language_coverage/bit_ops.spock#L32) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### inferred-bitvec-set

**checked**. inferred bitvec set (`State::inferred`). Both duties answered.

The probe fixes the width of both unsuffixed members. The set excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`inferred_ok`](../../ci/language_coverage/bit_ops.spock#L34) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`inferred_bad`](../../ci/language_coverage/bit_ops.spock#L39) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### try-in-expression

**checked**. try in expression (`State::propagated`). Both duties answered.

The addition receives both successful payloads. At 2 the error returns before addition.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`propagated_ok`](../../ci/language_coverage/try_ops.spock#L17) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`propagated_bad`](../../ci/language_coverage/try_ops.spock#L22) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### try-option

**checked**. try option (`State::optional`). Both duties answered.

Both toggle values flow through the binding. At 2 the function returns None.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`optional_ok`](../../ci/language_coverage/try_ops.spock#L24) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`optional_bad`](../../ci/language_coverage/try_ops.spock#L29) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Given.Const

**checked**. Given / Const (`State::configured`). Both duties answered.

The supplied constant sets the imported upper bound to 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`configured_ok`](../../ci/language_coverage/given_const.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`configured_bad`](../../ci/language_coverage/given_const.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Given.Type

**checked**. Given / Type (`State::typed`). Both duties answered.

The supplied type lets the imported identity carry each reached integer into the comparison.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`typed_ok`](../../ci/language_coverage/given_type.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`typed_bad`](../../ci/language_coverage/given_type.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Use

**checked**. Item / Use (`State::selected`). Both duties answered.

The imported item supplies the only ceiling in scope. It excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`selected_ok`](../../ci/language_coverage/single.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`selected_bad`](../../ci/language_coverage/single.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### UseImports.Glob

**checked**. UseImports / Glob (`State::opened`). Both duties answered.

The wildcard brings the ceiling into scope. Only 2 exceeds it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`opened_ok`](../../ci/language_coverage/glob.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`opened_bad`](../../ci/language_coverage/glob.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### UseImports.List

**checked**. UseImports / List (`State::listed_bound`). Both duties answered.

The explicit list binds the ceiling to top. Only 2 exceeds it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`listed_bound_ok`](../../ci/language_coverage/listed.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`listed_bound_bad`](../../ci/language_coverage/listed.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### renamed-module

**checked**. renamed module (`State::qualified`). Both duties answered.

The bound is reached through the module alias. It excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`qualified_ok`](../../ci/language_coverage/renamed.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`qualified_bad`](../../ci/language_coverage/renamed.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### transitive-import

**checked**. transitive import (`State::indirect_bound`). Both duties answered.

The predicate in the first import reads the ceiling from the second import. Only 2 exceeds it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`indirect_bound_ok`](../../ci/language_coverage/indirect.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`indirect_bound_bad`](../../ci/language_coverage/indirect.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.BitVec

**checked**. ExprKind / BitVec (`State::offset`). Both duties answered.

Adding the signed minimum to 0 and 1 gives at most -127. At 2 the sum is -126.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`offset_ok`](../../ci/language_coverage/fixed.spock#L18) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`offset_bad`](../../ci/language_coverage/fixed.spock#L23) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.BitVec

**checked**. PatternKind / BitVec (`State::endpoints`). Both duties answered.

The signed patterns match -128 and -127. At 2 the value -126 falls through.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`endpoints_ok`](../../ci/language_coverage/fixed.spock#L25) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`endpoints_bad`](../../ci/language_coverage/fixed.spock#L30) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Int

**checked**. PatternKind / Int (`State::matched`). Both duties answered.

0 and 1 match distinct integer arms. 2 falls through.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`matched_ok`](../../ci/language_coverage/values.spock#L56) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`matched_bad`](../../ci/language_coverage/values.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Stmt.Let

**checked**. Stmt / Let (`State::single`). Both duties answered.

An action binds Pending<Int> to Some(1) or None to alternate 0 and 1. Binding Some(2) breaks the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`single_ok`](../../ci/language_coverage/alias_action.spock#L21) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`single_bad`](../../ci/language_coverage/alias_action.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeDef.Alias

**checked**. TypeDef / Alias (`State::reversed`). Both duties answered.

Reversed<Int, Bool> puts the counter second. The bound accepts 0 and 1 and fails at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reversed_ok`](../../ci/language_coverage/aliases.spock#L23) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reversed_bad`](../../ci/language_coverage/aliases.spock#L28) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeExprKind.Path

**checked**. TypeExprKind / Path (`State::tagged`). Both duties answered.

Tagged resolves through Reversed at Int and Bool. The Boolean tag records equality to 1 and fails at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`tagged_ok`](../../ci/language_coverage/aliases.spock#L30) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`tagged_bad`](../../ci/language_coverage/aliases.spock#L35) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Tuple

**checked**. Type / Tuple (`State::paired`). Both duties answered.

Destructuring (n, 1) orders the fields at 0 and 1 but reverses them at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`paired_ok`](../../ci/language_coverage/values.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`paired_bad`](../../ci/language_coverage/values.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### AnyBody.Arms

**checked**. AnyBody / Arms (`State::literal_arms`). Both duties answered.

The second arm yields 1 or 2 alongside the reset to 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`literal_arms_ok`](../../ci/language_coverage/choices.spock#L43) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`literal_arms_bad`](../../ci/language_coverage/choices.spock#L49) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### AnyBody.Block

**checked**. AnyBody / Block (`State::block_choice`). Both duties answered.

The block computes a candidate and rejects it when it exceeds the cap.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`block_choice_ok`](../../ci/language_coverage/choices.spock#L51) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`block_choice_bad`](../../ci/language_coverage/choices.spock#L57) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Random

**checked**. ExprKind / Random (`State::drawn`). Both duties answered.

Safety checks both possible draws. Only the larger domain includes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`drawn_ok`](../../ci/language_coverage/draw.spock#L13) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`drawn_bad`](../../ci/language_coverage/draw.spock#L19) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.Any

**checked**. Step / Any (`State::nested_choice`). Both duties answered.

The inner choice can reach 2 even though the outer reset stays safe.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`nested_choice_ok`](../../ci/language_coverage/choices.spock#L59) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`nested_choice_bad`](../../ci/language_coverage/choices.spock#L65) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.OneOf

**checked**. Step / OneOf (`State::picked`). Both duties answered.

The action binds either endpoint of the set before updating the state.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`picked_ok`](../../ci/language_coverage/choices.spock#L67) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`picked_bad`](../../ci/language_coverage/choices.spock#L73) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### any.bound

**checked**. any.bound (`State::sum_limit`). Both duties answered.

Two binders can sum to 2 only when both can choose 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`sum_limit_ok`](../../ci/language_coverage/choices.spock#L75) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`sum_limit_bad`](../../ci/language_coverage/choices.spock#L81) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### any.nonliteral

**checked**. any.nonliteral (`State::computed_arm`). Both duties answered.

The computed arm subtracts the current value from the cap. The other arm resets to 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`computed_arm_ok`](../../ci/language_coverage/choices.spock#L83) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`computed_arm_bad`](../../ci/language_coverage/choices.spock#L89) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.Bind

**checked**. Step / Bind (`State::composed`). Both duties answered.

The first action produces a temporary 3. The continuation subtracts 2 or 1 before yielding.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`composed_ok`](../../ci/language_coverage/actions.spock#L41) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`composed_bad`](../../ci/language_coverage/actions.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.If

**checked**. Step / If (`State::selected_arm`). Both duties answered.

The zero branch sets the cap and the other branch resets to 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`selected_arm_ok`](../../ci/language_coverage/actions.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`selected_arm_bad`](../../ci/language_coverage/actions.spock#L55) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.Match

**checked**. Step / Match (`State::matched_step`). Both duties answered.

The zero arm passes the cap to a step and the fallback resets to 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`matched_step_ok`](../../ci/language_coverage/actions.spock#L57) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`matched_step_bad`](../../ci/language_coverage/actions.spock#L63) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.Yield

**checked**. Step / Yield (`State::returned`). Both duties answered.

The final record alternates 0 with the cap.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`returned_ok`](../../ci/language_coverage/actions.spock#L65) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`returned_bad`](../../ci/language_coverage/actions.spock#L71) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Step.Stop

**checked**. Step / Stop (`State::stopped`). Both duties answered.

A false guard stops the jump to 2 without suppressing the enabled toggle.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`stopped_ok`](../../ci/language_coverage/guards.spock#L55) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`stopped_bad`](../../ci/language_coverage/guards.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Stmt.Require

**checked**. Stmt / Require (`State::required`). Both duties answered.

The guard discards choices above the cap before yielding.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`required_ok`](../../ci/language_coverage/guards.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`required_bad`](../../ci/language_coverage/guards.spock#L69) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Stmt.RequireLet

**checked**. Stmt / RequireLet (`State::unpacked`). Both duties answered.

A rejected tuple blocks the step. A matching tuple binds the value written to the state.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`unpacked_ok`](../../ci/language_coverage/guards.spock#L71) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`unpacked_bad`](../../ci/language_coverage/guards.spock#L77) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### guard.implies

**checked**. guard.implies (`State::implied`). Both duties answered.

Only 2 needs permission. A false antecedent admits 0 and 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`implied_ok`](../../ci/language_coverage/guards.spock#L79) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`implied_bad`](../../ci/language_coverage/guards.spock#L85) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### guard.or

**checked**. guard.or (`State::disjoined`). Both duties answered.

Zero bypasses division. The right disjunct admits 2 only when the cap reaches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`disjoined_ok`](../../ci/language_coverage/guards.spock#L87) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`disjoined_bad`](../../ci/language_coverage/guards.spock#L93) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### guarded-require

**checked**. guarded require (`State::scoped_guard`). Both duties answered.

The guard computes the remaining allowance in a local scope. Only the larger cap permits 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scoped_guard_ok`](../../ci/language_coverage/guards.spock#L95) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scoped_guard_bad`](../../ci/language_coverage/guards.spock#L101) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### free-action-call

**checked**. free action call (`State::delegated`). Both duties answered.

A free action receives the current state and cap and returns their difference.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`delegated_ok`](../../ci/language_coverage/free_action.spock#L15) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`delegated_bad`](../../ci/language_coverage/free_action.spock#L21) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Rational

**checked**. ExprKind / Rational (`State::discounted`). Both duties answered.

Adding -0.5 to 0 and 1 gives at most one half. At 2 the sum is three halves.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`discounted_ok`](../../ci/language_coverage/decimal.spock#L19) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`discounted_bad`](../../ci/language_coverage/decimal.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Mul

**checked**. RationalOp / Mul (`State::scaled`). Both duties answered.

The rate 1.25e-1 is exactly one eighth. Multiplying by 2 exceeds the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scaled_ok`](../../ci/language_coverage/decimal.spock#L26) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scaled_bad`](../../ci/language_coverage/decimal.spock#L31) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithMode.Wrapping

**checked**. ArithMode / Wrapping (`State::wraps`). Both duties answered.

254 plus two wraps to zero. From 253 the same addition yields 255.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`wraps_ok`](../../ci/language_coverage/byte.spock#L9) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`wraps_bad`](../../ci/language_coverage/byte.spock#L14) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### UseImports.Path

**checked**. UseImports / Path (`State::below`). Both duties answered.

The qualified imported bound accepts 0 and 1 but rejects 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_ok`](../../ci/language_coverage/imported.spock#L11) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_bad`](../../ci/language_coverage/imported.spock#L16) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### flag.experimental-struct-lets

**checked**. experimental-struct-lets (`State::extracted`). Both duties answered.

A struct let reads the reachable field at 0, 1 and the failing 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`extracted_ok`](../../ci/language_coverage/destructure.spock#L10) | no / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`extracted_bad`](../../ci/language_coverage/destructure.spock#L15) | no / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### fair.visits

**checked**. Quantified visits under weak fairness (`State::visits`). Both duties answered.

Weak fairness forces visits to 0 and 1. The jump cycle visits only 0 and 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`visits_ok`](../../ci/language_coverage/visits.spock#L17) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`visits_bad`](../../ci/language_coverage/visits.spock#L23) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### constrained.fair.visits

**checked**. Quantified visits with constrained successors and weak fairness (`State::bounded`). Both duties answered.

The constraint excludes the jump to 2. The admitted toggle visits 1. The broken cycle alternates between 0 and -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`bounded_ok`](../../ci/language_coverage/visits.spock#L29) | yes / yes | ok | verified-full-constrained · finite [`ConfinedStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ConfinedStatementV11.lean) · under `constraints@2` |
| [`bounded_bad`](../../ci/language_coverage/visits.spock#L36) | yes / yes | property | refuted · finite [`ConfinedStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/ConfinedStatementV11.lean) · under `constraints@2` |

### option.try-callback

**checked**. option.try callback (`State::optional`). Both duties answered.

At 0 the callback returns None before division and map keeps the outer Some. At 1 it yields Some(2), at 2 only Some(1).

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`optional_ok`](../../ci/language_coverage/callbacks.spock#L29) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`optional_bad`](../../ci/language_coverage/callbacks.spock#L34) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### result.try-callback

**checked**. result.try callback (`State::fallible`). Both duties answered.

At 0 the callback propagates Err(7) before division. Dividing by 1 yields Ok(2), but dividing by 2 yields Ok(1).

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fallible_ok`](../../ci/language_coverage/callbacks.spock#L36) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`fallible_bad`](../../ci/language_coverage/callbacks.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Char

**checked**. PatternKind / Char (`State::letter`). Both duties answered.

The alternatives match a and lowercase lambda. The jump yields uppercase lambda.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`letter_ok`](../../ci/language_coverage/text_patterns.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`letter_bad`](../../ci/language_coverage/text_patterns.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Str

**checked**. PatternKind / Str (`State::word`). Both duties answered.

The arms match the empty string and café. The jump drops the accent and falls through.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`word_ok`](../../ci/language_coverage/text_patterns.spock#L26) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`word_bad`](../../ci/language_coverage/text_patterns.spock#L31) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.MapOf

**checked**. ExprKind / MapOf (`State::mapped`). Both duties answered.

At key (1, 3) the value is 1 or 2 on the toggle and 3 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`mapped_ok`](../../ci/language_coverage/tuple_map.spock#L14) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`mapped_bad`](../../ci/language_coverage/tuple_map.spock#L19) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Not

**checked**. BvOp / Not (`State::complement`). Both duties answered.

Complementing -128 and -127 gives 127 and 126. At 2 both the i8 and u64 complements fall below their bounds.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`complement_ok`](../../ci/language_coverage/bitwise.spock#L36) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`complement_bad`](../../ci/language_coverage/bitwise.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.And

**checked**. BitOp / And (`State::masked`). Both duties answered.

Only 2 sets the selected bit.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`masked_ok`](../../ci/language_coverage/bitwise.spock#L43) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`masked_bad`](../../ci/language_coverage/bitwise.spock#L48) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.Or

**checked**. BitOp / Or (`State::filled`). Both duties answered.

Setting the low bit gives 1 for 0 and 1, but 3 for 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`filled_ok`](../../ci/language_coverage/bitwise.spock#L50) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`filled_bad`](../../ci/language_coverage/bitwise.spock#L55) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.Xor

**checked**. BitOp / Xor (`State::flipped`). Both duties answered.

Flipping the low bit exchanges 0 and 1 and takes 2 to 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`flipped_ok`](../../ci/language_coverage/bitwise.spock#L57) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`flipped_bad`](../../ci/language_coverage/bitwise.spock#L62) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.Shl

**checked**. BitOp / Shl (`State::discarded`). Both duties answered.

Left shift drops the high bit of 128 and 129. Shifting 130 leaves 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`discarded_ok`](../../ci/language_coverage/bitwise.spock#L64) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`discarded_bad`](../../ci/language_coverage/bitwise.spock#L69) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.Shr

**checked**. BitOp / Shr (`State::extended`). Both duties answered.

An arithmetic shift of -4 or -3 gives -2. Shifting -2 gives -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`extended_ok`](../../ci/language_coverage/bitwise.spock#L71) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`extended_bad`](../../ci/language_coverage/bitwise.spock#L76) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.WrappingShl

**checked**. BitOp / WrappingShl (`State::reduced`). Both duties answered.

Count 17 reduces to 1 at width 16, taking 0 and 1 to 0 and 2, but 2 to 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reduced_ok`](../../ci/language_coverage/bitwise.spock#L78) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reduced_bad`](../../ci/language_coverage/bitwise.spock#L83) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BitOp.WrappingShr

**checked**. BitOp / WrappingShr (`State::negative_count`). Both duties answered.

The raw count 249 reduces to 1. Both negative operands shift to -1, while 0 stays zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`negative_count_ok`](../../ci/language_coverage/bitwise.spock#L85) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`negative_count_bad`](../../ci/language_coverage/bitwise.spock#L90) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.CharCode

**checked**. Char.code (`State::scalar_code`). Both duties answered.

The codes for a and b are 97 and 98. The jump selects é with code 233.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scalar_code_ok`](../../ci/language_coverage/unicode.spock#L42) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scalar_code_bad`](../../ci/language_coverage/unicode.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.CharFromCode

**checked**. TextOp / CharFromCode (`State::from_code`). Both duties answered.

Codes 97 and 98 select a and b. Code 99 gives c while the jump expects é.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`from_code_ok`](../../ci/language_coverage/unicode.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`from_code_bad`](../../ci/language_coverage/unicode.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.CharIsAscii

**checked**. Char.is_ascii (`State::ascii_letter`). Both duties answered.

The toggle selects ASCII letters. The jump selects é.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`ascii_letter_ok`](../../ci/language_coverage/unicode.spock#L56) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`ascii_letter_bad`](../../ci/language_coverage/unicode.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.CharLenUtf8

**checked**. Char.len_utf8 (`State::single_byte`). Both duties answered.

ASCII letters use one byte. The jump selects a two-byte scalar.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`single_byte_ok`](../../ci/language_coverage/unicode.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`single_byte_bad`](../../ci/language_coverage/unicode.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.CharToString

**checked**. Char.to_string (`State::as_string`). Both duties answered.

The scalar becomes a or b on the toggle. At 2 it becomes é.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`as_string_ok`](../../ci/language_coverage/unicode.spock#L70) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`as_string_bad`](../../ci/language_coverage/unicode.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.Ge

**checked**. TextOp / Ge (`State::at_least`). Both duties answered.

The comparison includes equality at b. The jump selects the larger é.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`at_least_ok`](../../ci/language_coverage/unicode.spock#L77) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`at_least_bad`](../../ci/language_coverage/unicode.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.Gt

**checked**. TextOp / Gt (`State::greater_than`). Both duties answered.

The letter c follows a and b and precedes é.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`greater_than_ok`](../../ci/language_coverage/unicode.spock#L84) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`greater_than_bad`](../../ci/language_coverage/unicode.spock#L89) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.Le

**checked**. TextOp / Le (`State::at_most`). Both duties answered.

The empty string precedes é and equality is allowed. The jump appends a suffix.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`at_most_ok`](../../ci/language_coverage/unicode.spock#L91) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`at_most_bad`](../../ci/language_coverage/unicode.spock#L96) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.Lt

**checked**. TextOp / Lt (`State::precedes`). Both duties answered.

The toggle selects strict prefixes. The jump selects the full string.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`precedes_ok`](../../ci/language_coverage/unicode.spock#L98) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`precedes_bad`](../../ci/language_coverage/unicode.spock#L103) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrByteLen

**checked**. String.byte_len (`State::byte_length`). Both duties answered.

The empty string and é fit in two bytes. The jump adds a third byte.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`byte_length_ok`](../../ci/language_coverage/unicode.spock#L105) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`byte_length_bad`](../../ci/language_coverage/unicode.spock#L110) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrBytes

**checked**. String.bytes (`State::encoded`). Both duties answered.

The toggle yields no bytes or the UTF-8 encoding of é. The jump appends byte 97.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`encoded_ok`](../../ci/language_coverage/unicode.spock#L112) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`encoded_bad`](../../ci/language_coverage/unicode.spock#L117) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrChars

**checked**. String.chars (`State::scalars`). Both duties answered.

The toggle yields no scalars or just é. The jump adds a second scalar.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scalars_ok`](../../ci/language_coverage/unicode.spock#L119) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scalars_bad`](../../ci/language_coverage/unicode.spock#L124) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrConcat

**checked**. String.concat (`State::joined`). Both duties answered.

Appending the mark after the jump gives éa! instead of é!.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`joined_ok`](../../ci/language_coverage/unicode.spock#L126) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`joined_bad`](../../ci/language_coverage/unicode.spock#L131) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrContains

**checked**. String.contains (`State::substring`). Both duties answered.

Only the jump introduces the substring a.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`substring_ok`](../../ci/language_coverage/unicode.spock#L133) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`substring_bad`](../../ci/language_coverage/unicode.spock#L138) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrEndsWith

**checked**. String.ends_with (`State::suffix`). Both duties answered.

The empty string lacks the suffix and é has it. At 2 the last scalar is a.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`suffix_ok`](../../ci/language_coverage/unicode.spock#L140) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`suffix_bad`](../../ci/language_coverage/unicode.spock#L145) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrFromChars

**checked**. TextOp / StrFromChars (`State::from_scalars`). Both duties answered.

The toggle constructs éa and éb. The jump constructs éé.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`from_scalars_ok`](../../ci/language_coverage/unicode.spock#L147) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`from_scalars_bad`](../../ci/language_coverage/unicode.spock#L152) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrIndex

**checked**. TextOp / StrIndex (`State::indexed`). Both duties answered.

Scalar index 1 follows a two-byte character. Index 2 gives b instead of a.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`indexed_ok`](../../ci/language_coverage/unicode.spock#L154) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`indexed_bad`](../../ci/language_coverage/unicode.spock#L159) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrLen

**checked**. String.len (`State::scalar_length`). Both duties answered.

The toggle yields zero or one scalar despite the two-byte é. The jump adds a second scalar.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scalar_length_ok`](../../ci/language_coverage/unicode.spock#L161) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scalar_length_bad`](../../ci/language_coverage/unicode.spock#L166) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrSlice

**checked**. String.slice (`State::scalar_prefix`). Both duties answered.

The prefix is empty or just é on the toggle. The jump includes a as well.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scalar_prefix_ok`](../../ci/language_coverage/unicode.spock#L168) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scalar_prefix_bad`](../../ci/language_coverage/unicode.spock#L173) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TextOp.StrStartsWith

**checked**. String.starts_with (`State::prefix`). Both duties answered.

Only 1 has the prefix on the toggle. The jump also starts with é.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`prefix_ok`](../../ci/language_coverage/unicode.spock#L175) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`prefix_bad`](../../ci/language_coverage/unicode.spock#L180) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### string.is_empty

**checked**. String.is_empty (`State::empty_word`). Both duties answered.

The empty string and é match the parity test. At 2 the string remains nonempty.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_word_ok`](../../ci/language_coverage/unicode.spock#L182) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_word_bad`](../../ci/language_coverage/unicode.spock#L187) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Pattern.Rational

**checked**. Pattern / Rational (`State::selected`). Both duties answered.

At 0, -2/2 matches -1. At 1, 1/2 skips the integer arms. The jump to 2 makes 4/2 match the rejected alternative.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`selected_ok`](../../ci/language_coverage/rational_patterns.spock#L18) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`selected_bad`](../../ci/language_coverage/rational_patterns.spock#L23) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Float

**checked**. PatternKind / Float (`State::rounded`). Both duties answered.

The first arm misses negative zero. The rounded tenth matches at 1 and 2 but accepts only 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`rounded_ok`](../../ci/language_coverage/float_arms.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`rounded_bad`](../../ci/language_coverage/float_arms.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithMode.Checked

**checked**. ArithMode / Checked (`State::checked_sum`). Both duties answered.

The checked sums 253 and 254 fit below 255. The last representable sum breaks the strict bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`checked_sum_ok`](../../ci/language_coverage/arithmetic.spock#L51) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`checked_sum_bad`](../../ci/language_coverage/arithmetic.spock#L56) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithMode.Saturating

**checked**. ArithMode / Saturating (`State::ceiling`). Both duties answered.

Adding one to 255 clamps and adding one to 254 reaches 255 exactly. The sum at 253 falls short.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`ceiling_ok`](../../ci/language_coverage/arithmetic.spock#L58) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`ceiling_bad`](../../ci/language_coverage/arithmetic.spock#L63) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithOp.Add

**checked**. ArithOp / Add (`State::signed_sum`). Both duties answered.

The sums at 127 and 126 wrap below zero. The sum at 125 fits and stays positive.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`signed_sum_ok`](../../ci/language_coverage/arithmetic.spock#L65) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`signed_sum_bad`](../../ci/language_coverage/arithmetic.spock#L70) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithOp.Sub

**checked**. ArithOp / Sub (`State::floor_byte`). Both duties answered.

Subtracting one at 0 clamps to zero and at 1 reaches zero. At 2 it leaves one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`floor_byte_ok`](../../ci/language_coverage/arithmetic.spock#L72) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`floor_byte_bad`](../../ci/language_coverage/arithmetic.spock#L77) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ArithOp.Mul

**checked**. ArithOp / Mul (`State::low_product`). Both duties answered.

Doubling 128 and 129 wraps to 0 and 2. Doubling 130 wraps to 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`low_product_ok`](../../ci/language_coverage/arithmetic.spock#L79) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`low_product_bad`](../../ci/language_coverage/arithmetic.spock#L84) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### DivRemOp.Div

**checked**. DivRemOp / Div (`State::quotient`). Both duties answered.

Division truncates -5 and -4 toward -2, while -3 gives -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`quotient_ok`](../../ci/language_coverage/arithmetic.spock#L86) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`quotient_bad`](../../ci/language_coverage/arithmetic.spock#L91) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### DivRemOp.Rem

**checked**. DivRemOp / Rem (`State::remainder`). Both duties answered.

Remainders of -2 and -1 retain the negative sign. The remainder of 0 is zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`remainder_ok`](../../ci/language_coverage/arithmetic.spock#L93) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`remainder_bad`](../../ci/language_coverage/arithmetic.spock#L98) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Neg

**checked**. BvOp / Neg (`State::opposite`). Both duties answered.

Negation gives -127 and -126 before the jump reaches -125.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`opposite_ok`](../../ci/language_coverage/arithmetic.spock#L100) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`opposite_bad`](../../ci/language_coverage/arithmetic.spock#L105) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.ToInt

**checked**. BvOp / ToInt (`State::sign_extend`). Both duties answered.

Conversion preserves -128 and -127. The converted value -126 exceeds the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`sign_extend_ok`](../../ci/language_coverage/arithmetic.spock#L107) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`sign_extend_bad`](../../ci/language_coverage/arithmetic.spock#L112) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Cast

**checked**. BvOp / Cast (`State::narrow`). Both duties answered.

The unsigned values 125 and 126 narrow below the signed maximum. The jump reaches it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`narrow_ok`](../../ci/language_coverage/arithmetic.spock#L114) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`narrow_bad`](../../ci/language_coverage/arithmetic.spock#L119) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Lt

**checked**. BvOp / Lt (`State::below_zero`). Both duties answered.

Signed comparison puts -2 and -1 below zero and excludes equality.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_zero_ok`](../../ci/language_coverage/arithmetic.spock#L121) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_zero_bad`](../../ci/language_coverage/arithmetic.spock#L126) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Le

**checked**. BvOp / Le (`State::at_most`). Both duties answered.

The unsigned comparison includes 254 and excludes 255.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`at_most_ok`](../../ci/language_coverage/arithmetic.spock#L128) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`at_most_bad`](../../ci/language_coverage/arithmetic.spock#L133) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Gt

**checked**. BvOp / Gt (`State::above_zero`). Both duties answered.

The descending values 2 and 1 are positive. The jump reaches equality.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`above_zero_ok`](../../ci/language_coverage/arithmetic.spock#L135) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`above_zero_bad`](../../ci/language_coverage/arithmetic.spock#L140) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### BvOp.Ge

**checked**. BvOp / Ge (`State::at_least`). Both duties answered.

Unsigned order includes 129 and 128 and excludes 127.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`at_least_ok`](../../ci/language_coverage/arithmetic.spock#L142) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`at_least_bad`](../../ci/language_coverage/arithmetic.spock#L147) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### IntWidth.W8

**checked**. IntWidth / W8 (`State::byte_limit`). Both duties answered.

At eight bits 0 and 1 wrap to 254 and 255 on subtracting two. The jump yields 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`byte_limit_ok`](../../ci/language_coverage/widths.spock#L29) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`byte_limit_bad`](../../ci/language_coverage/widths.spock#L34) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### IntWidth.W16

**checked**. IntWidth / W16 (`State::short_limit`). Both duties answered.

Sixteen bits discard the carry when doubling 32768 and 32769. The jump leaves 4.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`short_limit_ok`](../../ci/language_coverage/widths.spock#L36) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`short_limit_bad`](../../ci/language_coverage/widths.spock#L41) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### IntWidth.W32

**checked**. IntWidth / W32 (`State::word_limit`). Both duties answered.

The first two sums reach the signed 32-bit maximum by clamping and exactly. The third is one short.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`word_limit_ok`](../../ci/language_coverage/widths.spock#L43) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`word_limit_bad`](../../ci/language_coverage/widths.spock#L48) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### IntWidth.W64

**checked**. IntWidth / W64 (`State::wide_limit`). Both duties answered.

The full unsigned products exceed signed 128-bit range. Their low 64 bits are 1, 4 and 9.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`wide_limit_ok`](../../ci/language_coverage/widths.spock#L50) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`wide_limit_bad`](../../ci/language_coverage/widths.spock#L55) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Signedness.Signed

**checked**. Signedness / Signed (`State::signed_floor`). Both duties answered.

The signed floor is -128 for the first two differences. The third is -127.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`signed_floor_ok`](../../ci/language_coverage/widths.spock#L57) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`signed_floor_bad`](../../ci/language_coverage/widths.spock#L62) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Signedness.Unsigned

**checked**. Signedness / Unsigned (`State::unsigned_high`). Both duties answered.

Logical right shift takes 128 and 129 to 64. The jump reaches 130 and gives 65.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`unsigned_high_ok`](../../ci/language_coverage/widths.spock#L64) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`unsigned_high_bad`](../../ci/language_coverage/widths.spock#L69) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### option-qualified-some

**checked**. option qualified some (`State::qualified_value`). Both duties answered.

The qualified constructor carries 0 and 1 unchanged. At 2 its payload differs from the parity.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`qualified_value_ok`](../../ci/language_coverage/variants.spock#L40) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`qualified_value_bad`](../../ci/language_coverage/variants.spock#L45) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.option.is_none

**checked**. option.is_none (`State::missing_value`). Both duties answered.

Only 1 is absent. The jump returns a value at the nonzero input 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`missing_value_ok`](../../ci/language_coverage/variants.spock#L47) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`missing_value_bad`](../../ci/language_coverage/variants.spock#L52) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.option.unwrap_or

**checked**. option.unwrap_or (`State::default_value`). Both duties answered.

The toggle returns 0 or the computed default 5. The jump returns 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`default_value_ok`](../../ci/language_coverage/variants.spock#L54) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`default_value_bad`](../../ci/language_coverage/variants.spock#L59) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.option.map

**checked**. option.map (`State::mapped_value`). Both duties answered.

Mapping adds 4 at 0 and preserves absence at 1. At 2 the payload becomes 6.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`mapped_value_ok`](../../ci/language_coverage/variants.spock#L61) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`mapped_value_bad`](../../ci/language_coverage/variants.spock#L66) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.option.filter

**checked**. option.filter (`State::filtered_value`). Both duties answered.

The filter drops 1 and keeps 0. At 2 it keeps 2 while the expected payload is 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`filtered_value_ok`](../../ci/language_coverage/variants.spock#L68) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`filtered_value_bad`](../../ci/language_coverage/variants.spock#L73) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.option.and_then

**checked**. option.and_then (`State::chained_value`). Both duties answered.

At 0 the callback returns None. At 1 the receiver is absent. At 2 the callback returns 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`chained_value_ok`](../../ci/language_coverage/variants.spock#L75) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`chained_value_bad`](../../ci/language_coverage/variants.spock#L80) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.result.is_ok

**checked**. result.is_ok (`State::successful`). Both duties answered.

The toggle succeeds only at 0. The jump also succeeds at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`successful_ok`](../../ci/language_coverage/variants.spock#L82) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`successful_bad`](../../ci/language_coverage/variants.spock#L87) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.result.is_err

**checked**. result.is_err (`State::failed`). Both duties answered.

The toggle fails at 1. The jump succeeds at the nonzero input 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`failed_ok`](../../ci/language_coverage/variants.spock#L89) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`failed_bad`](../../ci/language_coverage/variants.spock#L94) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.result.unwrap_or

**checked**. result.unwrap_or (`State::fallback`). Both duties answered.

Success returns 0 and the error selects 5. The jump returns 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fallback_ok`](../../ci/language_coverage/variants.spock#L96) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`fallback_bad`](../../ci/language_coverage/variants.spock#L101) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.result.map

**checked**. result.map (`State::mapped_success`). Both duties answered.

Mapping adds 4 on success and preserves the error at 1. The jump produces Ok(6).

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`mapped_success_ok`](../../ci/language_coverage/variants.spock#L103) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`mapped_success_bad`](../../ci/language_coverage/variants.spock#L108) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.result.map_err

**checked**. result.map_err (`State::mapped_error`). Both duties answered.

Mapping preserves success at 0 and converts error 1 to 5. Error 2 becomes 6.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`mapped_error_ok`](../../ci/language_coverage/variants.spock#L110) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`mapped_error_bad`](../../ci/language_coverage/variants.spock#L115) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.result.and_then

**checked**. result.and_then (`State::chained_attempt`). Both duties answered.

At 0 the callback fails with 1. At 1 the original error survives. At 2 the callback succeeds.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`chained_attempt_ok`](../../ci/language_coverage/variants.spock#L117) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`chained_attempt_bad`](../../ci/language_coverage/variants.spock#L122) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.deadlock

**checked**. deadlock (`State::within_limit`). Both duties answered.

Disabling deadlock allows the stop at 1. Stopping at 2 still breaks the invariant.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`within_limit_ok`](../../ci/language_coverage/stops.spock#L20) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`within_limit_bad`](../../ci/language_coverage/stops.spock#L26) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### setting.terminal

**checked**. terminal (`State::no_overshoot`). Both duties answered.

Both destinations are terminal and have no exit. The invariant holds at 1 and fails at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`no_overshoot_ok`](../../ci/language_coverage/stops.spock#L30) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`no_overshoot_bad`](../../ci/language_coverage/stops.spock#L36) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Abs

**checked**. Rational.abs (`State::magnitude`). Both duties answered.

The magnitude reaches one half on the toggle and one on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`magnitude_ok`](../../ci/language_coverage/fractions.spock#L34) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`magnitude_bad`](../../ci/language_coverage/fractions.spock#L39) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Add

**checked**. RationalOp / Add (`State::surcharge`). Both duties answered.

Adding one half gives one half or three halves on the toggle and five halves on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`surcharge_ok`](../../ci/language_coverage/fractions.spock#L41) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`surcharge_bad`](../../ci/language_coverage/fractions.spock#L46) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Ceil

**checked**. Rational.ceil (`State::upper_integer`). Both duties answered.

One half and one both round up to one. Three halves rounds up to two.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`upper_integer_ok`](../../ci/language_coverage/fractions.spock#L48) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`upper_integer_bad`](../../ci/language_coverage/fractions.spock#L53) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Den

**checked**. Rational.den (`State::reduced_denominator`). Both duties answered.

The first two fractions reduce to integers. Two thirds retains denominator 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reduced_denominator_ok`](../../ci/language_coverage/fractions.spock#L55) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reduced_denominator_bad`](../../ci/language_coverage/fractions.spock#L60) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Div

**checked**. RationalOp / Div (`State::shared`). Both duties answered.

Division by two yields at most one half until the jump yields one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`shared_ok`](../../ci/language_coverage/fractions.spock#L62) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`shared_bad`](../../ci/language_coverage/fractions.spock#L67) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Floor

**checked**. Rational.floor (`State::lower_integer`). Both duties answered.

Negative one half and negative one round down to negative one. Negative three halves rounds down to negative two.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`lower_integer_ok`](../../ci/language_coverage/fractions.spock#L69) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`lower_integer_bad`](../../ci/language_coverage/fractions.spock#L74) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.FromInt

**checked**. RationalOp / FromInt (`State::from_integer`). Both duties answered.

The converted integers 0 and 1 are below three halves. The integer 2 exceeds it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`from_integer_ok`](../../ci/language_coverage/fractions.spock#L76) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`from_integer_bad`](../../ci/language_coverage/fractions.spock#L81) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Ge

**checked**. RationalOp / Ge (`State::minimum_balance`). Both duties answered.

One meets the bound at 0 and at equality. It falls short at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`minimum_balance_ok`](../../ci/language_coverage/fractions.spock#L83) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`minimum_balance_bad`](../../ci/language_coverage/fractions.spock#L88) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Gt

**checked**. RationalOp / Gt (`State::above_cost`). Both duties answered.

Three halves exceeds 0 and 1 but falls below 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`above_cost_ok`](../../ci/language_coverage/fractions.spock#L90) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`above_cost_bad`](../../ci/language_coverage/fractions.spock#L95) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.IsInt

**checked**. Rational.is_int (`State::whole_share`). Both duties answered.

Two and one are integers. Two thirds is fractional.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`whole_share_ok`](../../ci/language_coverage/fractions.spock#L97) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`whole_share_bad`](../../ci/language_coverage/fractions.spock#L102) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Le

**checked**. RationalOp / Le (`State::maximum_cost`). Both duties answered.

The toggle stays at or below one, including equality. The jump exceeds one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`maximum_cost_ok`](../../ci/language_coverage/fractions.spock#L104) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`maximum_cost_bad`](../../ci/language_coverage/fractions.spock#L109) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Lt

**checked**. RationalOp / Lt (`State::below_limit`). Both duties answered.

Zero and one are below three halves. Two exceeds three halves.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_limit_ok`](../../ci/language_coverage/fractions.spock#L111) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_limit_bad`](../../ci/language_coverage/fractions.spock#L116) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Neg

**checked**. RationalOp / Neg (`State::opposite`). Both duties answered.

Negation gives zero or negative one half until the jump gives negative one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`opposite_ok`](../../ci/language_coverage/fractions.spock#L118) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`opposite_bad`](../../ci/language_coverage/fractions.spock#L123) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.New

**checked**. RationalOp / New (`State::fraction`). Both duties answered.

The constructed fraction is zero or one half until two halves make one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fraction_ok`](../../ci/language_coverage/fractions.spock#L125) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`fraction_bad`](../../ci/language_coverage/fractions.spock#L130) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Num

**checked**. Rational.num (`State::reduced_numerator`). Both duties answered.

The reduced numerators are 0 and 1 on the toggle. Four sixths reduces to two thirds.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reduced_numerator_ok`](../../ci/language_coverage/fractions.spock#L132) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reduced_numerator_bad`](../../ci/language_coverage/fractions.spock#L137) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Round

**checked**. Rational.round (`State::nearest`). Both duties answered.

The negative half tie rounds to negative one. Negative three halves rounds to negative two.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`nearest_ok`](../../ci/language_coverage/fractions.spock#L139) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`nearest_bad`](../../ci/language_coverage/fractions.spock#L144) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Sub

**checked**. RationalOp / Sub (`State::debit`). Both duties answered.

The balance stays at least one half until a debit of 2 leaves negative one half.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`debit_ok`](../../ci/language_coverage/fractions.spock#L146) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`debit_bad`](../../ci/language_coverage/fractions.spock#L151) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### RationalOp.Trunc

**checked**. Rational.trunc (`State::toward_zero`). Both duties answered.

Negative one half truncates to zero. The jump produces negative one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`toward_zero_ok`](../../ci/language_coverage/fractions.spock#L153) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`toward_zero_bad`](../../ci/language_coverage/fractions.spock#L158) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### int.to_nat

**checked**. Int.to_nat (`State::natural_value`). Both duties answered.

Converting the integer preserves both toggle values and the failing 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`natural_value_ok`](../../ci/language_coverage/fractions.spock#L160) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`natural_value_bad`](../../ci/language_coverage/fractions.spock#L165) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### int.to_rational

**checked**. Int.to_rational (`State::integer_rate`). Both duties answered.

Converting the integer to a rational preserves the bound until the jump to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`integer_rate_ok`](../../ci/language_coverage/fractions.spock#L167) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`integer_rate_bad`](../../ci/language_coverage/fractions.spock#L172) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### nat.to_rational

**checked**. Nat.to_rational (`State::natural_rate`). Both duties answered.

The natural amount converts to zero or one on the toggle and two on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`natural_rate_ok`](../../ci/language_coverage/fractions.spock#L174) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`natural_rate_bad`](../../ci/language_coverage/fractions.spock#L179) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### range.to_nat

**checked**. Range.to_nat (`State::bounded_natural`). Both duties answered.

The bounded local converts to a natural. Only its upper endpoint 2 breaks the bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`bounded_natural_ok`](../../ci/language_coverage/bounded_values.spock#L18) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`bounded_natural_bad`](../../ci/language_coverage/bounded_values.spock#L23) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### range.to_rational

**checked**. Range.to_rational (`State::bounded_rate`). Both duties answered.

The bounded local converts to a rational. Only its upper endpoint 2 exceeds one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`bounded_rate_ok`](../../ci/language_coverage/bounded_values.spock#L25) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`bounded_rate_bad`](../../ci/language_coverage/bounded_values.spock#L30) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Bool

**checked**. Type / Bool (`State::boolean`). Both duties answered.

Only 1 is odd. At 2 the positive and odd flags differ.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`boolean_ok`](../../ci/language_coverage/scalars.spock#L50) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`boolean_bad`](../../ci/language_coverage/scalars.spock#L55) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Int

**checked**. Type / Int (`State::signed_delta`). Both duties answered.

The signed difference from 1 moves from negative to zero or to positive.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`signed_delta_ok`](../../ci/language_coverage/scalars.spock#L57) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`signed_delta_bad`](../../ci/language_coverage/scalars.spock#L62) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Nat

**checked**. Type / Nat (`State::natural`). Both duties answered.

Doubling the natural stock yields 0 or 2 on the toggle and 4 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`natural_ok`](../../ci/language_coverage/scalars.spock#L64) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`natural_bad`](../../ci/language_coverage/scalars.spock#L69) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.BitVec

**checked**. Type / BitVec (`State::byte_order`). Both duties answered.

The unsigned byte reaches 127 on the toggle and crosses the high bit on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`byte_order_ok`](../../ci/language_coverage/scalars.spock#L71) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`byte_order_bad`](../../ci/language_coverage/scalars.spock#L76) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Float

**checked**. Type / Float (`State::rounded`). Both duties answered.

At 2^24 adding 1 rounds back to the even f32 value. Adding 2 reaches its successor.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`rounded_ok`](../../ci/language_coverage/scalars.spock#L78) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`rounded_bad`](../../ci/language_coverage/scalars.spock#L83) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Rational

**checked**. Type / Rational (`State::thirds`). Both duties answered.

One third is below one half. Two thirds exceed it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`thirds_ok`](../../ci/language_coverage/scalars.spock#L85) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`thirds_bad`](../../ci/language_coverage/scalars.spock#L90) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Char

**checked**. Type / Char (`State::letter`). Both duties answered.

The two accepted characters spell OK. The jump produces X.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`letter_ok`](../../ci/language_coverage/scalars.spock#L92) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`letter_bad`](../../ci/language_coverage/scalars.spock#L97) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.String

**checked**. Type / String (`State::header`). Both duties answered.

The first character of OK and ON is O. The jump reverses ON.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`header_ok`](../../ci/language_coverage/scalars.spock#L99) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`header_bad`](../../ci/language_coverage/scalars.spock#L104) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Seq

**checked**. Type / Seq (`State::first`). Both duties answered.

The first element falls from 1 to 0 or to -1. The second stays nonnegative.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`first_ok`](../../ci/language_coverage/containers.spock#L34) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`first_bad`](../../ci/language_coverage/containers.spock#L39) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Set

**checked**. Type / Set (`State::members`). Both duties answered.

The toggle duplicates one member. The jump introduces a third.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`members_ok`](../../ci/language_coverage/containers.spock#L41) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`members_bad`](../../ci/language_coverage/containers.spock#L46) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Map

**checked**. Type / Map (`State::lookup`). Both duties answered.

The false key holds the moving score. Only at 2 does it exceed the true key.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`lookup_ok`](../../ci/language_coverage/containers.spock#L48) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`lookup_bad`](../../ci/language_coverage/containers.spock#L53) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Option

**checked**. Option (`State::optional`). Both duties answered.

None and Some(1) pass. The jump exposes the payload of Some(2).

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`optional_ok`](../../ci/language_coverage/containers.spock#L55) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`optional_bad`](../../ci/language_coverage/containers.spock#L60) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Result

**checked**. Result (`State::response`). Both duties answered.

The toggle returns a retryable error after success. The jump returns a permanent error.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`response_ok`](../../ci/language_coverage/containers.spock#L62) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`response_bad`](../../ci/language_coverage/containers.spock#L67) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Payload.None

**checked**. Payload / None (`State::empty_payload`). Both duties answered.

Idle and Busy pass. The jump reaches the distinct nullary constructor Failed.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_payload_ok`](../../ci/language_coverage/type_payloads.spock#L33) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_payload_bad`](../../ci/language_coverage/type_payloads.spock#L38) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Payload.Named

**checked**. Payload / Named (`State::named_payload`). Both duties answered.

Reading and limit are supplied in reverse declaration order. Only the jump exceeds the limit.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`named_payload_ok`](../../ci/language_coverage/type_payloads.spock#L40) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`named_payload_bad`](../../ci/language_coverage/type_payloads.spock#L45) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Payload.Positional

**checked**. Payload / Positional (`State::positional_payload`). Both duties answered.

The first payload slot starts below the second. A jump puts it above.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`positional_payload_ok`](../../ci/language_coverage/type_payloads.spock#L47) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`positional_payload_bad`](../../ci/language_coverage/type_payloads.spock#L52) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeDef.Variant

**checked**. TypeDef / Variant (`State::distinct`). Both duties answered.

The accepted variant values differ in tag. The jump preserves the second tag but changes its payload.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`distinct_ok`](../../ci/language_coverage/type_payloads.spock#L54) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`distinct_bad`](../../ci/language_coverage/type_payloads.spock#L59) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Type.Range

**checked**. Type / Range (`State::inclusive`). Both duties answered.

An inclusive range contains its upper endpoint 1 and excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`inclusive_ok`](../../ci/language_coverage/domains.spock#L27) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`inclusive_bad`](../../ci/language_coverage/domains.spock#L32) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeExprKind.Range

**checked**. TypeExprKind / Range (`State::exclusive`). Both duties answered.

The exclusive upper bound is a named constant. The jump lands exactly on it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`exclusive_ok`](../../ci/language_coverage/domains.spock#L34) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`exclusive_bad`](../../ci/language_coverage/domains.spock#L39) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### TypeExprKind.Tuple

**checked**. TypeExprKind / Tuple (`State::mixed`). Both duties answered.

Destructuring the mixed pair gives an empty flag at 0 and a size of 1 or 2 otherwise.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`mixed_ok`](../../ci/language_coverage/domains.spock#L41) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`mixed_bad`](../../ci/language_coverage/domains.spock#L46) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Bool

**checked**. ExprKind / Bool (`State::truth`). Both duties answered.

The jump selects the false literal. Both toggle states select true.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`truth_ok`](../../ci/language_coverage/expressions.spock#L28) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`truth_bad`](../../ci/language_coverage/expressions.spock#L33) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Block

**checked**. ExprKind / Block (`State::scoped`). Both duties answered.

The nested block yields 2 and 4 on the toggle and 6 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`scoped_ok`](../../ci/language_coverage/expressions.spock#L35) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`scoped_bad`](../../ci/language_coverage/expressions.spock#L40) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Call

**checked**. ExprKind / Call (`State::called`). Both duties answered.

The function returns 1 and 0 on the toggle and -1 at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`called_ok`](../../ci/language_coverage/expressions.spock#L42) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`called_bad`](../../ci/language_coverage/expressions.spock#L47) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Const

**checked**. ExprKind / Const (`State::constant`). Both duties answered.

Only 2 reaches the excluded constant limit.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`constant_ok`](../../ci/language_coverage/expressions.spock#L49) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`constant_bad`](../../ci/language_coverage/expressions.spock#L54) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Local

**checked**. ExprKind / Local (`State::local_value`). Both duties answered.

The second local reads the first and reaches 4 only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`local_value_ok`](../../ci/language_coverage/expressions.spock#L56) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`local_value_bad`](../../ci/language_coverage/expressions.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Path

**checked**. ExprKind / Path (`State::qualified`). Both duties answered.

The qualified paths name distinct levels until the jump selects High.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`qualified_ok`](../../ci/language_coverage/expressions.spock#L63) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`qualified_bad`](../../ci/language_coverage/expressions.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Method

**checked**. ExprKind / Method (`State::method_call`). Both duties answered.

The receiver method returns a negative balance only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`method_call_ok`](../../ci/language_coverage/expressions.spock#L70) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`method_call_bad`](../../ci/language_coverage/expressions.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Enabled

**checked**. ExprKind / Enabled (`State::available`). Both duties answered.

The guard enables advance at 0 and 1 and disables it at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`available_ok`](../../ci/language_coverage/expressions.spock#L77) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`available_bad`](../../ci/language_coverage/expressions.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Char

**checked**. ExprKind / Char (`State::character`). Both duties answered.

Only the jump selects the uppercase character.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`character_ok`](../../ci/language_coverage/expressions.spock#L84) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`character_bad`](../../ci/language_coverage/expressions.spock#L89) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Str

**checked**. ExprKind / Str (`State::string_value`). Both duties answered.

Only the jump drops the accent.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`string_value_ok`](../../ci/language_coverage/expressions.spock#L91) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`string_value_bad`](../../ci/language_coverage/expressions.spock#L96) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Ctor

**checked**. ExprKind / Ctor (`State::constructed`). Both duties answered.

The constructor payload is 2 only after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`constructed_ok`](../../ci/language_coverage/patterns.spock#L37) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`constructed_bad`](../../ci/language_coverage/patterns.spock#L42) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Match

**checked**. ExprKind / Match (`State::branched`). Both duties answered.

A literal and a guarded arm accept the toggle. The jump falls through.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`branched_ok`](../../ci/language_coverage/patterns.spock#L44) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`branched_bad`](../../ci/language_coverage/patterns.spock#L49) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Pattern.Bind

**checked**. Pattern / Bind (`State::bound`). Both duties answered.

The arm binds the input and rejects 2 through the bound value.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`bound_ok`](../../ci/language_coverage/patterns.spock#L51) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`bound_bad`](../../ci/language_coverage/patterns.spock#L56) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Pattern.Ctor

**checked**. Pattern / Ctor (`State::variant`). Both duties answered.

Only the jump matches the empty constructor.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`variant_ok`](../../ci/language_coverage/patterns.spock#L58) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`variant_bad`](../../ci/language_coverage/patterns.spock#L63) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Pattern.Struct

**checked**. Pattern / Struct (`State::destructured`). Both duties answered.

The renamed field binding reads 2 only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`destructured_ok`](../../ci/language_coverage/patterns.spock#L65) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`destructured_bad`](../../ci/language_coverage/patterns.spock#L70) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Bool

**checked**. PatternKind / Bool (`State::boolean_arm`). Both duties answered.

Only the jump matches the true arm.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`boolean_arm_ok`](../../ci/language_coverage/patterns.spock#L72) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`boolean_arm_bad`](../../ci/language_coverage/patterns.spock#L77) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Named

**checked**. PatternKind / Named (`State::named`). Both duties answered.

The named fields appear in reverse order. Only at 2 does the value exceed the key.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`named_ok`](../../ci/language_coverage/patterns.spock#L79) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`named_bad`](../../ci/language_coverage/patterns.spock#L84) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Or

**checked**. PatternKind / Or (`State::alternative`). Both duties answered.

Each alternative is needed for one toggle state. Neither admits 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`alternative_ok`](../../ci/language_coverage/patterns.spock#L86) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`alternative_bad`](../../ci/language_coverage/patterns.spock#L91) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Path

**checked**. PatternKind / Path (`State::path_arm`). Both duties answered.

Only the jump selects the qualified High arm.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`path_arm_ok`](../../ci/language_coverage/patterns.spock#L93) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`path_arm_bad`](../../ci/language_coverage/patterns.spock#L98) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Positional

**checked**. PatternKind / Positional (`State::positional`). Both duties answered.

The positional payload exceeds 1 only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`positional_ok`](../../ci/language_coverage/patterns.spock#L100) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`positional_bad`](../../ci/language_coverage/patterns.spock#L105) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Tuple

**checked**. PatternKind / Tuple (`State::unpacked`). Both duties answered.

The second component exceeds the first only on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`unpacked_ok`](../../ci/language_coverage/patterns.spock#L107) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`unpacked_bad`](../../ci/language_coverage/patterns.spock#L112) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### PatternKind.Wild

**checked**. PatternKind / Wild (`State::fallback`). Both duties answered.

The wildcard catches 2 after the two explicit arms miss.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fallback_ok`](../../ci/language_coverage/patterns.spock#L114) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`fallback_bad`](../../ci/language_coverage/patterns.spock#L119) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Closure

**checked**. ExprKind / Closure (`State::captured`). Both duties answered.

The closure captures the state. At 2 neither element passes the filter.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`captured_ok`](../../ci/language_coverage/captured_closure.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`captured_bad`](../../ci/language_coverage/captured_closure.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Try

**checked**. ExprKind / Try (`State::propagated`). Both duties answered.

The two toggle values propagate as Some. At 2 the early return propagates None.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`propagated_ok`](../../ci/language_coverage/propagation.spock#L13) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`propagated_bad`](../../ci/language_coverage/propagation.spock#L18) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### primitive-impl

**checked**. primitive impl (`State::below`). Both duties answered.

An inherent Int method accepts 0 and 1 and rejects 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_ok`](../../ci/language_coverage/primitive.spock#L17) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_bad`](../../ci/language_coverage/primitive.spock#L22) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### derived-field

**checked**. derived field (`State::affordable`). Both duties answered.

The derived total adds one to the base. A base of 2 costs 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`affordable_ok`](../../ci/language_coverage/derived.spock#L16) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`affordable_bad`](../../ci/language_coverage/derived.spock#L21) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FnKind.Fn

**checked**. FnKind / Fn (`State::admitted`). Both duties answered.

The free function rejects the jumping state at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`admitted_ok`](../../ci/language_coverage/free_fn.spock#L15) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`admitted_bad`](../../ci/language_coverage/free_fn.spock#L20) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### SelfMode.Borrow

**checked**. SelfMode / Borrow (`State::borrowed`). Both duties answered.

The borrowed receiver holds 0 or 1 on the toggle and 2 on the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`borrowed_ok`](../../ci/language_coverage/borrow.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`borrowed_bad`](../../ci/language_coverage/borrow.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### SelfMode.Move

**checked**. SelfMode / Move (`State::consumed`). Both duties answered.

The method consumes the reading and returns 2 only after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`consumed_ok`](../../ci/language_coverage/move_receiver.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`consumed_bad`](../../ci/language_coverage/move_receiver.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FnKind.Action

**checked**. FnKind / Action (`State::bounded_move`). Both duties answered.

The free action constructs the next state from 1 minus n or 2 minus n.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`bounded_move_ok`](../../ci/language_coverage/free_advance.spock#L15) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`bounded_move_bad`](../../ci/language_coverage/free_advance.spock#L20) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Impl

**checked**. Item / Impl (`State::method`). Both duties answered.

The gauge implementation reports full only after the jump to 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`method_ok`](../../ci/language_coverage/inherent.spock#L19) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`method_bad`](../../ci/language_coverage/inherent.spock#L24) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Struct

**checked**. Item / Struct (`State::ordered`). Both duties answered.

The low field of the constructed record exceeds the high field only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`ordered_ok`](../../ci/language_coverage/record.spock#L16) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`ordered_bad`](../../ci/language_coverage/record.spock#L21) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Type

**checked**. Item / Type (`State::valid_tag`). Both duties answered.

Both declared variants occur on the toggle. The jump carries 2 instead of 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`valid_tag_ok`](../../ci/language_coverage/type_decl.spock#L16) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`valid_tag_bad`](../../ci/language_coverage/type_decl.spock#L21) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Model

**checked**. Item / Model (`State::inherited`). Both duties answered.

Each model inherits initialization and its invariant. Only the jump overrides the transition to reach 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`inherited_ok`](../../ci/language_coverage/model_base.spock#L18) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`inherited_bad`](../../ci/language_coverage/model_base.spock#L19) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### recursive-variant

**checked**. recursive variant (`State::single`). Both duties answered.

The head of the one-link chain exceeds 1 after the jump.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`single_ok`](../../ci/language_coverage/recursive.spock#L16) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`single_bad`](../../ci/language_coverage/recursive.spock#L21) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Abs

**checked**. FloatOp / Abs (`State::float_magnitude`). Both duties answered.

Both -1 and 1 have magnitude one. The jump gives magnitude three.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_magnitude_ok`](../../ci/language_coverage/float_math.spock#L60) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_magnitude_bad`](../../ci/language_coverage/float_math.spock#L65) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Add

**checked**. FloatOp / Add (`State::half_sum`). Both duties answered.

At 2048 adding one in half precision rounds back to 2048. Adding two changes the sum.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`half_sum_ok`](../../ci/language_coverage/float_math.spock#L67) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`half_sum_bad`](../../ci/language_coverage/float_math.spock#L72) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Sub

**checked**. FloatOp / Sub (`State::float_difference`). Both duties answered.

Subtracting 0 or 1 leaves a positive difference. Subtracting 2 yields negative one half.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_difference_ok`](../../ci/language_coverage/float_math.spock#L74) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_difference_bad`](../../ci/language_coverage/float_math.spock#L79) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Mul

**checked**. FloatOp / Mul (`State::half_product`). Both duties answered.

The first two products fit, including 65504. The third overflows half precision to infinity.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`half_product_ok`](../../ci/language_coverage/float_math.spock#L81) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`half_product_bad`](../../ci/language_coverage/float_math.spock#L86) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Div

**checked**. FloatOp / Div (`State::reciprocal`). Both duties answered.

The reciprocals of 2 and 1 fit the bound. Dividing by positive zero gives positive infinity.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`reciprocal_ok`](../../ci/language_coverage/float_math.spock#L88) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`reciprocal_bad`](../../ci/language_coverage/float_math.spock#L93) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Rem

**checked**. FloatOp / Rem (`State::signed_residue`). Both duties answered.

The remainders of -5 and -4 are negative. At -3 the remainder is negative zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`signed_residue_ok`](../../ci/language_coverage/float_math.spock#L95) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`signed_residue_bad`](../../ci/language_coverage/float_math.spock#L100) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Neg

**checked**. FloatOp / Neg (`State::float_negation`). Both duties answered.

Negating -1 and zero gives one and negative zero. Negating one gives -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_negation_ok`](../../ci/language_coverage/float_math.spock#L102) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_negation_bad`](../../ci/language_coverage/float_math.spock#L107) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Min

**checked**. FloatOp / Min (`State::float_minimum`). Both duties answered.

The minimum with negative zero is negative zero even on a tie with positive zero. At 2 the minimum is -1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_minimum_ok`](../../ci/language_coverage/float_math.spock#L109) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_minimum_bad`](../../ci/language_coverage/float_math.spock#L114) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Max

**checked**. FloatOp / Max (`State::float_maximum`). Both duties answered.

The maximum with positive zero wins the tie with negative zero. At 2 the maximum is one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_maximum_ok`](../../ci/language_coverage/float_math.spock#L116) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_maximum_bad`](../../ci/language_coverage/float_math.spock#L121) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Ceil

**checked**. FloatOp / Ceil (`State::float_ceiling`). Both duties answered.

Rounding upward takes negative one half and zero to zero. Positive one half becomes one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_ceiling_ok`](../../ci/language_coverage/float_math.spock#L123) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_ceiling_bad`](../../ci/language_coverage/float_math.spock#L128) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Floor

**checked**. FloatOp / Floor (`State::float_floor`). Both duties answered.

Both -1 and negative one half round down to -1. The jump reaches zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_floor_ok`](../../ci/language_coverage/float_math.spock#L130) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_floor_bad`](../../ci/language_coverage/float_math.spock#L135) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Round

**checked**. FloatOp / Round (`State::float_even`). Both duties answered.

The tie at 2.5 rounds to the even value two. The jump reaches three.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_even_ok`](../../ci/language_coverage/float_math.spock#L137) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_even_bad`](../../ci/language_coverage/float_math.spock#L142) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Trunc

**checked**. FloatOp / Trunc (`State::float_truncate`). Both duties answered.

Truncating negative one half gives negative zero. The jump yields negative one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_truncate_ok`](../../ci/language_coverage/float_math.spock#L144) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_truncate_bad`](../../ci/language_coverage/float_math.spock#L149) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Sqrt

**checked**. FloatOp / Sqrt (`State::float_root`). Both duties answered.

The roots of one and zero are finite. A negative argument produces NaN.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_root_ok`](../../ci/language_coverage/float_math.spock#L151) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_root_bad`](../../ci/language_coverage/float_math.spock#L156) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ClosureStyle.Fn

**checked**. Closure parameter syntax (fn or pipe) (`State::captures`). Both duties answered.

The fn predicate captures the limit. It keeps 0 and 1 and drops 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`captures_ok`](../../ci/language_coverage/fn_closure.spock#L14) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`captures_bad`](../../ci/language_coverage/fn_closure.spock#L19) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Eq

**checked**. FloatOp / Eq (`State::float_zero`). Both duties answered.

Negative zero and positive zero each equal zero. The jump gives one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_zero_ok`](../../ci/language_coverage/float_order.spock#L56) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_zero_bad`](../../ci/language_coverage/float_order.spock#L61) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Ne

**checked**. FloatOp / Ne (`State::float_unequal`). Both duties answered.

NaN and zero each differ from one. The jump reaches the square root of one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_unequal_ok`](../../ci/language_coverage/float_order.spock#L63) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_unequal_bad`](../../ci/language_coverage/float_order.spock#L68) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.TotalEq

**checked**. FloatOp / TotalEq (`State::same_bits`). Both duties answered.

Positive operands give positive zero. Multiplying -1 by zero produces a distinct negative zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`same_bits_ok`](../../ci/language_coverage/float_order.spock#L70) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`same_bits_bad`](../../ci/language_coverage/float_order.spock#L75) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Ge

**checked**. FloatOp / Ge (`State::float_nonnegative`). Both duties answered.

Positive zero meets the negative-zero bound by equality. Negative one falls below it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_nonnegative_ok`](../../ci/language_coverage/float_order.spock#L77) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_nonnegative_bad`](../../ci/language_coverage/float_order.spock#L82) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Gt

**checked**. FloatOp / Gt (`State::float_positive`). Both duties answered.

Two and one are positive. The jump reaches zero and fails strict comparison.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_positive_ok`](../../ci/language_coverage/float_order.spock#L84) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_positive_bad`](../../ci/language_coverage/float_order.spock#L89) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Le

**checked**. FloatOp / Le (`State::float_nonpositive`). Both duties answered.

The comparison admits -1 and zero and rejects one.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_nonpositive_ok`](../../ci/language_coverage/float_order.spock#L91) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_nonpositive_bad`](../../ci/language_coverage/float_order.spock#L96) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Lt

**checked**. FloatOp / Lt (`State::float_strict`). Both duties answered.

The toggle stays below two. Equality breaks the strict bound.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_strict_ok`](../../ci/language_coverage/float_order.spock#L98) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_strict_bad`](../../ci/language_coverage/float_order.spock#L103) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Nan

**checked**. FloatOp / Nan (`State::canonical_nan`). Both duties answered.

The square roots of -3 and -1 both match the NaN constructor. The root of one does not.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`canonical_nan_ok`](../../ci/language_coverage/float_order.spock#L105) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`canonical_nan_bad`](../../ci/language_coverage/float_order.spock#L110) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Inf

**checked**. FloatOp / Inf (`State::positive_infinity`). Both duties answered.

The first two values are finite. The jump reaches infinity.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`positive_infinity_ok`](../../ci/language_coverage/float_order.spock#L112) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`positive_infinity_bad`](../../ci/language_coverage/float_order.spock#L117) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.NegInf

**checked**. FloatOp / NegInf (`State::negative_infinity`). Both duties answered.

Negative finite quotients exceed negative infinity. At zero the quotient equals it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`negative_infinity_ok`](../../ci/language_coverage/float_order.spock#L119) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`negative_infinity_bad`](../../ci/language_coverage/float_order.spock#L124) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.IsFinite

**checked**. FloatOp / IsFinite (`State::finite_inverse`). Both duties answered.

Both nonzero denominators give finite quotients. Division by zero produces infinity.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`finite_inverse_ok`](../../ci/language_coverage/float_order.spock#L126) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`finite_inverse_bad`](../../ci/language_coverage/float_order.spock#L131) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.IsInfinite

**checked**. FloatOp / IsInfinite (`State::infinite_product`). Both duties answered.

Products of 120000 and 90000 overflow half precision. The jump gives the finite product 60000.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`infinite_product_ok`](../../ci/language_coverage/float_order.spock#L133) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`infinite_product_bad`](../../ci/language_coverage/float_order.spock#L138) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.IsNan

**checked**. FloatOp / IsNan (`State::invalid_root`). Both duties answered.

Negative inputs have NaN roots. The jump reaches zero with a defined root.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`invalid_root_ok`](../../ci/language_coverage/float_order.spock#L140) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`invalid_root_bad`](../../ci/language_coverage/float_order.spock#L145) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Item.Spec

**checked**. Item / Spec (`State::safe_spec`). Both duties answered.

Two specs share initialization. The second chooses a jump that reaches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`safe_spec_ok`](../../ci/language_coverage/spec_decl.spock#L16) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`safe_spec_bad`](../../ci/language_coverage/spec_decl.spock#L21) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatType.F8

**checked**. FloatType / F8 (`State::fp8_limit`). Both duties answered.

The values 416 and 448 are finite. At 480 the eight-bit format overflows to NaN.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`fp8_limit_ok`](../../ci/language_coverage/float_widths.spock#L39) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`fp8_limit_bad`](../../ci/language_coverage/float_widths.spock#L44) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatType.F16

**checked**. FloatType / F16 (`State::half_precision`). Both duties answered.

Half precision rounds 2049 to the even endpoint 2048. The jump reaches 2050 exactly.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`half_precision_ok`](../../ci/language_coverage/float_widths.spock#L46) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`half_precision_bad`](../../ci/language_coverage/float_widths.spock#L51) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatType.F32

**checked**. FloatType / F32 (`State::single_precision`). Both duties answered.

Single precision rounds 16777217 down to 16777216 but preserves 16777218.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`single_precision_ok`](../../ci/language_coverage/float_widths.spock#L53) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`single_precision_bad`](../../ci/language_coverage/float_widths.spock#L58) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatType.F64

**checked**. FloatType / F64 (`State::double_precision`). Both duties answered.

Double precision rounds the first integer above 2^53 down. The next integer remains distinct.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`double_precision_ok`](../../ci/language_coverage/float_widths.spock#L60) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`double_precision_bad`](../../ci/language_coverage/float_widths.spock#L65) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.Cast

**checked**. FloatOp / Cast (`State::narrow_float`). Both duties answered.

Narrowing 17 rounds to 16. Widening preserves that result and the distinct 18.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`narrow_float_ok`](../../ci/language_coverage/float_widths.spock#L67) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`narrow_float_bad`](../../ci/language_coverage/float_widths.spock#L72) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.FromBits

**checked**. FloatOp / FromBits (`State::decode_half`). Both duties answered.

Half-precision patterns 31746 and 31745 canonicalize to NaN. The jump clears the fraction and produces infinity.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`decode_half_ok`](../../ci/language_coverage/float_widths.spock#L74) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`decode_half_bad`](../../ci/language_coverage/float_widths.spock#L79) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.ToBits

**checked**. FloatOp / ToBits (`State::zero_sign`). Both duties answered.

Multiplying -3 and -1 by zero sets the sign bit. At 2 the product is positive zero with all bits clear.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`zero_sign_ok`](../../ci/language_coverage/float_widths.spock#L81) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`zero_sign_bad`](../../ci/language_coverage/float_widths.spock#L86) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.FromInt

**checked**. FloatOp / FromInt (`State::direct_rounding`). Both duties answered.

One step below and at the midpoint above 2^54 round down. The next integer rounds up directly, but would double-round down via f64.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`direct_rounding_ok`](../../ci/language_coverage/float_widths.spock#L88) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`direct_rounding_bad`](../../ci/language_coverage/float_widths.spock#L93) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### FloatOp.ToInt

**checked**. FloatOp / ToInt (`State::truncate_float`). Both duties answered.

Conversion truncates zero and negative one half to zero. Negative one stays negative.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`truncate_float_ok`](../../ci/language_coverage/float_widths.spock#L95) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`truncate_float_bad`](../../ci/language_coverage/float_widths.spock#L100) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### fairness.weak

**checked**. fairness.weak (`State::visits`). Both duties answered.

Weak fairness for enter forces a visit to 1. Fairness for bypass allows the cycle between 0 and 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`visits_ok`](../../ci/language_coverage/weak_visits.spock#L16) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`visits_bad`](../../ci/language_coverage/weak_visits.spock#L22) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### Temporal.Eventually

**checked**. Temporal / Eventually (`State::arrives`). Both duties answered.

The toggle reaches 1 after one change. The jump cycle never reaches 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`arrives_ok`](../../ci/language_coverage/linear.spock#L35) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`arrives_bad`](../../ci/language_coverage/linear.spock#L36) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.LeadsTo

**checked**. Temporal / LeadsTo (`State::responds`). Both duties answered.

Each visit to 0 triggers a response at 1. The jump cycle repeats the trigger without a response.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`responds_ok`](../../ci/language_coverage/linear.spock#L37) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`responds_bad`](../../ci/language_coverage/linear.spock#L38) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.All

**checked**. Temporal / All (`State::exchanges`). Both duties answered.

Both directions 0 to 1 and 1 to 0 must respond. On the jump cycle the instance for 0 fails.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`exchanges_ok`](../../ci/language_coverage/linear.spock#L39) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`exchanges_bad`](../../ci/language_coverage/linear.spock#L40) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### Temporal.Always

**checked**. Temporal / Always (`State::returns`). Both duties answered.

Every suffix of the toggle reaches 1. The jump cycle has no such suffix.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`returns_ok`](../../ci/language_coverage/linear.spock#L41) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`returns_bad`](../../ci/language_coverage/linear.spock#L42) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.Implies

**checked**. Temporal / Implies (`State::conditional`). Both duties answered.

The toggle never triggers the obligation. The jump to 2 triggers it without ever reaching 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`conditional_ok`](../../ci/language_coverage/linear.spock#L43) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`conditional_bad`](../../ci/language_coverage/linear.spock#L44) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.And

**checked**. Temporal / And (`State::both`). Both duties answered.

Both cycles start at 0. Only the toggle also reaches 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`both_ok`](../../ci/language_coverage/linear.spock#L45) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`both_bad`](../../ci/language_coverage/linear.spock#L46) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.Not

**checked**. Temporal / Not (`State::avoids`). Both duties answered.

The toggle avoids 2 forever. The first jump reaches 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`avoids_ok`](../../ci/language_coverage/linear.spock#L47) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`avoids_bad`](../../ci/language_coverage/linear.spock#L48) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.Or

**checked**. Temporal / Or (`State::either`). Both duties answered.

The toggle satisfies the right alternative alone. The jump cycle satisfies neither.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`either_ok`](../../ci/language_coverage/linear.spock#L49) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`either_bad`](../../ci/language_coverage/linear.spock#L50) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### Temporal.Any

**checked**. Temporal / Any (`State::odd`). Both duties answered.

The toggle supplies the witness 0 by reaching 1. The jump cycle visits neither 1 nor 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`odd_ok`](../../ci/language_coverage/linear.spock#L51) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`odd_bad`](../../ci/language_coverage/linear.spock#L52) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### Temporal.State

**checked**. Temporal / State (`State::starts`). Both duties answered.

The initial state must be 0. Starting at 1 fails even though the next state is 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`starts_ok`](../../ci/language_coverage/linear.spock#L53) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`starts_bad`](../../ci/language_coverage/linear.spock#L54) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### PastFormula.Once

**checked**. PastFormula / Once (`State::seen_before`). Both duties answered.

At 2 the path through 1 remembers readiness. The path through 3 has never been ready.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`seen_before_ok`](../../ci/language_coverage/history_pairs.spock#L33) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`seen_before_bad`](../../ci/language_coverage/history_pairs.spock#L34) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.Historically

**checked**. PastFormula / Historically (`State::clean_prefix`). Both duties answered.

State 2 is safe on both paths. Only the path through 3 has an earlier unsafe state.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`clean_prefix_ok`](../../ci/language_coverage/history_pairs.spock#L35) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`clean_prefix_bad`](../../ci/language_coverage/history_pairs.spock#L36) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.Since

**checked**. PastFormula / Since (`State::unbroken`). Both duties answered.

From 0 through 1 to 2 every later state is safe. Passing through 3 interrupts the interval.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`unbroken_ok`](../../ci/language_coverage/history_pairs.spock#L37) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`unbroken_bad`](../../ci/language_coverage/history_pairs.spock#L38) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.PrevDistinct

**checked**. PastFormula / PrevDistinct (`State::last_change`). Both duties answered.

After reaching 2, repeated 2s keep the last distinct state. It must be 1, not 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`last_change_ok`](../../ci/language_coverage/history_pairs.spock#L39) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`last_change_bad`](../../ci/language_coverage/history_pairs.spock#L40) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.Previously

**checked**. PastFormula / Previously (`State::preceded`). Both duties answered.

The first 2 follows a safe 1 or an unsafe 3. Later stutters at 2 follow a safe 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`preceded_ok`](../../ci/language_coverage/history_pairs.spock#L41) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`preceded_bad`](../../ci/language_coverage/history_pairs.spock#L42) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.WeakPreviously

**checked**. PastFormula / WeakPreviously (`State::initial_or_safe`). Both duties answered.

Weak previous holds initially because there is no predecessor. On the normal path every predecessor is safe. On the bypass path 0 → 3 → 3, the stutter gives the second 3 an unsafe predecessor.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`initial_or_safe_ok`](../../ci/language_coverage/history_pairs.spock#L43) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`initial_or_safe_bad`](../../ci/language_coverage/history_pairs.spock#L44) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.Implies

**checked**. PastFormula / Implies (`State::after_start`). Both duties answered.

The implication holds while no 3 has occurred. Reaching 3 triggers it outside the initial state.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`after_start_ok`](../../ci/language_coverage/history_pairs.spock#L45) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`after_start_bad`](../../ci/language_coverage/history_pairs.spock#L46) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.Not

**checked**. PastFormula / Not (`State::excluded`). Both duties answered.

The path through 1 never sees 3. On the other path the negated history becomes false at 3.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`excluded_ok`](../../ci/language_coverage/history_pairs.spock#L47) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`excluded_bad`](../../ci/language_coverage/history_pairs.spock#L48) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.And

**checked**. PastFormula / And (`State::both_seen`). Both duties answered.

Both paths remember 0 at state 2. The path through 3 lacks the second witness, 1.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`both_seen_ok`](../../ci/language_coverage/history_pairs.spock#L49) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`both_seen_bad`](../../ci/language_coverage/history_pairs.spock#L50) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.Or

**checked**. PastFormula / Or (`State::alternative`). Both duties answered.

The path through 1 has seen readiness. At 2 after 3 neither alternative holds.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`alternative_ok`](../../ci/language_coverage/history_pairs.spock#L51) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`alternative_bad`](../../ci/language_coverage/history_pairs.spock#L52) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### PastFormula.State

**checked**. PastFormula / State (`State::direct`). Both duties answered.

The atom reads the current state. At 2 after 3 the history is true but the current test is false.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`direct_ok`](../../ci/language_coverage/history_pairs.spock#L53) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`direct_bad`](../../ci/language_coverage/history_pairs.spock#L54) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### within.deadline

**checked**. within.deadline (`State::on_time`). Both duties answered.

A step to 1 meets the deadline. A change to 3 consumes the allowance before readiness.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`on_time_ok`](../../ci/language_coverage/history_pairs.spock#L55) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`on_time_bad`](../../ci/language_coverage/history_pairs.spock#L56) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### bounded.leads_to

**checked**. bounded.leads_to (`State::respond_again`). Both duties answered.

The trigger is reached after startup. The route from 1 directly to 2 meets the bound. A detour through 3 is late.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`respond_again_ok`](../../ci/language_coverage/history_pairs.spock#L57) | yes / yes | ok | verified-full · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |
| [`respond_again_bad`](../../ci/language_coverage/history_pairs.spock#L58) | yes / yes | property | refuted · finite [`PastStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/PastStatementV11.lean) |

### helper.qualified

**checked**. helper.qualified (`State::via_helper`). Both duties answered.

The qualified call forwards the goal of reaching 1. Only the fair toggle can reach it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`via_helper_ok`](../../ci/language_coverage/via_helper.spock#L11) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`via_helper_bad`](../../ci/language_coverage/via_helper.spock#L17) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### predicate.closure

**checked**. predicate.closure (`State::via_closure`). Both duties answered.

The predicate reads the changing state. The toggle reaches 1 while the jump cycle skips it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`via_closure_ok`](../../ci/language_coverage/via_closure.spock#L9) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`via_closure_bad`](../../ci/language_coverage/via_closure.spock#L15) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### predicate.explicit-return

**checked**. predicate.explicit return (`State::via_result`). Both duties answered.

The predicate with a written Boolean result accepts 1 on the toggle and rejects both states of the jump cycle.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`via_result_ok`](../../ci/language_coverage/via_result.spock#L9) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`via_result_bad`](../../ci/language_coverage/via_result.spock#L15) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### property.free

**checked**. property.free (`free_goal`). Both duties answered.

The top-level property requires a visit to 1. The toggle supplies it and the jump cycle misses it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`free_goal_ok`](../../ci/language_coverage/free_goal.spock#L10) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`free_goal_bad`](../../ci/language_coverage/free_goal.spock#L16) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### property.inline

**checked**. property.inline (`eventually(State::done)`). Both duties answered.

The inline property requires a visit to 1. The toggle supplies it and the jump cycle misses it.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`inline_goal_ok`](../../ci/language_coverage/inline_goal.spock#L9) | yes / yes | ok | verified-full · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |
| [`inline_goal_bad`](../../ci/language_coverage/inline_goal.spock#L15) | yes / yes | property | refuted · finite [`TemporalStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/TemporalStatementV11.lean) |

### fairness.weak-formula

**checked**. fairness.weak formula (`State::weak_exit`). Both duties answered.

While the system stays at 0 the exit stays enabled. Only the fair model excludes waiting forever.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`weak_exit_ok`](../../ci/language_coverage/weak_exit.spock#L9) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`weak_exit_bad`](../../ci/language_coverage/weak_exit.spock#L15) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### fairness.strong-formula

**checked**. fairness.strong formula (`State::strong_exit`). Both duties answered.

The exit disables itself permanently after a change. Weak fairness suffices here, but without it the system can wait forever at 0.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`strong_exit_ok`](../../ci/language_coverage/strong_exit.spock#L9) | yes / yes | ok | verified-full · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |
| [`strong_exit_bad`](../../ci/language_coverage/strong_exit.spock#L15) | yes / yes | property | refuted · finite [`BehaviorStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/BehaviorStatementV11.lean) |

### Builtin.RangeSetExcl

**checked**. Builtin / RangeSetExcl (`State::below_end`). Both duties answered.

The excluded end is 2, so the range holds 0 and 1 only.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`below_end_ok`](../../ci/language_pairs/middle/half_open.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`below_end_bad`](../../ci/language_pairs/middle/half_open.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Slice

**checked**. Seq.slice (`State::middle`). Both duties answered.

The slice keeps the element at index one. Reducing it modulo two changes only 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`middle_ok`](../../ci/language_pairs/middle/sequence.spock#L24) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`middle_bad`](../../ci/language_pairs/middle/sequence.spock#L29) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Tail

**checked**. Seq.tail (`State::suffix`). Both duties answered.

The tail starts with the reached number. It equals its residue at 0 and 1, not at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`suffix_ok`](../../ci/language_pairs/middle/sequence.spock#L31) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`suffix_bad`](../../ci/language_pairs/middle/sequence.spock#L36) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.seq.count

**checked**. seq.count (`State::count_small`). Both duties answered.

The reached number occurs twice and counts below 2 only. At 2 the count is zero.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`count_small_ok`](../../ci/language_pairs/middle/seq_count.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`count_small_bad`](../../ci/language_pairs/middle/seq_count.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.seq.filter

**checked**. seq.filter (`State::filter_large`). Both duties answered.

The filter keeps 3 alone until the reached number is 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`filter_large_ok`](../../ci/language_pairs/middle/seq_filter.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`filter_large_bad`](../../ci/language_pairs/middle/seq_filter.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.seq.find

**checked**. seq.find (`State::find_first`). Both duties answered.

The first match is 3 on the toggle. At 2 an earlier element matches.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`find_first_ok`](../../ci/language_pairs/middle/seq_find.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`find_first_bad`](../../ci/language_pairs/middle/seq_find.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### method.seq.flat_map

**checked**. seq.flat_map (`State::repeat_each`). Both duties answered.

Each element is repeated in order. The last one equals its residue except at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`repeat_each_ok`](../../ci/language_pairs/middle/seq_flat_map.spock#L12) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`repeat_each_bad`](../../ci/language_pairs/middle/seq_flat_map.spock#L17) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### seq.is_empty

**checked**. Seq.is_empty (`State::empty_suffix`). Both duties answered.

The suffix from index 2 is empty. From 0 and 1 it is not.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`empty_suffix_ok`](../../ci/language_pairs/middle/sequence.spock#L38) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`empty_suffix_bad`](../../ci/language_pairs/middle/sequence.spock#L43) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### seq.len

**checked**. Seq.len (`State::prefix_length`). Both duties answered.

The prefix has as many elements as the reached number. The bound is 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`prefix_length_ok`](../../ci/language_pairs/middle/sequence.spock#L45) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`prefix_length_bad`](../../ci/language_pairs/middle/sequence.spock#L50) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### seq.update

**checked**. Seq.update (`State::protect_last`). Both duties answered.

Each index is in bounds. Only index 2 changes the protected element.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`protect_last_ok`](../../ci/language_pairs/middle/sequence.spock#L52) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`protect_last_bad`](../../ci/language_pairs/middle/sequence.spock#L57) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### ExprKind.Float

**checked**. ExprKind / Float (`State::safe`). Both duties answered.

The literal 1.5 lies between 1 and 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`float_literal_ok`](../../ci/language_pairs/first/float_literal.spock#L10) | yes / yes | ok | verified-full · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`float_literal_bad`](../../ci/language_pairs/first/float_literal.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Elements

**checked**. Seq.elements (`State::safe`). Both duties answered.

The set of the elements gains a third member only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`elements_ok`](../../ci/language_pairs/first/elements.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`elements_bad`](../../ci/language_pairs/first/elements.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Head

**checked**. Seq.head (`State::safe`). Both duties answered.

The head is the reached number. The second element is always 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`head_ok`](../../ci/language_pairs/first/head.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`head_bad`](../../ci/language_pairs/first/head.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Maps

**checked**. Builtin / Maps (`State::safe`). Both duties answered.

The space holds the maps with value 0 or 1. The map with value 2 is outside.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`map_space_ok`](../../ci/language_pairs/first/map_space.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`map_space_bad`](../../ci/language_pairs/first/map_space.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.Push

**checked**. Seq.push (`State::safe`). Both duties answered.

The pushed element has index one and passes the bound only at 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`push_ok`](../../ci/language_pairs/first/push.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`push_bad`](../../ci/language_pairs/first/push.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |

### Builtin.RangeSet

**checked**. Builtin / RangeSet (`State::safe`). Both duties answered.

The included end is 1. The range excludes 2.

| Source | Rust default / experimental | Ordinary | f0 |
|---|---|---|---|
| [`inclusive_ok`](../../ci/language_pairs/first/inclusive.spock#L10) | yes / yes | ok | verified-full · induction [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
| [`inclusive_bad`](../../ci/language_pairs/first/inclusive.spock#L15) | yes / yes | invariant | refuted · finite [`SourceStatementV11.Claim`](../../formal/experimental/f0/frontend/statement_v11/SourceStatementV11.lean) |
