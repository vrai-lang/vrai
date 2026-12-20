"""Regenerate SemFixtures.lean and SemAdmissionFixtures{,2,3,4}.lean from the fixture sources with
a surface_ast_dump binary.

Usage: python3 -B fixtures.py DUMP

Each source is exported from its own directory under a relative name, so the graph carries
no machine path. The Lean module quotes each graph; nothing else is derived here.
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPECS = HERE.parents[2] / "spock"
SOURCES = [
    ("guards", HERE / "fixtures", "guards.spock"),
    ("initial", HERE / "fixtures", "init.spock"),
    ("loadOrder", HERE / "fixtures", "load.spock"),
    ("predSlots", HERE / "fixtures", "preds.spock"),
    ("atoms", HERE / "fixtures", "atoms.spock"),
    ("exprs", HERE / "fixtures", "exprs.spock"),
    ("nat", HERE / "fixtures", "nat.spock"),
    ("joint", HERE / "fixtures", "joint.spock"),
    ("widen", HERE / "fixtures", "widen.spock"),
    ("computed", HERE / "fixtures", "computed.spock"),
    ("natmap", HERE / "fixtures", "natmap.spock"),
    ("negbound", HERE / "fixtures", "negbound.spock"),
    ("predbound", HERE / "fixtures", "predbound.spock"),
    ("variant", HERE / "fixtures", "variant.spock"),
    ("method", HERE / "fixtures", "method.spock"),
    ("natif", HERE / "fixtures", "natif.spock"),
    ("builtins", HERE / "fixtures", "builtins.spock"),
    ("consts", HERE / "fixtures", "consts.spock"),
    ("boundaries", HERE / "fixtures", "boundaries.spock"),
    ("plan", HERE / "fixtures", "plan.spock"),
    ("rec_twice", HERE / "fixtures", "rec_twice.spock"),
    ("rec_unknown", HERE / "fixtures", "rec_unknown.spock"),
    ("rec_missing", HERE / "fixtures", "rec_missing.spock"),
    ("rec_spread", HERE / "fixtures", "rec_spread.spock"),
    ("rec_unreached", HERE / "fixtures", "rec_unreached.spock"),
    ("rec_other", HERE / "fixtures", "rec_other.spock"),
    ("lostUpdate", SPECS, "specs/lost_update.spock"),
    ("lostUpdateGuard", HERE / "fixtures", "lost_update_guard.spock"),
    ("dupRequests", HERE / "fixtures", "dup_requests.spock"),
    ("rangeTrace", HERE / "fixtures", "range_trace.spock"),
    ("boundedKeys", HERE / "fixtures", "bounded_keys.spock"),
    ("orders", HERE / "fixtures", "orders.spock"),
    ("ordersRange", HERE / "fixtures", "orders_range.spock"),
    ("bits", HERE / "fixtures", "bits.spock"),
    ("writeRead", HERE / "fixtures", "write_read.spock"),
    ("countersPilot", HERE / "fixtures", "counters_pilot.spock"),
    ("countersConfused", HERE / "fixtures", "counters_confused.spock"),
    ("countersCrossed", HERE / "fixtures", "counters_crossed.spock"),
    ("countersDropped", HERE / "fixtures", "counters_dropped.spock"),
    ("countersTwice", HERE / "fixtures", "counters_twice.spock"),
    ("countersAliased", HERE / "fixtures", "counters_aliased.spock"),
    ("countersBranch", HERE / "fixtures", "counters_branch.spock"),
    ("countersCopy", HERE / "fixtures", "counters_copy.spock"),
    ("probeShadow", HERE / "fixtures", "probe_shadow.spock"),
    ("probeSelfaliasDup", HERE / "fixtures", "probe_selfalias_dup.spock"),
    ("probeSelfaliasTwice", HERE / "fixtures", "probe_selfalias_twice.spock"),
    ("probeActionDup", HERE / "fixtures", "probe_action_dup.spock"),
    ("probeFreshDrop", HERE / "fixtures", "probe_fresh_drop.spock"),
    ("probeKeyRebind", HERE / "fixtures", "probe_key_rebind.spock"),
    ("probeFnOp", HERE / "fixtures", "probe_fn_op.spock"),
    ("varFieldFreshInStep", HERE / "fixtures", "var_field_fresh_in_step.spock"),
    ("varFreshWholeRecord", HERE / "fixtures", "var_fresh_whole_record.spock"),
    ("varInitFreshDroppedTuple", HERE / "fixtures", "var_init_fresh_dropped_tuple.spock"),
    ("varInitFreshTuple", HERE / "fixtures", "var_init_fresh_tuple.spock"),
    ("varInitFreshTwice", HERE / "fixtures", "var_init_fresh_twice.spock"),
    ("varInstRebindTuplepat", HERE / "fixtures", "var_inst_rebind_tuplepat.spock"),
    ("varKeyAliasTwoTakes", HERE / "fixtures", "var_key_alias_two_takes.spock"),
    ("varKeyRebindInnerQuant", HERE / "fixtures", "var_key_rebind_inner_quant.spock"),
    ("varKeyTupleRebind", HERE / "fixtures", "var_key_tuple_rebind.spock"),
    ("varKeyParamRebound", HERE / "fixtures", "var_key_param_rebound.spock"),
    ("varSelfRecordLocal", HERE / "fixtures", "var_self_record_local.spock"),
    ("varHandlerLiteral", HERE / "fixtures", "var_handler_literal.spock"),
    ("varKeyPatternReuse", HERE / "fixtures", "var_key_pattern_reuse.spock"),
    ("varFnStateUnused", HERE / "fixtures", "var_fn_state_unused.spock"),
    ("varFnHandlerParam", HERE / "fixtures", "var_fn_handler_param.spock"),
    ("varNestedBlockLet", HERE / "fixtures", "var_nested_block_let.spock"),
    ("varNestedIfLet", HERE / "fixtures", "var_nested_if_let.spock"),
    ("varQuantBinder", HERE / "fixtures", "var_quant_binder.spock"),
    ("varNestedUse", HERE / "fixtures", "var_nested_use.spock"),
    ("varKeyNestedLet", HERE / "fixtures", "var_key_nested_let.spock"),
    ("varDupPattern", HERE / "fixtures", "var_dup_pattern.spock"),
    ("varMapofConstKey", HERE / "fixtures", "var_mapof_const_key.spock"),
    ("varMapofSetDomain", HERE / "fixtures", "var_mapof_set_domain.spock"),
    ("varTupleField", HERE / "fixtures", "var_tuple_field.spock"),
    ("varSeqField", HERE / "fixtures", "var_seq_field.spock"),
    ("varNestedBlockRebind", HERE / "fixtures", "var_nested_block_rebind.spock"),
    ("varNestedIf", HERE / "fixtures", "var_nested_if.spock"),
    ("varSelfBlockalias", HERE / "fixtures", "var_self_blockalias.spock"),
    ("varSelfFnarg", HERE / "fixtures", "var_self_fnarg.spock"),
    ("varSelfIfalias", HERE / "fixtures", "var_self_ifalias.spock"),
    ("varSelfTuple", HERE / "fixtures", "var_self_tuple.spock"),
    ("varSelfTupleNested", HERE / "fixtures", "var_self_tuple_nested.spock"),
    ("var3C00Control", HERE / "fixtures", "var3_c00_control.spock"),
    ("var3C01Move", HERE / "fixtures", "var3_c01_move.spock"),
    ("var3V01PairAsInst", HERE / "fixtures", "var3_v01_pair_as_inst.spock"),
    ("var3V02SelfOpDestructured", HERE / "fixtures", "var3_v02_self_op_destructured.spock"),
    ("var3V03AliasFieldDup", HERE / "fixtures", "var3_v03_alias_field_dup.spock"),
    ("var3V04AliasFieldDrop", HERE / "fixtures", "var3_v04_alias_field_drop.spock"),
    ("var3V05ComputedKey", HERE / "fixtures", "var3_v05_computed_key.spock"),
    ("var3V06FieldKey", HERE / "fixtures", "var3_v06_field_key.spock"),
    ("var3V07TwoKeysSameTable", HERE / "fixtures", "var3_v07_two_keys_same_table.spock"),
    ("var3V08NestedComp", HERE / "fixtures", "var3_v08_nested_comp.spock"),
    ("var3V09InstInActioncall", HERE / "fixtures", "var3_v09_inst_in_actioncall.spock"),
    ("var3V10AnyTailInst", HERE / "fixtures", "var3_v10_any_tail_inst.spock"),
    ("var3V11ShadowParamTuple", HERE / "fixtures", "var3_v11_shadow_param_tuple.spock"),
    ("var3V12InstInTuple", HERE / "fixtures", "var3_v12_inst_in_tuple.spock"),
    ("var3V13CopyTable", HERE / "fixtures", "var3_v13_copy_table.spock"),
    ("var3V14Swap", HERE / "fixtures", "var3_v14_swap.spock"),
    ("var3V15MoveThenUse", HERE / "fixtures", "var3_v15_move_then_use.spock"),
    ("var3V16SpreadLocal", HERE / "fixtures", "var3_v16_spread_local.spock"),
    ("var3V17RequireAfter", HERE / "fixtures", "var3_v17_require_after.spock"),
    ("var3V18UpdateComputedKey", HERE / "fixtures", "var3_v18_update_computed_key.spock"),
    ("var3V19HandlerField", HERE / "fixtures", "var3_v19_handler_field.spock"),
    ("var3V20FnAliasParam", HERE / "fixtures", "var3_v20_fn_alias_param.spock"),
    ("var3V21AliasParamAction", HERE / "fixtures", "var3_v21_alias_param_action.spock"),
    ("var3V22OneOfAfterOp", HERE / "fixtures", "var3_v22_one_of_after_op.spock"),
    ("var3V23AliasValid", HERE / "fixtures", "var3_v23_alias_valid.spock"),
    ("var3V24NewViaPathCall", HERE / "fixtures", "var3_v24_new_via_path_call.spock"),
    ("var3V25NewInUnreachableHelper", HERE / "fixtures", "var3_v25_new_in_unreachable_helper.spock"),
    ("var3V26SingleBinderInit", HERE / "fixtures", "var3_v26_single_binder_init.spock"),
    ("var4OneOfLiteralAfter", HERE / "fixtures", "var4_one_of_literal_after.spock"),
    ("var4QuantRangeAfter", HERE / "fixtures", "var4_quant_range_after.spock"),
    ("var4QuantSetAfter", HERE / "fixtures", "var4_quant_set_after.spock"),
    ("var4RefutableAfter", HERE / "fixtures", "var4_refutable_after.spock"),
    ("var4RequireBefore", HERE / "fixtures", "var4_require_before.spock"),
    ("var4RequireNested", HERE / "fixtures", "var4_require_nested.spock"),
    ("var5M01TraitPairImplSelf", HERE / "fixtures", "var5_m01_trait_pair_impl_self.spock"),
    ("var5M02TraitSelfImplPair", HERE / "fixtures", "var5_m02_trait_self_impl_pair.spock"),
    ("var5M03TraitSelfImplPairPairbind", HERE / "fixtures", "var5_m03_trait_self_impl_pair_pairbind.spock"),
    ("var5M04TraitSelfImplPairUnused", HERE / "fixtures", "var5_m04_trait_self_impl_pair_unused.spock"),
    ("var5M05TraitSelfImplPairAddUsed", HERE / "fixtures", "var5_m05_trait_self_impl_pair_add_used.spock"),
    ("var5M06ImplMissingUnusedOp", HERE / "fixtures", "var5_m06_impl_missing_unused_op.spock"),
    ("var5M07ImplParamTypeDiffers", HERE / "fixtures", "var5_m07_impl_param_type_differs.spock"),
    ("var5N11QuantRefutableBody", HERE / "fixtures", "var5_n11_quant_refutable_body.spock"),
    ("var5N31AnyValueAfter", HERE / "fixtures", "var5_n31_any_value_after.spock"),
    ("var5N32AnyRangeValueAfter", HERE / "fixtures", "var5_n32_any_range_value_after.spock"),
    ("var6ExtraImplOpCalled", HERE / "fixtures", "var6_extra_impl_op_called.spock"),
    ("var6Q00Control", HERE / "fixtures", "var6_q00_control.spock"),
    ("var6UnboundTwoOps", HERE / "fixtures", "var6_unbound_two_ops.spock"),
    ("var6UnboundBadConstructor", HERE / "fixtures", "var6_unbound_bad_constructor.spock"),
    ("var6Q01ParamTypesSwapped", HERE / "fixtures", "var6_q01_param_types_swapped.spock"),
    ("var6Q01bParamNamesSwapped", HERE / "fixtures", "var6_q01b_param_names_swapped.spock"),
    ("var6Q02ExtraImplOp", HERE / "fixtures", "var6_q02_extra_impl_op.spock"),
    ("var6Q03ImplHandlerInTuple", HERE / "fixtures", "var6_q03_impl_handler_in_tuple.spock"),
    ("var6Q03bImplHandlerRet", HERE / "fixtures", "var6_q03b_impl_handler_ret.spock"),
    ("var6Q04TwoTraitsOneHandler", HERE / "fixtures", "var6_q04_two_traits_one_handler.spock"),
    ("var6Q04bTwoTraitsDistinct", HERE / "fixtures", "var6_q04b_two_traits_distinct.spock"),
    ("var6Q05RangeParam", HERE / "fixtures", "var6_q05_range_param.spock"),
    ("var6Q05bRangeParamDiffers", HERE / "fixtures", "var6_q05b_range_param_differs.spock"),
    ("var6Q06NestedTupleRet", HERE / "fixtures", "var6_q06_nested_tuple_ret.spock"),
    ("var6Q06bNestedTupleDiffers", HERE / "fixtures", "var6_q06b_nested_tuple_differs.spock"),
    ("var6Q07SpecVsFn", HERE / "fixtures", "var6_q07_spec_vs_fn.spock"),
    ("var6Q07bReadVsAction", HERE / "fixtures", "var6_q07b_read_vs_action.spock"),
    ("var6Q07cReadOk", HERE / "fixtures", "var6_q07c_read_ok.spock"),
    ("var6Q08TraitNamesHandler", HERE / "fixtures", "var6_q08_trait_names_handler.spock"),
    ("var6Q09SetParamDiffers", HERE / "fixtures", "var6_q09_set_param_differs.spock"),
    ("var6Q09bSetParamSame", HERE / "fixtures", "var6_q09b_set_param_same.spock"),
    ("var6Q10SelfDropped", HERE / "fixtures", "var6_q10_self_dropped.spock"),
    ("var6Q11ExtraParam", HERE / "fixtures", "var6_q11_extra_param.spock"),
    ("var6Q12RetNonselfDiffers", HERE / "fixtures", "var6_q12_ret_nonself_differs.spock"),
    ("var6Q13TwoTraitsClashUnbound", HERE / "fixtures", "var6_q13_two_traits_clash_unbound.spock"),
    ("var6DeclConstructorNotSelf", HERE / "fixtures", "var6_decl_constructor_not_self.spock"),
    ("var6DeclOpNotAction", HERE / "fixtures", "var6_decl_op_not_action.spock"),
    ("var6DeclReadGivesInstance", HERE / "fixtures", "var6_decl_read_gives_instance.spock"),
    ("var6DeclTwoOpsOneName", HERE / "fixtures", "var6_decl_two_ops_one_name.spock"),
    ("var6HandlerNotStruct", HERE / "fixtures", "var6_handler_not_struct.spock"),
    ("var6ImplReadMovesSelf", HERE / "fixtures", "var6_impl_read_moves_self.spock"),
    # The admission audit names each probe by its file stem in Inventory.md.
    *[("var7" + "".join(word.capitalize() for word in p.stem.split("_")[1:]), p.parent, p.name)
      for p in sorted((HERE / "fixtures").glob("var7_*.spock"))],
    ("twoCounters", SPECS, "examples/effects/two_counters.spock"),
    ("initOrder", SPECS, "examples/effects/init_order.spock"),
    ("keyedLog", SPECS, "examples/effects/keyed_log.spock"),
]


def export(dump: str, cwd: Path, name: str) -> str:
    out = subprocess.run([dump, name], cwd=cwd, check=True, capture_output=True, text=True).stdout
    graph = json.loads(out)
    if "error" in graph:
        raise SystemExit(f"{name}: {graph['error']}")
    return json.dumps(graph, sort_keys=True, separators=(",", ":"))


def module(name: str, imports: str, dump: str, sources: list[tuple[str, Path, str]]) -> None:
    lines = [
        imports,
        "",
        "/-! Generated by `fixtures.py` from the fixture sources. Do not edit. -/",
        "",
        "namespace SourceSem.Fixtures",
        "",
    ]
    for ident, cwd, src in sources:
        text = export(dump, cwd, src)
        lines.append(f"/-- `{src}` -/")
        lines.append(f"def {ident} : Surface.Graph := source_graph% {json.dumps(text)}")
        lines.append("")
    lines.append("end SourceSem.Fixtures")
    (HERE / f"{name}.lean").write_text("\n".join(lines) + "\n")


def part(ident: str) -> int:
    """Which module holds a fixture: 0 for `SemFixtures`, and 1 to 4 for the handle-discipline
    probes and variants, which only the admission controls read. They are modules of their own,
    imported in a chain, to keep each module's output under the build's size limit."""
    if ident.startswith(("var7Guardpos", "var7Quant", "var7Domains", "var7Site", "var7Shared")):
        return 4
    if ident.startswith(("var7Calls", "var7TypesA", "var7TypesB", "var7TypesC",
                         "var7TypesKeyedLocal")):
        return 1
    if ident.startswith(("var7Steps", "var7TypesE", "var7TypesF", "var7TypesH", "var7TypesI",
                         "var7TypesKeyedUnselected", "var7TypesL", "var7TypesN", "var7TypesO")):
        return 2
    if ident.startswith(("var7Feat", "var7Recv", "var7Width", "var7Reserved", "var7HeadImpl",
                         "var7ImplOwner",
                         "var7ImplState", "var7ImplDual", "var7ImplPlain", "var7ImplGeneric")):
        return 1
    if ident.startswith(("var3", "var4", "var5", "var7Root", "var7Pure", "var7Law",
                         "var7Key", "var7Names", "var7Registry", "var7Impl", "var7Stored")):
        return 2
    if ident.startswith(("var6", "var7")):
        return 3
    return 1 if ident.startswith(("probe", "var")) else 0


def main() -> None:
    dump = sys.argv[1]
    module("SemAdmissionFixtures4", "import SemQuote", dump, [s for s in SOURCES if part(s[0]) == 4])
    module("SemAdmissionFixtures3", "import SemAdmissionFixtures4", dump,
           [s for s in SOURCES if part(s[0]) == 3])
    module("SemAdmissionFixtures2", "import SemAdmissionFixtures3", dump,
           [s for s in SOURCES if part(s[0]) == 2])
    module("SemAdmissionFixtures", "import SemAdmissionFixtures2", dump,
           [s for s in SOURCES if part(s[0]) == 1])
    module("SemFixtures", "import SemAdmissionFixtures", dump, [s for s in SOURCES if part(s[0]) == 0])


if __name__ == "__main__":
    main()
