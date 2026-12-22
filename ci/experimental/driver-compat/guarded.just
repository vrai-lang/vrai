# Serial Ops packet for #605. Default to preflight, including on a bare invocation.
set positional-arguments

preflight: (_packet "preflight")

guarded: (_packet "guarded")

_packet mode:
    #!/bin/bash
    set -euo pipefail
    umask 077
    export PATH="$HOME/.local/share/mise/installs/python/3.14.7/bin:$HOME/.elan/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin"
    export GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1 CARGO_NET_OFFLINE=true CARGO_TERM_COLOR=never
    unset LEAN_PATH ELAN_TOOLCHAIN VRAI_CAPTURE VRAI_B3_SEAL VRAI_B3_INSTALL VRAI_B3_SCRATCH PILLAR_MANIFEST PILLAR_SCRATCH
    python3 -IB - "$1" <<'PY'
    from graphlib import TopologicalSorter
    from hashlib import sha256
    from pathlib import Path
    from tempfile import TemporaryDirectory, mkdtemp
    import json, os, re, runpy, shutil, subprocess as sp, sys

    mode = sys.argv[1]
    if mode not in ('preflight', 'guarded') or not __debug__:
        sys.exit('invalid mode')
    repo = Path.home() / 'github/vrai'
    guards = repo / '.codex-fleet/delivery-v2'
    stage = Path('/private/tmp/p1-compat.XNwTWsWO')
    tip = '838d930b820bd0398d91f3e83ee4b67c8b13ee4f'
    roots = ('B0V1Source', 'B0V1Plain', 'B0V1Route')

    def digest(path: Path) -> str:
        return sha256(path.read_bytes()).hexdigest()

    def verify_inputs() -> dict:
        raw = (stage / 'stage.json').read_bytes()
        assert sha256(raw).hexdigest() == '65c41d6735dd4cb30ae779ba3a074720c7dace2f37a3c56becd7a478bbf7d96a'
        record = json.loads(raw)
        for path, pin in record['pins'].items():
            assert digest(Path(path)) == pin, path
        assert str(Path(sys.executable).resolve()) in record['pins']
        for tool, pin in record['tools'].items():
            assert digest(stage / 'install' / tool) == pin, tool
        return record

    def check_slot() -> None:
        rows = (guards / 'ops-results.tsv').read_text().splitlines()
        events = [row.split('\t') for row in rows if row.startswith('OPS-115\t')]
        if not events or events[-1][2] != 'done':
            sys.exit('OPS-115 has not cleared')

    def check_ledger(text: str, record: dict) -> None:
        lines = text.splitlines()
        assert lines.count('PASS') == 1 and 'FAIL' not in lines
        assert lines.count(f"head={tip} base={record['base_seal']} b0={record['frozen_seal']}") == 1
        assert lines.count('probe manifest=' + record['selector_manifest']) == 1
        assert lines.count('handshake #608=0 budget=0 selectors=7 providers=5 issuance=0') == 1
        assert text.count('cargo_guard: exit 0 wall ') == 1 and 'cargo_guard: STOP' not in text
        assert text.count('test result: ok. 1 passed; 0 failed; 0 ignored;') == 1
        events = [line.split(' input=')[0] for line in lines if ' attempt=' in line]
        expected = []
        for model, leaf, fault in [('b0_safe','Source',False), ('b0_safe','Source',True),
                                   ('b0_bad','Source',False), ('continuation_free','Recording',False),
                                   ('halt','Halt',False), ('mc',None,False), ('budget',None,False)]:
            budget = model == 'budget'
            expected.append(f'SelectInput attempt=0 fault=False budget={budget} exit={int(budget)}')
            if leaf:
                expected.append(f'{leaf} attempt=1 fault={fault} budget=False exit={int(fault)}')
                issuer = 'Blocked' if leaf == 'Halt' else leaf
                assert text.count(f'{model} {issuer} proof_fault={str(fault).lower()} predispatch=5x0 dispatch=1') == 1
        assert events == expected

    record = verify_inputs()
    if mode == 'guarded':
        check_slot()
    with TemporaryDirectory(prefix='p1-605-', dir='/private/tmp') as tmp:
        work = Path(tmp)
        src = work / 'candidate'
        sp.run(['git','clone','-q','--shared','--no-checkout',repo,src], check=True)
        def git(*args: str) -> str:
            return sp.check_output(['git', *args], cwd=src, text=True).strip()
        git('checkout','-q','--detach',tip)
        assert git('rev-parse','HEAD') == tip and not git('status','--porcelain')
        assert git('rev-parse','HEAD^') == record['candidate']
        compat = src / 'ci/experimental/driver-compat'
        api = runpy.run_path(str(compat / 'live.py'))
        assert (api['BASE'], api['FROZEN']) == (record['foundation'], record['b0'])
        base = api['Installation'](stage/'install', record['base_seal'], False)
        frozen = api['Installation'](stage/'frozen', record['frozen_seal'], True)
        lean = base.check()
        assert lean == frozen.check()
        scratch = work / 'roots'
        scratch.mkdir()
        library = api['Library'](guards, base, scratch, lean)
        modules = base.root / 'checker/modules'
        front = Path('formal/experimental/f0029')
        paths = sorted((src / front).glob('B0*.lean'))
        names = {p.stem for p in paths}
        assert len(names) == 24 and not list(modules.glob('B0*.olean'))
        assert not git('diff','--name-only',api['BASE'],tip,'--','formal',
                       ':(exclude)formal/experimental/driver-compat',':(exclude)formal/experimental/f0029/B0*.lean')
        graph = {}
        for path in paths:
            rel = path.relative_to(src)
            assert git('hash-object',str(rel)) == git('rev-parse',api['FROZEN']+':'+str(rel))
            deps = set(re.findall(r'^import (\S+)',path.read_text(),re.M))
            for dep in deps - names:
                assert (modules / (dep.replace('.','/')+'.olean')).is_file(), dep
            graph[path.stem] = deps & names
            shutil.copyfile(path, scratch/path.name)
        assert names - set().union(*graph.values()) == set(roots)
        order = list(TopologicalSorter(graph).static_order())
        recipe = ['just','--justfile',compat/'justfile']
        sp.run([*recipe,'--show','live'],check=True)
        api['workspace'](work)
        print(f'candidate={tip} modules={len(order)} roots={roots} base={base.seal} frozen={frozen.seal}',flush=True)
        if mode == 'preflight':
            print('preflight PASS (no builds or dispatch)')
            sys.exit(0)

        out = Path(mkdtemp(prefix='p1-605-results-',dir='/private/tmp'))
        print(f'evidence={out}',flush=True)
        os.environ['CARGO_TARGET_DIR'] = str(work/'target')
        with (out/'roots.log').open('xb') as log:
            for name in order:
                print('compiling',name,flush=True)
                result = library.invoke(scratch,name,True)
                log.write(name.encode()+b'\n'+result.stdout)
                result.check_returncode()
                assert (scratch/(name+'.olean')).stat().st_size > 0
        print('roots PASS', *roots, flush=True)
        assert verify_inputs() == record
        check_slot()
        with (out/'live.log').open('xb') as log:
            run = sp.run([*recipe,'live',guards,base.root,base.seal,frozen.root,frozen.seal],
                         stdout=log,stderr=sp.STDOUT)
        run.check_returncode()
        check_ledger((out/'live.log').read_text(),record)
        assert verify_inputs() == record and base.check() == frozen.check() == lean
        assert not git('status','--porcelain')
        for log in sorted(out.glob('*.log')):
            print(digest(log),log)
        print('guarded PASS selectors=7 providers=5 source=3 recording=1 halt=1 issuance=0')
    PY
