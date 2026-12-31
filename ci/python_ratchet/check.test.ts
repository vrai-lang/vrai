// Controls: each one starts from an accepted repository, makes one change and says what must happen.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { test, type TestContext } from "node:test";
import { fileURLToPath } from "node:url";
import { scan } from "./scan.ts";

const HERE = dirname(fileURLToPath(import.meta.url));
const FOLDER = "ci/python_ratchet";
const LIST = "ci/python_ratchet/list.tsv";
const OLD = "import runpy\nimport sys\nsys.path.insert(0, 'x')\none = runpy.run_path('a.py')\n";
const RECIPE = "run:\n    #!/usr/bin/env python3\n    print(1)\n";

class Repository {
    readonly top: string;
    readonly environment: NodeJS.ProcessEnv;
    constructor(t: TestContext) {
        this.top = mkdtempSync(join(tmpdir(), "ratchet-"));
        t.after(() => rmSync(this.top, { recursive: true }));
        const own = Object.entries(process.env).filter(([name]) => !name.startsWith("GIT_"));
        this.environment = { ...Object.fromEntries(own), GIT_CONFIG_GLOBAL: "/dev/null", GIT_CONFIG_NOSYSTEM: "1" };
        this.git("init", "-q");
        this.write("tools/old.py", OLD);
        this.write("tools/plain.py", "print('plain')\n");
        this.write("tools/justfile", RECIPE);
        this.write("readme.md", "text\n");
        mkdirSync(join(this.top, FOLDER), { recursive: true });
        for (const name of ["check.ts", "scan.ts", "justfile"]) copyFileSync(join(HERE, name), join(this.top, FOLDER, name));
        this.commit();
        assert.equal(this.run("start").code, 0);
        this.commit();
    }
    git(...args: string[]) {
        const identity = ["-c", "user.name=t", "-c", "user.email=t@t"];
        const done = spawnSync("git", [...identity, ...args], { cwd: this.top, encoding: "utf8", env: this.environment });
        assert.equal(done.status, 0, done.stderr);
        return done.stdout;
    }
    commit() {
        this.git("add", "-A");
        this.git("commit", "-q", "-m", "x");
    }
    write(path: string, text: string) {
        mkdirSync(dirname(join(this.top, path)), { recursive: true });
        writeFileSync(join(this.top, path), text);
    }
    read(path: string) {
        return readFileSync(join(this.top, path), "utf8");
    }
    link(path: string, target: string) {
        mkdirSync(dirname(join(this.top, path)), { recursive: true });
        symlinkSync(target, join(this.top, path));
    }
    move(from: string, to: string) {
        renameSync(join(this.top, from), join(this.top, to));
    }
    /** What somebody does who adds the lines by hand. The base must refuse it all the same. */
    accept() {
        rmSync(join(this.top, LIST));
        this.commit();
        assert.equal(this.run("start").code, 0);
        this.commit();
        assert.equal(this.run("check").code, 0);
    }
    start(program: string, args: string[], folder: string) {
        const done = spawnSync(program, args, { cwd: folder, encoding: "utf8", env: this.environment });
        return { code: done.status, said: done.stdout + done.stderr };
    }
    run(...args: string[]) {
        const check = join(this.top, FOLDER, "check.ts");
        return this.start(process.execPath, ["--experimental-strip-types", "--no-warnings", check, ...args], this.top);
    }
    just(folder: string, ...args: string[]) {
        return this.start("just", ["-f", join(this.top, FOLDER, "justfile"), ...args], folder);
    }
    refuses(args: string[], ...words: RegExp[]) {
        const { code, said } = this.run(...args);
        assert.equal(code, 1, said);
        for (const word of words) assert.match(said, word);
    }
}

test("an unchanged repository passes, with and without a base", (t) => {
    const repository = new Repository(t);
    assert.deepEqual([repository.run("check").code, repository.run("check", "--base", "HEAD").code], [0, 0]);
    assert.equal(repository.read(LIST).split("\n").slice(1).join("\n"),
        "tools/justfile\tpython=1\ntools/old.py\trunpy=1 sys.path=1\ntools/plain.py\t-\n");
});

test("a new Python file is refused, before and after it is added to git", (t) => {
    const repository = new Repository(t);
    repository.write("tools/new.py", "print(1)\n");
    repository.refuses(["check"], /tools\/new\.py: new Python\. Write it in TypeScript/);
    repository.commit();
    repository.refuses(["check"], /tools\/new\.py: new Python/);
});

test("a script without the ending but with a Python shebang is refused", (t) => {
    const repository = new Repository(t);
    for (const first of ["#!/usr/bin/env python3", "#!/usr/bin/python", "#! /usr/bin/env -S uv run --script"]) {
        repository.write("tools/new", `${first}\nprint(1)\n`);
        repository.refuses(["check"], /tools\/new: new Python/);
    }
});

test("every new way to name Python in a justfile is refused, with and without a base", (t) => {
    const bodies = {
        shebang: RECIPE,
        "attribute over several lines": '[script(\n  "python3"\n)]\nrun:\n    print(1)\n',
        "attribute with uv": '[script("uv", "run", "--script")]\nrun:\n    print(1)\n',
        "shell over several lines": 'set shell := [\n  "Python3",\n  "-c"\n]\nrun:\n    print(1)\n',
        "header over two lines": 'run \\\n    arg="1":\n    #!/usr/bin/env python3\n    print(arg)\n',
        "a file with another name": "import 'tasks.inc'\n",
        "a module with another name": "mod m 'm.txt'\n",
    };
    const all = Object.entries(bodies);
    const repository = new Repository(t);
    for (const [i] of all.entries()) repository.write(`old${i}/justfile`, RECIPE);
    repository.accept();
    for (const [i, [, text]] of all.entries()) {
        repository.write(`new${i}/justfile`, text);
        repository.write(`old${i}/justfile`, RECIPE + text);
    }
    const list = repository.run("check");
    repository.accept();
    const base = repository.run("check", "--base", "HEAD~2");
    assert.deepEqual([list.code, base.code], [1, 1]);
    for (const [i, [name]] of all.entries()) {
        assert.match(list.said, new RegExp(`new${i}/justfile: new, with (python|loads)=1`), name);
        assert.match(list.said, new RegExp(`old${i}/justfile: more than the list allows, (python|loads) \\d -> \\d\\.`), name);
        assert.match(base.said, new RegExp(`new${i}/justfile: not in HEAD~2, new, with (python|loads)=1`), name);
        assert.match(base.said, new RegExp(`old${i}/justfile: more than in HEAD~2, (python|loads) \\d -> \\d\\.`), name);
    }
});

test("a hidden import in any recipe of a justfile is refused, a comment is not", (t) => {
    const script = "[script('python3')]\nrun:\n    import sys\n";
    const repository = new Repository(t);
    repository.write("tools/justfile", script);
    repository.accept();
    repository.write("tools/justfile", script + "    # sys.path of python\n");
    assert.equal(repository.run("check").code, 0);
    repository.write("tools/justfile", script + "    sys.path.insert(0, 'x')\n");
    repository.refuses(["check"], /tools\/justfile: more than the list allows, sys\.path 0 -> 1\. Use a normal import/);
});

test("a justfile without Python is no row, and may load files that end in .just", (t) => {
    const repository = new Repository(t);
    repository.write("other/justfile", "import 'more.just'\nmod m 'm/mod.just'\nmod n\n# python\nrun:\n    echo hello\n");
    assert.equal(repository.run("check").code, 0);
});

test("a new hidden import is refused in a file without one and in a file that has one", (t) => {
    const lines = {
        runpy: "import runpy\nrunpy.run_path('b.py')\n",
        importlib: "import importlib\nimportlib.import_module('b')\n",
        "sys.path": "import sys\nsys.path.append('b')\n",
        __import__: "__import__('b')\n",
        exec: "exec(open('b.py').read())\n",
        "sys.modules": "import sys\nsys.modules['b'] = sys\n",
    };
    const repository = new Repository(t);
    for (const [form, text] of Object.entries(lines)) {
        repository.write("tools/plain.py", text);
        repository.write("tools/old.py", OLD + text);
        repository.refuses(["check"], new RegExp(`plain\\.py: more than the list allows, ${form}`), new RegExp(`old\\.py: .*${form}`));
    }
});

test("a file and its line added together pass the list alone, and are refused against the base", (t) => {
    const repository = new Repository(t);
    repository.write("tools/new.py", "print(1)\n");
    repository.write("tools/plain.py", "import sys\nsys.path.append('b')\n");
    const list = repository.read(LIST).replace("tools/plain.py\t-", "tools/plain.py\tsys.path=1");
    repository.write(LIST, list + "tools/new.py\t-\n");
    repository.commit();
    assert.equal(repository.run("check").code, 0);
    repository.refuses(["check", "--base", "HEAD^"], /new\.py: not in HEAD\^/, /plain\.py: more than in HEAD\^, sys\.path 0 -> 1/);
});

test("deleting the list and starting again does not help against the base", (t) => {
    const repository = new Repository(t);
    rmSync(join(repository.top, LIST));
    repository.write("tools/new.py", "print(1)\n");
    repository.commit();
    assert.equal(repository.run("check").code, 2);
    assert.equal(repository.run("start").code, 0);
    repository.refuses(["check", "--base", "HEAD^"], /new\.py: not in/);
});

test("an unchanged file may move, once, and the list follows", (t) => {
    const repository = new Repository(t);
    repository.move("tools/old.py", "tools/moved.py");
    repository.refuses(["check"], /moved\.py: moved from tools\/old\.py\. Run: just -f ci\/python_ratchet\/justfile update/);
    assert.equal(repository.run("update").code, 0);
    repository.commit();
    assert.deepEqual([repository.run("check").code, repository.run("check", "--base", "HEAD^").code], [0, 0]);
    repository.write("tools/copy.py", OLD);
    repository.refuses(["check"], /copy\.py: new Python/);
    repository.refuses(["check", "--base", "HEAD^"], /not in HEAD\^/);
});

test("a move with a change is refused and names the old file", (t) => {
    const repository = new Repository(t);
    rmSync(join(repository.top, "tools/old.py"));
    repository.write("tools/moved.py", OLD + "print('more')\n");
    repository.refuses(["check"], /moved\.py: new Python/, /looks like tools\/old\.py \(80 % the same lines\)/);
    repository.refuses(["update"], /list was not changed/);
    assert.doesNotMatch(repository.read(LIST), /moved/);
});

test("what is gone must leave the list, so it cannot come back", (t) => {
    const repository = new Repository(t);
    rmSync(join(repository.top, "tools/plain.py"));
    repository.write("tools/old.py", "import sys\nsys.path.insert(0, 'x')\n");
    repository.refuses(["check"], /plain\.py: on the list, but no longer Python/, /old\.py: better than the list says/);
    assert.equal(repository.run("update").code, 0);
    repository.commit();
    assert.equal(repository.run("check", "--base", "HEAD^").code, 0);
    repository.write("tools/old.py", OLD);
    repository.refuses(["check"], /runpy 0 -> 1/);
});

test("update never adds, start never overwrites, and a bad list or base is an error", (t) => {
    const repository = new Repository(t);
    repository.write("tools/new.py", "print(1)\n");
    repository.refuses(["update"], /new\.py: new Python/);
    assert.doesNotMatch(repository.read(LIST), /new\.py/);
    assert.equal(repository.run("start").code, 2);
    assert.equal(repository.run("check", "--base", "nothing").code, 2);
    assert.equal(repository.run("check", "--bsae", "HEAD").code, 2);
    const list = repository.read(LIST);
    for (const line of ["tools/new.py\t- 1", "tools/new.py\trunpy=1 runpy=2", "tools/new.py\trunpy=1=2", "tools/new.py"]) {
        repository.write(LIST, `${list}${line}\n`);
        assert.equal(repository.run("check").code, 2, line);
    }
});

test("no string, f-string or line ending hides what comes after it", () => {
    const after = 'import sys\nsys.path.insert(0, "x")\n';
    for (const text of [`x = f"""{'"""'}\n"""\n${after}`, 'x = "a\\\r\n"; import sys; sys.path.insert(0, "x")\r\n', `# one\r${after}`])
        assert.deepEqual(scan("a.py", text), new Map([["sys.path", 1]]), text);
});

test("the usual other spellings count, comment lines and methods with the same name do not", () => {
    const one = (text: string) => [...(scan("a.py", text) ?? [])].flat().join(" ");
    assert.equal(one("from sys import (\n    modules,\n)\n"), "sys.path 1");
    assert.equal(one("import pydoc\npydoc.importfile('a.py')\n"), "importlib 1");
    assert.equal(one("from runpy import run_path as r\nimport sys as s\n"), "runpy 1 sys.path 1");
    assert.equal(one("  # sys.path\nself.exec(1)\ndef exec(a): pass\nsys.path_x\n"), "");
    assert.equal(scan("a.sh", "#!/bin/sh\npython3 x.py\n"), undefined);
});

test("a committed move is accepted if update knows the base", (t) => {
    const repository = new Repository(t);
    repository.move("tools/old.py", "tools/moved.py");
    repository.commit();
    repository.refuses(["check"], /moved\.py: new Python/, /name the commit before it/);
    repository.refuses(["update"], /moved\.py: new Python/, /list was not changed/);
    repository.refuses(["check", "--base", "HEAD^"], /moved from tools\/old\.py\. Run: just -f ci\/python_ratchet\/justfile update HEAD\^/);
    assert.equal(repository.run("update", "--base", "HEAD^").code, 0);
    assert.equal(repository.run("check", "--base", "HEAD^").code, 0);
    assert.match(repository.read(LIST), /tools\/moved\.py\trunpy=1 sys\.path=1/);
});

test("a move into another kind of file never brings more than the old file had", (t) => {
    const repository = new Repository(t);
    repository.write("tools/plain.py", "# one\nprint('python')\n# two\n# three\n");
    repository.accept();
    repository.move("tools/plain.py", "tools/plain.just");
    repository.accept();
    repository.refuses(["check", "--base", "HEAD~2"], /plain\.just: not in HEAD~2, new, with python=1/);
});

test("a chain and a replacement are refused and the message says how to do it in two landings", (t) => {
    const chain = new Repository(t);
    chain.move("tools/old.py", "tools/third.py");
    chain.move("tools/plain.py", "tools/old.py");
    const way = /looks like tools\/old\.py \(100 % the same lines\)[^\n]*two landings: first only the move[^\n]*then put the new file at tools\/old\.py/;
    chain.refuses(["check"], /third\.py: new Python/, way);
    chain.move("tools/old.py", "tools/plain.py");
    assert.equal(chain.run("update").code, 0);
    chain.commit();
    chain.move("tools/plain.py", "tools/old.py");
    assert.equal(chain.run("update").code, 0);
    const replaced = new Repository(t);
    replaced.move("tools/old.py", "tools/third.py");
    replaced.write("tools/old.py", "print('something else')\n");
    replaced.refuses(["check"], /third\.py: new Python/, way);
});

test("a new link to Python or to a folder is refused, another link is not", (t) => {
    const targets = { "tools/link": "plain.py", "tools/link.py": "nowhere.py", "other/justfile": "../tasks", "tools/folder": "../ci" };
    const repository = new Repository(t);
    repository.link("text", "readme.md");
    assert.equal(repository.run("check").code, 0);
    repository.write("tasks", RECIPE);
    for (const [path, target] of Object.entries(targets)) repository.link(path, target);
    const paths = Object.keys(targets);
    repository.refuses(["check"], ...paths.map((path) => new RegExp(`${path}: new, with link=1\\. A link to Python or to a folder hides files`)));
    repository.accept();
    repository.refuses(["check", "--base", "HEAD~2"], ...paths.map((path) => new RegExp(`${path}: not in HEAD~2, new, with link=1`)));
    rmSync(join(repository.top, "tools/old.py"));
    repository.link("tools/old.py", "plain.py");
    repository.refuses(["check", "--base", "HEAD"], /old\.py: more than in HEAD, link 0 -> 1/);
});

test("a new submodule is refused", (t) => {
    const repository = new Repository(t);
    const other = new Repository(t);
    repository.git("-c", "protocol.file.allow=always", "submodule", "add", "-q", other.top, "their");
    repository.refuses(["check"], /their: new, with submodule=1\. This check cannot see into another repository/);
    repository.accept();
    repository.refuses(["check", "--base", "HEAD~2"], /their: not in HEAD~2, new, with submodule=1/);
});

test("an empty base is an error and not a weaker check", (t) => {
    const repository = new Repository(t);
    for (const what of ["check", "update"]) {
        const { code, said } = repository.just(repository.top, what, "");
        assert.notEqual(code, 0);
        assert.match(said, /the base is empty/);
    }
    assert.equal(repository.just(repository.top, "check").code, 0);
    assert.equal(repository.just(repository.top, "check", "HEAD").code, 0);
    assert.notEqual(repository.just(repository.top, "check", "HEAD", "HEAD").code, 0);
});

test("the current folder does not matter", (t) => {
    const repository = new Repository(t);
    const other = new Repository(t);
    repository.write("tools/new.py", "print(1)\n");
    for (const args of [["check"], ["-d", other.top, "check"]]) {
        const { code, said } = repository.just(other.top, ...args);
        assert.notEqual(code, 0);
        assert.match(said, /tools\/new\.py: new Python/);
    }
});
