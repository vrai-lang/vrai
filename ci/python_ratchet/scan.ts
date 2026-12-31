// What counts as Python here, and how often a file names a hidden import. This is a coarse count on the text and not a
// parser: it is there for honest mistakes, not for code that hides on purpose. One too many is better than one lost.

export type Counts = Map<string, number>;

const PYTHON = /\.(py[iwxz]?|pyzw|pxd|pxi|pth|ipynb)$/i;
const JUSTFILE = /(^|\/)(\.?justfile|[^/]+\.just)$/i;
const SHEBANG = /^#!.*(python|pypy|\buv\b.*\brun\b)/i;

const HIDDEN: [string, RegExp][] = [
    ["runpy", /\b(run_path|run_module)\b/g],
    [
        "importlib",
        /\b(import_module|spec_from_\w+|exec_module|load_module|load_source|\w*FileLoader|(get|find)_loader|get_importer|importfile)\b/g,
    ],
    ["__import__", /\b__import__\b/g],
    ["exec", /(?<![.\w])(?<!\bdef\s+)(exec|eval)\s*\(/g],
    [
        "sys.path",
        /\bsys\s*\.\s*(path|meta_path|path_hooks)\b|\b(addsitedir|addpackage)\b|\bfrom\s+sys\s+import\b|\bsys\s+as\b|\bgetattr\s*\(\s*sys\b/g,
    ],
    ["sys.modules", /\bsys\s*\.\s*modules\b/g],
];

const INTERPRETER = /python|pypy|\buvx\b|\buv\b[\s"',]+run\b/gi;
const LOADS = /^(?:import\??|mod\??\s+[\w-]+)\s+x?(['"]+)(.+?)\1/gm;

/** Undefined if there is no Python in the file. Lines that are only a comment do not count, in Python and in just. */
export function scan(path: string, text: string): Counts | undefined {
    const justfile = JUSTFILE.test(path);
    const python = PYTHON.test(path) || SHEBANG.test(text.split(/[\r\n]/, 1)[0]);
    if (!justfile && !python) return undefined;
    const lines = text.replace(/\r\n?/g, "\n").replace(/^[ \t]*#(?!!).*$/gm, "");
    const counts: Counts = new Map();
    const add = (name: string, found: number) => found && counts.set(name, found);
    if (justfile) {
        add("python", lines.match(INTERPRETER)?.length ?? 0);
        // A file with another name would not be seen here at all, so such a name is counted instead of followed.
        add("loads", [...lines.matchAll(LOADS)].filter((load) => !JUSTFILE.test(load[2])).length);
    }
    for (const [name, pattern] of HIDDEN) add(name, lines.match(pattern)?.length ?? 0);
    return python || counts.size ? counts : undefined;
}
