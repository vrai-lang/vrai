//! RFD0020 / F0019: the graph and the lowered model must agree on the source of clamp.
mod step;

use std::{cell::RefCell, fs, path::PathBuf};

use spock_syntax::{Diagnostic, Span, ast, parse};
use spock_types::{
    Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot, load_entry,
    resolved_imports, used_files,
};
use step::{Value, call, int, parts, reachable, successors};

const DEMO: &str = "use spock::math::{clamp};
struct State { x: Int }
impl State {
    action init() -> State { State { x: clamp(11, 1, 10) } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 10 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
}
";

const LOCAL: &str = "fn clamp(x: Int, lo: Int, hi: Int) -> Int { lo }
";

// joshvera/spock 99622e10, crates/spock_types/stdlib/math.spock. A rooted copy
// isolates the value difference without pretending Vrai can load embedded files.
const PINNED_MATH: &str = "fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}

fn max(a: Int, b: Int) -> Int {
    if a > b { a } else { b }
}

fn clamp(x: Int, lo: Int, hi: Int) -> Int {
    min(max(x, lo), hi)
}
";

// Each public traversal reads afresh. Keep the bytes it actually saw, including
// whitespace that comparing syntax trees alone could miss.
#[derive(Default)]
struct RecordingDisk(RefCell<Vec<(String, String)>>);

impl Files for RecordingDisk {
    fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
        Disk.identity(path)
    }

    fn read(&self, path: &str) -> Result<String, String> {
        let text = Disk.read(path)?;
        self.0.borrow_mut().push((path.to_owned(), text.clone()));
        Ok(text)
    }
}

struct Tree {
    dir: PathBuf,
    demo: String,
    math: String,
    root: SourceRoot,
}

impl Tree {
    fn new(case: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("spock-origin-{}-{case}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::create_dir_all(dir.join("spec/spock")).unwrap();
        let demo = dir.join("spec/demo.spock").into_os_string().into_string().unwrap();
        let math = dir.join("spec/spock/math.spock").into_os_string().into_string().unwrap();
        fs::write(&demo, DEMO).unwrap();
        let root = SourceRoot::infer_on_disk(&demo).unwrap();
        assert_eq!(root.dir(), dir.join("spec"));
        Self { dir, demo, math, root }
    }

    fn entry<'a>(&'a self, files: &'a dyn Files) -> Entry<'a> {
        assert_eq!(Disk.read(&self.demo).unwrap(), DEMO);
        Entry { path: &self.demo, source: DEMO, root: &self.root, files }
    }

    fn check_local(&self, source: &str, x: i64, holds: bool) {
        fs::write(&self.math, source).unwrap();
        let disk = RecordingDisk::default();
        let entry = self.entry(&disk);
        let file = parse(entry.source).unwrap();
        let ast::Item::Use(site) = &file.items[0] else { panic!("expected a use") };
        assert_eq!(site.span, Span::new(0, 25));
        assert_eq!(site.module.text(), "spock::math");
        assert!(site.alias.is_none() && site.givens.is_empty());
        let ast::UseImports::List(names) = &site.imports else { panic!("expected a list") };
        assert_eq!(names.len(), 1);
        assert_eq!(names[0].name.text, "clamp");
        assert!(names[0].alias.is_none());
        assert_eq!(self.root.module_of(&self.demo).as_deref(), Some("demo"));
        assert_eq!(self.root.module_of(&self.math).as_deref(), Some("spock::math"));

        let check_reads = || assert_eq!(disk.0.take(), [(self.math.clone(), source.to_owned())]);
        assert_eq!(
            used_files(&file, entry.path, entry.root, entry.files).unwrap(),
            [(self.math.clone(), parse(source).unwrap())]
        );
        check_reads();
        assert_eq!(
            resolved_imports(&file, entry.path, entry.root, entry.files).unwrap(),
            [(self.demo.clone(), 0, self.math.clone())]
        );
        check_reads();
        #[cfg(feature = "experimental-certified-run")]
        {
            assert_eq!(
                spock_types::resolution_edges(entry).unwrap(),
                [(self.demo.clone(), 0, 25, self.math.clone(), None)]
            );
            check_reads();
        }
        let p = load_entry(entry, Some("m"), Constants::Bound).unwrap().program;
        check_reads();
        assert_eq!(p.files, [self.demo.clone(), self.math.clone()]);
        let initial = successors(&p, p.model.init, vec![]).unwrap();
        assert_eq!(initial, [parts([int(x)])]);
        assert_eq!(reachable(&p).unwrap(), initial.iter().cloned().collect());
        assert_eq!(p.model.invariants.len(), 1);
        assert_eq!(call(&p, p.model.invariants[0], initial), Ok(Value::Bool(holds)));
    }

    fn refuses(&self, expected: Diagnostic) {
        let entry = self.entry(&Disk);
        let file = parse(entry.source).unwrap();
        let errors = load_entry(entry, Some("m"), Constants::Bound).unwrap_err();
        assert_eq!(errors.len(), 1);
        // Lowering leaves the file implicit for diagnostics in the entry.
        assert_eq!(errors[0].clone().in_file(entry.path), expected);
        assert_eq!(used_files(&file, entry.path, entry.root, entry.files).unwrap_err(), expected);
        assert_eq!(
            resolved_imports(&file, entry.path, entry.root, entry.files).unwrap_err(),
            expected
        );
    }

    fn import_error(&self, reason: &str) -> Diagnostic {
        Diagnostic::new(
            Span::new(4, 15),
            format!("`use spock::math` names {}, which {reason}", self.math),
        )
        .in_file(&self.demo)
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[test]
fn rooted_clamp_wins_and_removing_it_restores_the_missing_module_error() {
    let tree = Tree::new("local");
    let cause = Disk.identity(&tree.math).unwrap_err();
    let missing = tree.import_error(&format!("can't be read: {cause}"));
    tree.refuses(missing.clone());
    tree.check_local(LOCAL, 1, false);
    fs::remove_file(&tree.math).unwrap();
    tree.refuses(missing);
}

#[test]
fn pinned_library_bytes_as_a_rooted_file_give_ten() {
    Tree::new("reference").check_local(PINNED_MATH, 10, true);
}

#[test]
fn malformed_clamp_reports_the_parse_error_in_math() {
    let tree = Tree::new("parse");
    let broken = "fn clamp(\n";
    fs::write(&tree.math, broken).unwrap();
    tree.refuses(parse(broken).unwrap_err().in_file(&tree.math));
}

#[test]
fn unreadable_clamp_preserves_the_read_failure() {
    let tree = Tree::new("unreadable");
    fs::write(&tree.math, [0xff]).unwrap();
    Disk.identity(&tree.math).unwrap();
    let cause = Disk.read(&tree.math).unwrap_err();
    tree.refuses(tree.import_error(&format!("can't be read: {cause}")));
}

#[cfg(unix)]
#[test]
fn a_readable_clamp_outside_the_root_is_refused_at_the_import() {
    let tree = Tree::new("escape");
    fs::write(tree.dir.join("outside.spock"), LOCAL).unwrap();
    std::os::unix::fs::symlink("../../outside.spock", &tree.math).unwrap();
    assert_eq!(Disk.read(&tree.math).unwrap(), LOCAL);
    tree.refuses(tree.import_error(&format!("links outside the root {}", tree.root.dir_path())));
}
