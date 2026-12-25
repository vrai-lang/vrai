"""What a line of strace means for the rules. The lines are written like those of strace 6.8. `just test`."""
import tempfile
import unittest
from pathlib import Path

import opened

OWN = Path("/work/own")
RULES = opened.Rules(OWN, lambda path: path == "/repo/code.py" or path.startswith(("/elan/", "/cargo/")),
                     lambda path: path == "/repo", lambda path: path == "/cargo/.package-cache")
READ = '10 openat(AT_FDCWD</repo>, "code.py", O_RDONLY|O_CLOEXEC) = 3</repo/code.py>'
END = "10 +++ exited with 0 +++"


class Log(unittest.TestCase):
    def check(self, *lines: str, end: str = "\n") -> None:
        with tempfile.TemporaryDirectory() as holder:
            log = Path(holder) / "log"
            log.write_text("\n".join(lines) + end)
            opened.check(log, RULES, [Path("/repo/code.py")])

    def refused(self, why: str, *lines: str, end: str = "\n") -> None:
        with self.subTest(lines=lines), self.assertRaisesRegex(opened.Refused, why):
            self.check(*lines, end=end)

    def test_what_a_request_does_is_allowed(self) -> None:
        self.check(READ, '10 execve("/usr/bin/ps", ["ps", "/repo/hints/x.spock"], 0x7ffd /* 9 vars */) = 0',
                   '11 openat(AT_FDCWD</work/own>, "x.olean", O_WRONLY|O_CREAT, 0666) = 4</work/own/x.olean>',
                   '11 openat(AT_FDCWD</work/own>, "../../repo/hints/x.spock", O_RDONLY) = -1 ENOENT (No such file or directory)',
                   '11 openat(AT_FDCWD</repo>, "/repo/hints", O_RDONLY|O_NONBLOCK|O_CLOEXEC|O_DIRECTORY) = 4</repo/hints>',
                   '11 rename("Data.olean.tmp.11", "Data.olean") = 0', '11 rename("/work/own/a.tmp", "/work/own/a") = 0',
                   '11 openat(AT_FDCWD</work/own>, "/dev/null", O_WRONLY|O_CREAT|O_TRUNC, 0666) = 4</dev/null>',
                   '11 openat(AT_FDCWD</repo>, "/cargo/.package-cache", O_RDWR|O_CREAT, 0666) = 4</cargo/.package-cache>',
                   '11 linkat(AT_FDCWD</work/own>, "a", AT_FDCWD</work/own>, "b", 0) = 0',
                   '11 chdir("/repo") = 0',
                   '11 connect(3<socket:[5]>, {sa_family=AF_UNIX, sun_path="/x"}, 110) = -1 ENOENT (No such file)',
                   '11 io_uring_setup(256, {flags=0}) = -1 ENOSYS (Function not implemented) (INJECTED)',
                   '11 openat(AT_FDCWD</repo>, "/dev/fd/3", O_RDONLY|O_CLOEXEC) = 4<pipe:[14724]>',
                   "11 --- SIGCHLD {si_signo=SIGCHLD, si_code=CLD_EXITED} ---", "11 +++ killed by SIGKILL +++", END)

    def test_a_file_that_is_not_listed_is_refused_by_the_path_that_the_system_opened(self) -> None:
        self.refused("opened /repo/hints/x.spock", READ,
                     '10 openat(AT_FDCWD</work/own>, "harmless", O_RDONLY) = 4</repo/hints/x.spock>', END)
        self.refused("opened /work/other/cert.json", READ,
                     '10 openat(5</work/other>, "cert.json", O_RDONLY) = 4</work/other/cert.json>', END)
        self.refused("opened /work/owner", READ, '10 openat(AT_FDCWD</work>, "owner", O_RDONLY) = 4</work/owner>', END)

    def test_a_call_that_another_process_interrupts_is_put_together(self) -> None:
        begun = '11 openat(AT_FDCWD</work/own>, "/repo/hints/x.spock", O_RDONLY <unfinished ...>'
        self.refused("opened /repo/hints/x.spock", READ, begun, "10 --- SIGCHLD {} ---",
                     "11 <... openat resumed>) = 4</repo/hints/x.spock>", "11 +++ exited with 0 +++", END)
        self.check(READ, begun, "11 <... openat resumed>) = ?", "11 +++ killed by SIGKILL +++", END)
        self.refused("without its begin", READ, "11 <... openat resumed>) = 4</repo/hints/x.spock>", END)

    def test_another_name_for_a_file_from_elsewhere_is_refused(self) -> None:
        for call in ('link("/repo/hints/x.spock", "/work/own/x") = 0', 'symlink("/repo/hints/x.spock", "x") = 0',
                     'rename("/work/other/cert.json", "/work/own/cert.json") = 0',
                     'renameat2(5</work/other>, "cert.json", AT_FDCWD</work/own>, "cert.json", 0) = 0',
                     'linkat(AT_FDCWD</repo>, "hints/x.spock", AT_FDCWD</work/own>, "x", 0) = 0'):
            self.refused("(link|symlink|rename|renameat2|linkat) of /(repo|work/other)/", READ, f"10 {call}", END)
        self.refused("not known", READ, '10 rename("../other/cert.json", "cert.json") = 0', END)
        self.refused("rename of /work/other/cert.json", READ, '10 rename("/work/own/../other/cert.json", "/work/own/c") = 0', END)
        self.refused("went to /work/other", READ, '10 chdir("/work/other") = 0', END)
        self.refused("ran /work/other/tool", READ, '10 execve("/work/other/tool", ["tool"], 0x7ffd /* 9 vars */) = 0', END)

    def test_a_path_from_the_working_directory_is_refused_since_the_log_does_not_say_which_that_is(self) -> None:
        self.refused("link of a path that is not known", READ, '10 link("hints/coffee_can.spock", "/work/own/hint.spock") = 0',
                     '10 openat(AT_FDCWD</work/own>, "hint.spock", O_RDONLY) = 4</work/own/hint.spock>', END)
        for call in ('chdir("hints") = 0', 'execve("hints/tool", ["tool"], 0x7ffd /* 9 vars */) = 0',
                     'symlink("hints/x.spock", "/work/own/x") = 0', 'link("x.spock", "y.spock") = 0',
                     'rename("hints/x.spock", "/work/own/x") = 0', 'rename("x.spock", "/work/own/x") = 0',
                     'rename("hints/x.spock", "x") = 0', 'rename("..", "x") = 0', 'link(0x7ffd, 0x7ffe) = 0'):
            self.refused("not known", READ, f"10 {call}", END)

    def test_an_interrupted_call_keeps_the_directory_of_its_path(self) -> None:
        for space in ("", " ", "  "):
            self.refused("linkat of /repo/hints/x.spock", READ, f"10 linkat(AT_FDCWD</repo>,{space}<unfinished ...>",
                         '10 <... linkat resumed>"hints/x.spock", AT_FDCWD</work/own>, "x", 0) = 0', END)

    def test_what_is_written_outside_the_own_directory_is_refused(self) -> None:
        for flags in ("O_WRONLY|O_CREAT, 0666", "O_RDWR", "O_RDONLY|O_CREAT, 0666", "O_RDONLY|O_TRUNC", "O_WRONLY|O_APPEND",
                      "{flags=O_RDWR|O_CLOEXEC, resolve=0}, 24", "O_ACCMODE"):
            self.refused("wrote /elan/cache.json", READ,
                         f'10 openat(AT_FDCWD</work/own>, "/elan/cache.json", {flags}) = 4</elan/cache.json>', END)
        self.refused("wrote /elan/cache.json", READ, '10 creat("/elan/cache.json", 0666) = 4</elan/cache.json>', END)
        self.refused("wrote /elan", READ,
                     '10 openat(AT_FDCWD</work/own>, "/elan", O_RDWR|O_TMPFILE, 0600) = 4</elan/#12 (deleted)>', END)
        self.check(READ, '10 openat(AT_FDCWD</work/own>, "/elan/cache.json", O_RDONLY) = 4</elan/cache.json>', END)

    def test_a_file_is_no_directory_because_of_its_name(self) -> None:
        self.refused("opened /repo/hints/O_DIRECTORY.spock", READ,
                     '10 openat(AT_FDCWD</repo>, "hints/O_DIRECTORY.spock", O_RDONLY) = 4</repo/hints/O_DIRECTORY.spock>', END)

    def test_what_the_log_cannot_show_is_refused(self) -> None:
        for call in ("io_uring_setup(256, {flags=0}) = 5<anon_inode:[io_uring]>",
                     "connect(3<socket:[5]>, {sa_family=AF_INET, sin_port=htons(443)}, 16) = 0",
                     "connect(3<socket:[5]>, {sa_family=AF_INET, sin_port=htons(443)}, 16) = -1 EINPROGRESS (Operation now)"):
            self.refused(call.split("(")[0], READ, f"10 {call}", END)

    def test_a_log_that_stops_early_is_refused(self) -> None:
        self.refused("ends before 1", READ, '11 openat(AT_FDCWD</repo>, "code.py", O_RDONLY) = 3</repo/code.py>', END)
        self.refused("ends before 1", READ)
        self.refused("cannot be read", READ, END, end="")
        self.refused("end of the first process", READ, "10 +++ exited with 1 +++")
        self.refused("does not show that /repo/code.py", '10 chdir("/repo") = 0', END)

    def test_no_log_is_refused(self) -> None:
        with self.assertRaisesRegex(opened.Refused, "left no log"):
            opened.check(Path("/nowhere/log"), RULES, [])


if __name__ == "__main__":
    unittest.main()
