#!/usr/bin/env python3
"""Check one Lean file again and again while it is being written, from the first changed command on.

    leanloop.py FILE [--limit SECONDS] [--step SECONDS]    check FILE as it is now; prints Lean's messages as they come
    leanloop.py --stop [FOLDER]                            end the server of the package here, or of FOLDER's

It needs elan (`lake` and `lean` on the path) and Python 3.8, on Linux or macOS, and may be called from anywhere in a Lake package. The first call for a file loads its imports; later calls keep them, and all that stands before the change. The server behind it, Lean's own (`lake serve`), ends after 30 idle minutes.

**Imports are Lake's.** Before each check `lake build` brings the file's imports up to date, printing what it builds, so a change in one of them costs the build of each file between. An import with an error ends the check there.

**The last line** is the answer, the exit code beside it:

    no errors (0)    no error among Lean's messages on the file as it is, on its imports as they are, and nothing declared in it rests on `sorry`, its own or an import's
    SORRY (1)        no error, but the declarations named rest on `sorry`
    errors (1)       in the file or in an import
    NOT JUDGED (2)   something changed while Lean was at work, or Lean did not answer the tool's question; ask again
    STOPPED (124)    after 300 s in all (`--limit`), or 60 s without progress (`--step`), with the place Lean was at

The tool asks its question by a command put after the file's last line. Before it says `no errors` it reads again the file, the files that the file names in a string (`include_str "kernel.ptx"`), the records of what Lake built and the package's settings, and compares them with what they were before the check. It cannot see a file that is read under a name put together by a program. While it runs, no other build should run in the same package. The answer is a help in writing: what counts is `lake build` and `#print axioms`.
"""
import argparse, fcntl, hashlib, itertools, json, os, re, shutil, signal, socket, socketserver, subprocess, sys, threading, time, traceback
from pathlib import Path

IDLE, OPEN = 1800, 4     # seconds; files kept open
SOCKET, LOCK, LOG = '.lake/leanloop.sock', '.lake/leanloop.lock', '.lake/leanloop.log'     # in the package's folder

# Put after the file's last line: where Lean takes the question to begin, and which of the file's declarations use `sorry`, or something imported that rests on it.
QUESTION = '''

run_cmd do
  let env := (← _root_.Lean.MonadEnv.getEnv).checked.get
  let mut known : _root_.Lean.NameMap Bool := {}
  let mut bad : Array _root_.Lean.Name := #[]
  for (n, c) in env.constants.foldStage2 (fun l n c => (n, c) :: l) [] do
    let mut rests := false
    for u in c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if u == ``sorryAx then rests := true
      else if (env.getModuleIdxFor? u).isSome then
        let b ← match known.find? u with
          | some b => pure b
          | none => pure ((← _root_.Lean.collectAxioms u).contains ``sorryAx)
        known := known.insert u b
        rests := rests || b
    if rests then bad := bad.push n
  _root_.Lean.logInfo m!"%s {(← read).cmdPos.byteIdx} {bad.toList}"
'''
IMPORT = re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)', re.M)
STRING = re.compile(r'"([^"\\\n]+\.\w+)"')
DECLARES = re.compile(r'^(?:@\[.*?\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*(theorem|lemma|def|instance|abbrev|example|structure|class|inductive)\b\s*([^\s:({\[]*)')


def package(at):
    for d in [at, *at.parents]:
        if (d / 'lakefile.toml').is_file() or (d / 'lakefile.lean').is_file(): return d
    sys.exit('leanloop: no lakefile above %s' % at)


def digest(p):
    try: return hashlib.sha256(p.read_bytes()).hexdigest()
    except OSError: return None


def place(rows, line):
    """The declaration that a line stands in."""
    for i in range(min(line, len(rows)) - 1, -1, -1):
        if m := DECLARES.match(rows[i]): return 'line %d of %d, %s' % (line, len(rows), ('%s %s' % m.groups()).strip())
    return 'line %d of %d' % (line, len(rows))


class Stop(Exception):
    """The answer, where there is no more to do."""


class Server:
    """`lake serve` on one package, and what it last said of each open file. The process stands in the package's folder."""
    def __init__(self, root):
        self.root, self.files, self.count = root, {}, itertools.count(1)
        self.sending, self.said, self.turn = threading.Lock(), threading.Condition(), threading.Lock()
        self.p = subprocess.Popen(['lake', 'serve'], cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE, start_new_session=True)     # what it says of its own goes to the log
        threading.Thread(target=self.read, daemon=True).start()
        self.send('initialize', {'processId': os.getpid(), 'rootUri': root.as_uri(), 'capabilities': {}}, 0); self.send('initialized', {})

    def send(self, method, params, id=None):
        b = json.dumps(dict({'jsonrpc': '2.0', 'method': method, 'params': params}, **({} if id is None else {'id': id}))).encode()
        with self.sending: self.p.stdin.write(b'Content-Length: %d\r\n\r\n' % len(b) + b); self.p.stdin.flush()

    def read(self):
        while True:
            n = 0
            while (l := self.p.stdout.readline()) not in (b'\r\n', b''):
                if l.lower().startswith(b'content-length'): n = int(l.split(b':')[1])
            if not n: self.end()     # Lean's server is gone
            m = json.loads(self.p.stdout.read(n)); a = m.get('params') or {}
            with self.said:
                if m.get('method') == 'textDocument/publishDiagnostics' and (f := self.files.get(a['uri'])) and a.get('version') == f['version']: f['says'] = a['diagnostics']
                elif m.get('method') == '$/lean/fileProgress' and (f := self.files.get(a['textDocument']['uri'])): f['at'] = [r['range']['start']['line'] + 1 for r in a['processing']]
                elif 'method' not in m and isinstance(m.get('id'), str) and (f := self.files.get(m['id'].split(' ', 1)[1])): f['done'] = 'again' if 'error' in m else m['id']     # an error: the file's process began anew, as it does for new imports
                self.said.notify_all()

    def end(self):
        Path(SOCKET).unlink(missing_ok=True); left = self.processes()
        for kill, pid in [(os.killpg, self.p.pid)] + [(os.kill, x) for x in left]:
            try: kill(pid, signal.SIGTERM)
            except OSError: pass
        os._exit(0)

    def processes(self, uri=''):
        """The processes of open files, or of one: children of Lean's server, which is this `lake serve`'s child."""
        rows = [l.split(None, 2) for l in subprocess.run(['ps', '-A', '-o', 'pid=,ppid=,args='], capture_output=True, text=True).stdout.splitlines()]
        lean = {r[0] for r in rows if r[1] == str(self.p.pid)}; rows = [r for r in rows if len(r) == 3]
        return [int(r[0]) for r in rows if r[1] in lean and '--worker' in r[2] and r[2].endswith(uri)] if lean else []

    def close(self, uri):
        """Ends the file's process, also where a step in it hears nothing."""
        self.files.pop(uri, None); self.send('textDocument/didClose', {'textDocument': {'uri': uri}})
        for wait in (0.5, 1, 2):
            time.sleep(wait)
            if not (left := self.processes(uri)): return
        for pid in left:
            try: os.kill(pid, signal.SIGKILL)
            except OSError: pass

    def own(self, text):
        """The package's own modules that a text imports."""
        return [m for m in IMPORT.findall(text) if (self.root / (m.replace('.', '/') + '.lean')).is_file()]

    def state(self, path, text):
        """What the answer on a text hangs on: the package's settings, what Lake recorded of the imports (each record's hash covers all that stands behind it) and of compiled libraries, and the files that the text names."""
        lib = self.root / '.lake/build/lib'; own = [lib / 'lean' / (m.replace('.', '/') + x) for m in self.own(text) for x in ('.trace', '.olean')]
        named = [d / x for x in sorted(set(STRING.findall(text))) for d in (path.parent, self.root)]
        return {str(p): digest(p) for p in [self.root / x for x in ('lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain')] + own + sorted(lib.glob('*.trace')) + named}

    def behind(self, text):
        """The package's own modules behind a text, each with its text."""
        seen, todo = {}, self.own(text)
        while todo:
            if (m := todo.pop()) not in seen: seen[m] = (self.root / (m.replace('.', '/') + '.lean')).read_text(); todo += self.own(seen[m])
        return seen

    def unseen(self, behind):
        """An module among these that names a file which changed after it was built, where the lakefile does not name the module, and so Lake does not know."""
        lakefile = ''.join(p.read_text() for x in ('lakefile.toml', 'lakefile.lean') if (p := self.root / x).is_file())
        for m, t in behind.items():
            olean = self.root / '.lake/build/lib/lean' / (m.replace('.', '/') + '.olean')
            for x in STRING.findall(t):
                p = (self.root / (m.replace('.', '/') + '.lean')).parent / x
                if p.is_file() and olean.is_file() and p.stat().st_mtime > olean.stat().st_mtime and '"%s"' % m not in lakefile: return m, x
        return None

    def build(self, text, say, end):
        """Lake builds the imports."""
        own = self.own(text)
        if not own: return
        p = subprocess.Popen(['lake', 'build', *own], cwd=self.root, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace', start_new_session=True)
        late = threading.Timer(max(1, end - time.time()), lambda: os.killpg(p.pid, signal.SIGTERM)); late.start(); quiet = False
        try:
            for l in p.stdout:     # what was built now, and errors whole; not the warnings of files that stand
                if re.match(r'\S+ \[\d+/\d+\]', l): quiet = 'Built' not in l and '✖' not in l
                elif re.match(r'(warning|info):', l): quiet = True
                elif re.match(r'error:', l): quiet = False
                if not quiet and l.strip() and not l.startswith(('trace:', 'Build completed')): say(l.rstrip())
            p.wait()
        finally: late.cancel()
        if time.time() >= end: raise Stop('STOPPED after the limit, in the build of the imports', 124)
        if p.returncode: raise Stop('errors in the imports, or Lake could not build them', 1)

    def check(self, path, limit, step, say):
        """What Lean says of the file; the last word, and an exit code."""
        start = time.time(); end = start + limit; uri = path.as_uri(); rel = str(path.relative_to(self.root))
        text = path.read_bytes().decode()
        if '\r' in text: raise Stop('NOT JUDGED: the file has carriage returns', 2)
        behind = self.behind(text); self.build(text, say, end)     # read before Lake reads them: an edit after this is seen at the end
        if x := self.unseen(behind): raise Stop('NOT JUDGED: %s reads %s, which changed after it was built, and Lake does not know: name the module in the lakefile, under `Texts`' % x, 2)
        state = self.state(path, text); rows = text.split('\n'); f = self.files.pop(uri, None)
        if f and f['state'] != state: self.close(uri); f = None
        if f and f['text'] == text and not f['stopped']: self.files[uri] = f     # the same again, or whoever asked is gone
        else:
            word = 'leanloop' + os.urandom(6).hex(); v = next(self.count); asked = text + QUESTION % word; old = f
            with self.said: f = self.files[uri] = {'state': state, 'version': v, 'at': [], 'done': None, 'says': [], 'text': text, 'word': word, 'stopped': False}
            if old: self.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': v}, 'contentChanges': [{'text': asked}]})
            else: self.send('textDocument/didOpen', {'textDocument': {'uri': uri, 'languageId': 'lean', 'version': v, 'text': asked}, 'dependencyBuildMode': 'never'})
            self.send('textDocument/waitForDiagnostics', {'uri': uri, 'version': v}, '%d %s' % (v, uri))
        for u in list(self.files)[:-OPEN]: self.close(u)
        ask, word, told, moved, spoke = '%d %s' % (f['version'], uri), f['word'], set(), (time.time(), None), time.time()
        while True:
            with self.said:
                if f['done'] is None: self.said.wait(0.5)
                done, says, at = f['done'], list(f['says']), [x for x in f['at'] if x <= len(rows)]
                if done == 'again': f['done'] = None
            if done == 'again': time.sleep(0.3); self.send('textDocument/waitForDiagnostics', {'uri': uri, 'version': f['version']}, ask); continue
            for d in says:
                k = json.dumps([d.get('fullRange', d['range']), d['message']]); p, s = d['range']['start'], d.get('severity', 1)
                if k in told or word in d['message'] or s > 1 and ('This linter can be disabled with' in d['message'] or p['line'] == 0 and d['message'].startswith('warning: ')): continue     # the second: Lake's old warnings on the imports
                told.add(k); spoke = time.time(); say('%s:%s: %s: %s' % (rel, '%d:%d' % (p['line'] + 1, p['character']) if p['line'] < len(rows) else 'end', {1: 'error', 2: 'warning'}.get(s, 'info'), d['message']))
            if done == ask: break
            now = time.time(); here = place(rows, min(at)) if at and min(at) > 1 else 'the imports'
            if moved[1] != (at, len(says)): moved = now, (at, len(says))
            if now - spoke > 20: say('%d s so far: %s' % (now - start, here)); spoke = now
            if now > end or now - moved[0] > step:
                f['stopped'] = True; self.close(uri); raise Stop('STOPPED after %d s, %s, at %s' % (now - start, 'the limit' if now > end else '%d s without progress' % step, here), 124)
        took = 'in %.1f s' % (time.time() - start); answer = [d['message'].split(word, 1)[1].strip() for d in says if word in d['message'] and d.get('severity', 1) == 3]
        if any(d.get('severity', 1) == 1 for d in says): raise Stop('errors ' + took, 1)
        if len(answer) != 1: raise Stop('NOT JUDGED %s: Lean did not say whether the file rests on sorry (does it import anything of Lean\'s?)' % took, 2)
        at, sorry = answer[0].split(' ', 1)
        if int(at) != len(text.encode()) + 2: raise Stop('NOT JUDGED %s: the last command goes on past the end of the file' % took, 2)
        if path.read_bytes().decode() != text or self.state(path, text) != state or self.behind(text) != behind or self.unseen(behind): raise Stop('NOT JUDGED %s: the file, an import or a file that it reads changed meanwhile; ask again' % took, 2)
        raise Stop('no errors ' + took, 0) if sorry == '[]' else Stop('SORRY %s, used by %s' % (took, sorry), 1)


def serve(root):
    os.chdir(root); lock = open(LOCK, 'w')
    try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError: return     # another call's server was first
    server, last = Server(root), [time.time()]

    class Ask(socketserver.StreamRequestHandler):
        def handle(self):
            q = json.loads(self.rfile.readline())
            if q.get('stop'): server.end()

            def say(t):     # to one who has gone, nothing: the check goes on, and the next call for the same text joins it
                try: self.wfile.write((json.dumps(t) + '\n').encode()); self.wfile.flush()
                except OSError: pass
            if server.turn.locked(): say('waiting for another check')
            with server.turn:     # one at a time
                last[0] = float('inf')
                try: server.check(Path(q['file']), q['limit'], q['step'], say)
                except Stop as s: say(s.args[0]); say(s.args[1])
                except Exception: say('NOT JUDGED: the tool failed: ' + traceback.format_exc()); say(2)
                finally: last[0] = time.time()

    class Many(socketserver.ThreadingMixIn, socketserver.UnixStreamServer): daemon_threads = True
    Path(SOCKET).unlink(missing_ok=True); os.umask(0o077); many = Many(SOCKET, Ask); threading.Thread(target=many.serve_forever, daemon=True).start()
    while time.time() - last[0] < IDLE: time.sleep(5)
    server.end()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('file', nargs='?'); p.add_argument('--limit', type=int, default=300); p.add_argument('--step', type=int, default=60); p.add_argument('--stop', action='store_true'); p.add_argument('--serve', action='store_true', help=argparse.SUPPRESS); a = p.parse_args()
    if not a.file and not a.stop: p.error('a file or --stop')
    file = Path(a.file or '.').resolve(); root = package(file if file.is_dir() else file.parent)
    if a.serve: return serve(root)
    if not a.stop and (not file.is_file() or file.suffix != '.lean'): p.error('no Lean file: %s' % file)
    if not shutil.which('lake'): sys.exit('leanloop: no `lake` on the path; install elan (https://github.com/leanprover/elan)')
    os.chdir(root); Path('.lake').mkdir(exist_ok=True)     # a socket's name must be short, so it is named from here
    s, r = socket.socket(socket.AF_UNIX), None
    for i in range(120):
        try: s.connect(SOCKET); break
        except OSError:
            if a.stop: print('no server is running'); return 0
            if i == 0:
                print("starting Lean's server for this package", flush=True)
                with open(LOG, 'w') as log: subprocess.Popen([sys.executable, os.path.abspath(ME), str(file), '--serve'], start_new_session=True, stdin=subprocess.DEVNULL, stdout=log, stderr=log)
            time.sleep(0.25)
    else: sys.exit('leanloop: the server did not start; see %s' % (root / LOG))
    s.sendall((json.dumps({'stop': 1} if a.stop else {'file': str(file), 'limit': a.limit, 'step': a.step}) + '\n').encode())
    for l in s.makefile():
        r = json.loads(l)
        if isinstance(r, str): print(r, flush=True)
    if a.stop: return 0
    if not isinstance(r, int): print('NOT JUDGED: the server ended'); return 2
    return r


ME = os.path.abspath(__file__)
if __name__ == '__main__': sys.exit(main())
