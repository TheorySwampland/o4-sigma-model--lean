"""Single-process Lean queue for interactive work on this unit (macOS or Linux)."""
import fcntl
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

unit = Path(__file__).resolve().parents[1]
cache = unit / 'draft/.cache'
cache.mkdir(parents=True, exist_ok=True)
os.chdir(unit / 'output')
os.environ['LEAN_NUM_THREADS'] = '1'
with (cache / 'lean.lock').open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    start = time.monotonic()
    args = sys.argv[1:]
    staged = None
    if not args:
        raise SystemExit('Specify a file path relative to output, or lake build <target>')
    if args[0] == 'lake':
        cmd = args
    else:
        pathfile = cache / 'lean.path'
        if not pathfile.exists():
            pathfile.write_bytes(subprocess.check_output(['lake','env','printenv','LEAN_PATH']))
        os.environ['LEAN_PATH'] = pathfile.read_text().strip()
        cmd = ['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        if args[0] == 'stage':
            import tree
            _, staged = args
            src = tree.stage(staged)
            out = (tree.compiled / tree.rel(staged)).with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            args = ['--root='+str(tree.staging), '-o',str(out),str(src)]
        elif args[0] == 'emit':
            args = args[1:]
            out = Path('.lake/build/lib/lean') / Path(args[0]).with_suffix('.olean')
            if '..' in out.parts or out.is_absolute():
                raise ValueError('emit needs a path inside output/')
            out.parent.mkdir(parents=True, exist_ok=True)
            cmd.extend(['-o',str(out)])
        cmd += args
    # The shared M2 has a single low-priority queue. Use only for necessary short checks.
    # Only the holder of the local lock may wait for that shared queue.
    prefix = ['/usr/bin/lockf', '-k',
              '/Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock',
              '/usr/bin/nice','-n','12','/usr/bin/env','LEAN_NUM_THREADS=1']
    prior = resource.getrusage(resource.RUSAGE_CHILDREN)
    code = subprocess.call(prefix + cmd)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (after.ru_utime - prior.ru_utime) + (after.ru_stime - prior.ru_stime)
    when = time.strftime('%FT%TZ', time.gmtime())
    with (cache / 'cpu.tsv').open('a') as usage:
        print(when, round(cpu,3), code, ' '.join(cmd), sep='\t', file=usage)
    if code == 0 and staged is not None:
        tree.record(staged)
    with (cache / 'queue.tsv').open('a') as log:
        print(when, round(time.monotonic()-start,2),
              code, ' '.join(cmd), sep='\t',file=log)
    raise SystemExit(code)
