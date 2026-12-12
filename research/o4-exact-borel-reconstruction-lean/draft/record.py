"""Extract the last successful local check for each distributed Lean module."""
from pathlib import Path
from hashlib import sha256
import shlex
from tree import compiled, project, local, draft, unit


def results():
    records = {}
    for line in (draft/'.cache/queue.tsv').read_text().splitlines():
        when, seconds, code, raw = line.split('\t',3)
        if code != '0':
            continue
        cmd = shlex.split(raw)
        if cmd[:2] == ['lake','build']:
            key = cmd[2]
        elif '-o' in cmd:
            out = Path(cmd[cmd.index('-o')+1])
            if not out.is_absolute():
                out = project/out
            key = '.'.join(out.relative_to(compiled).with_suffix('').parts)
        else:
            continue
        records[key] = (when,seconds)
    return records


def inventory():
    data = results()
    usage = draft/'.cache/cpu.tsv'
    cpu = {} if not usage.is_file() else dict(
        line.split('\t')[:2] for line in usage.read_text().splitlines()
    )
    lines = ['module\tutc\tseconds_including_shared_wait\tchild_cpu_seconds\tlines\tcurrent_source_sha256\tstatus']
    files = []
    for package in local:
        files.extend((project/package).rglob('*.lean'))
        root_file = project/(package+'.lean')
        if root_file.is_file():
            files.append(root_file)
    for file in sorted(files):
        relative = file.relative_to(project)
        module = '.'.join(relative.with_suffix('').parts)
        when,seconds = data.get(module,('-','-'))
        obj = (compiled/relative).with_suffix('.olean')
        status = 'checked'
        if not obj.is_file() or when=='-':
            status = 'no successful local record'
        elif file.stat().st_mtime > obj.stat().st_mtime:
            status = 'source newer than checked olean'
        lines.append('\t'.join([module,when,seconds,cpu.get(when,"-"),str(len(file.read_bytes().splitlines())),
                                sha256(file.read_bytes()).hexdigest(),status]))
    return lines


if __name__ == '__main__':
    table = inventory()
    for row in table[1:]:
        if not row.endswith('\tchecked'):
            print(row)
    print(len(table)-1,'project modules')
    (unit/'work/check/Build.tsv').write_text('\n'.join(table)+'\n')
