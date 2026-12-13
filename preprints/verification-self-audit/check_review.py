"""Reproduce the second census and character checks in a disposable directory."""
from hashlib import sha256
from pathlib import Path
import subprocess
import json
import sys
import tempfile

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'evidence'))
import archive
from archive import require

with tempfile.TemporaryDirectory() as wd:
    work = Path(wd)
    rows = json.loads((root/'evidence/data.json').read_bytes())['original']
    pins = json.loads((root/'evidence/fixtures.json').read_bytes())['edits']
    for k, blob, offsets in archive.inputs(archive.encode(rows)):
        require(sha256(blob).hexdigest() == pins[k]['input_sha256'], k)
        (work/(k+'.json')).write_bytes(blob)
    for code in ('census.py','character.py'):
        (work/code).write_bytes((root/'review'/code).read_bytes())
        subprocess.run([sys.executable,'-I','-S','-B',code],cwd=work,
                       check=True, stdout=subprocess.PIPE, timeout=300)
    def read(key):
        return json.loads((work/(key+'.json')).read_bytes())
    c=read('census')
    require(c['total']==dict(classes=96,subgroups=11300,nirr=679),'census')
    print('From trivial subgroup:',c['total'])
    for k,rec in read('coverage').items():
        doublets = [s['cids'] for s in rec['duplicates']]
        expected = {'00':[], '01':[[24,90]], '10':[[24,90]], '11':[[24,61]]}
        require(doublets==expected[k] and rec['coverage_complete']==(k=='00'),k)
        require([x['original_cids'] for x in rec['missing_classes']]==([] if k=='00' else [[24]]),k)
        require(set(rec['metadata_disagreements'])==({'24'} if k in ['01','10'] else set()),k)
        require(rec['unique']==(c['total'] if k=='00' else dict(classes=95,subgroups=10985,nirr=674)),k)
        print(k,'unique',rec['unique'],'duplicate rows',doublets)
    r=read('character')
    require(r['transpose_identity'] and r['permanent_invariant'],'transpose')
    for key,desired in [('A',[79,83,119]),('transpose',[83,79,119])]:
        values=[r[key][i] for i in ('d_chi','d_bar_chi','permanent')]
        require(values==[[x,0] for x in desired],key)
        print(key,desired)
    require(r['leading_principal_minors']==[[x,0] for x in (3,8,21,47,47,47,47)],'minors')
    print('PASS independent implementations with shared inputs and group-theoretic reductions.')
