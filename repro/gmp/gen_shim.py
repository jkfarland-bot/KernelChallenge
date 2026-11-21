"""Generate an LD_PRELOAD shim that forces the timer binary's static fat GMP onto a given cpuvec.
usage: python3 gen_shim.py <kernel-binary> <vector.txt> > shim.c
vector.txt: lines 'i name' for the 37 pointers, then 'T0..T7' 32-bit words (as dump.c prints)."""
import sys, subprocess
binp, vec = sys.argv[1], sys.argv[2]
syms = {}
for line in subprocess.run(['nm', binp], capture_output=True, text=True).stdout.splitlines():
    parts = line.split()
    if len(parts) == 3: syms[parts[2]] = int(parts[0], 16)
ptrs, ts = [], []
for line in open(vec):
    a, b = line.split()
    if a.startswith('T'): ts.append(int(b))
    else: ptrs.append(syms[b])
print('#define _GNU_SOURCE\n#include <link.h>\n#include <stdint.h>\n#include <string.h>\n#include <unistd.h>')
print('static uintptr_t base;')
print('static int cb(struct dl_phdr_info *i, size_t s, void *d){ if(!base) base=i->dlpi_addr; return 1; }')
print('static const uintptr_t P[%d]={%s};' % (len(ptrs), ','.join(hex(p) for p in ptrs)))
print('static const uint32_t T[%d]={%s};' % (len(ts), ','.join(str(t) for t in ts)))
print('__attribute__((constructor)) static void force(void){')
print('  char e[512]; ssize_t L=readlink("/proc/self/exe",e,511); if(L<7) return; e[L]=0; if(strcmp(e+L-7,"/kernel")) return;')
print('  dl_iterate_phdr(cb,0);')
print('  void (*init)(void)=(void(*)(void))(base+%s); init();' % hex(syms['__gmpn_cpuvec_init']))
print('  uintptr_t *v=(uintptr_t*)(base+%s);' % hex(syms['__gmpn_cpuvec']))
print('  for(int k=0;k<%d;k++) v[k]=base+P[k];' % len(ptrs))
print('  memcpy(v+%d,T,sizeof T);' % len(ptrs))
print('}')
