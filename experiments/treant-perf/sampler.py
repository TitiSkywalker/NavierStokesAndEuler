"""Every 30 s: cores used by the pipeline's process tree (CPU-time delta of root + live descendants,
incl. reaped children's cutime/cstime), machine busy %, and the pipeline's current step."""
import os, sys, time, re
root = int(sys.argv[1]); out = sys.argv[2]; log = sys.argv[3]
HZ = os.sysconf("SC_CLK_TCK")
def stat(pid):
    try:
        s = open(f"/proc/{pid}/stat").read()
    except OSError:
        return None
    f = s[s.rfind(")") + 2:].split()
    return int(f[1]), sum(int(x) for x in f[11:15])  # ppid, utime+stime+cutime+cstime
def tree_cpu():
    kids, cpu = {}, {}
    for d in os.listdir("/proc"):
        if d.isdigit():
            r = stat(int(d))
            if r:
                kids.setdefault(r[0], []).append(int(d)); cpu[int(d)] = r[1]
    tot, n, st = 0, 0, [root]
    while st:
        p = st.pop(); tot += cpu.get(p, 0); n += 1; st.extend(kids.get(p, []))
    return tot, n
def machine():
    f = [int(x) for x in open("/proc/stat").readline().split()[1:9]]
    return sum(f), f[3] + f[4]
step = ""
pc, _ = tree_cpu(); pm = machine(); pt = time.time()
with open(out, "a") as o:
    while os.path.exists(f"/proc/{root}"):
        time.sleep(30)
        c, n = tree_cpu(); m = machine(); t = time.time()
        try:
            for line in open(log, errors="replace"):
                mm = re.search(r"== (\S+) \(step (\d+)", line)
                if mm: step = f"{mm.group(2)}:{mm.group(1)}"
        except OSError:
            pass
        cores = max(0, c - pc) / HZ / (t - pt)
        busy = 100 * (1 - (m[1] - pm[1]) / max(1, m[0] - pm[0]))
        o.write(f"{time.strftime('%H:%M:%S')}\t{step}\t{cores:.1f}\t{busy:.1f}\t{n}\t{os.getloadavg()[0]:.0f}\n"); o.flush()
        pc, pm, pt = c, m, t
