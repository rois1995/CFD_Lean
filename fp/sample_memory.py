#!/usr/bin/env python3
"""Sample the resident set of every process once a second; on SIGINT print the peak per command name.

The comparator runs each kernel inside a bubblewrap sandbox, so a resource report of the `lake` process does not see
the kernels. The sampler reads /proc from outside the sandbox instead.
"""
import os
import signal
import sys
import time

peak = {}


def sample():
    for pid in os.listdir("/proc"):
        if not pid.isdigit():
            continue
        try:
            with open(f"/proc/{pid}/status") as status:
                fields = dict(line.split(":", 1) for line in status if ":" in line)
            rss_kb = int(fields.get("VmRSS", "0 kB").split()[0])
            name = fields["Name"].strip()
        except (OSError, KeyError, ValueError):
            continue
        if rss_kb > peak.get(name, 0):
            peak[name] = rss_kb


def report(*_):
    print("Peak resident set by command name (sampled each second):")
    for name, rss_kb in sorted(peak.items(), key=lambda item: -item[1])[:15]:
        print(f"  {name:24s} {rss_kb / 1024 / 1024:6.2f} GB")
    sys.exit(0)


signal.signal(signal.SIGINT, report)
signal.signal(signal.SIGTERM, report)
while True:
    sample()
    time.sleep(1)
