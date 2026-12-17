"""Frozen reference fit and coordinate utilities for the Cartesian checks."""
import json
from pathlib import Path
import numpy as np
from joint import Choice

data = json.loads(Path(__file__).with_name('joint_fit.json').read_text())
choice = Choice(**data['choice'])
coef = np.array(data['values']['joint'])
n = choice.radial
a = coef[:2*n:2]+1j*coef[1:2*n:2]


def ramp(r,lo,hi):
    y = (r*r-lo*lo)/(hi*hi-lo*lo)
    if y<=0 or y>=1:
        return float(y>=1),0.
    logit = -1/y + 1/(1-y)
    z = np.exp(-abs(logit))
    value = (1 if logit>=0 else z)/(1+z)
    return value, z/(1+z)**2*(1/y**2+1/(1-y)**2)*2*r*r/(hi*hi-lo*lo)


def frame(x):
    n = x/np.linalg.norm(x)
    h = np.hypot(n[0],n[1])
    az = np.array([-n[1],n[0],0])/h
    return np.array([n,np.cross(az,n),az])
