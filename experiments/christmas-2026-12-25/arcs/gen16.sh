#!/bin/bash
cd ~/arcsC
python3 groups.py 16 prob16 60 1 > gen16.log 2>&1
echo GENDONE >> gen16.log
