#!/bin/bash
# waitrun.sh marker cmd... : wait until campaign.log has the line "CAMPAIGN DONE <marker>", then run cmd
m=$1; shift
until grep -q "CAMPAIGN DONE $m" campaign.log; do sleep 5; done
"$@"
