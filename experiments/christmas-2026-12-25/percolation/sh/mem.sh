ps aux | grep subst2 | grep -v grep | awk '{print $3,$4,$6/1e6,$10,$12,$13}'; free -m | head -2; uptime
