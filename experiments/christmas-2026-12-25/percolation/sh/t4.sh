cd ~/percA
q(){ s=$(date +%s); timeout 500 ./subst "$@" 2>/dev/null; e=$(date +%s); echo "   $1 $2 $((e-s))s"; }
(for r in EU_r EU_q EU_s; do for s in lower upper; do q reg/$r.reg $s ode 6 0.45 0.55 0.294508; done; done)&
(for r in SS_g SS_e; do for s in lower upper; do q reg/$r.reg $s ode 6 0.5 0; done; done)&
(for r in SH_d; do for s in lower; do q reg/$r.reg $s ode 6 0.347296 0.347296 0.347296 0.347296; done; done)&
(for r in SH_d; do for s in upper; do q reg/$r.reg $s ode 6 0.347296 0.347296 0.347296 0.347296; done; done; q reg/TR_c.reg lower ode 6 .5 0;  q reg/TR_c.reg upper ode 6 .5 0)&
wait
