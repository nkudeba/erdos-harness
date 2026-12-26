cd ~/percA
q(){ timeout 100 ./subst "$@" 2>/dev/null | cut -c1-20 | tr '\n' ' '; echo; }
echo "SS -> Z2"; for r in SS_c SS_b; do echo $r; q reg/$r.reg lower 0.414 3 0.5 0; q reg/$r.reg upper 0.414 3 0.5 0; done
echo "SH -> TR"; for r in SH_a SH_b SH_e; do echo $r; q reg/$r.reg lower 0.434 3 0.3473 0.3473 0.3473 0.3473; q reg/$r.reg upper 0.434 3 0.3473 0.3473 0.3473 0.3473; done
echo "ET -> TR"; for r in ET_0 ET_b ET_g ET_h; do echo $r; q reg/$r.reg lower 0.42 3 0.3473 0.3473 0.3473 0.3473;  q reg/$r.reg upper 0.42 3 0.3473 0.3473 0.3473 0.3473; done
echo "ET -> iso h=.45"; for r in ET_0 ET_b ET_g ET_h; do echo $r; q reg/$r.reg lower 0.42 3 0.45 0.55 0.29451 0;  q reg/$r.reg upper 0.42 3 0.45 0.55 0.29451 0; done
