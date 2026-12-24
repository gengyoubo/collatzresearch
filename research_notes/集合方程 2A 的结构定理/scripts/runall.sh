cd /c/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/se2
for k in 0 1 2 3 4 5 6 7; do lo=$((1+250*k)); hi=$((250*k+249)); [ $k = 7 ] && hi=2001; ./cycall 3 $lo $hi 1000000 > out/a3_$k.txt & done
for g in 0 1 2 3 4 5 6 7; do (
  i=0; for a in 5 7 9 11 13 15 17 19 21 23 25 27 29 31 33 35 37 39 41 43 45 47 49 51 53 55 57 59 61 63 181; do
    if [ $((i%8)) = $g ]; then ./cycall $a 1 99 1000000 > out/a${a}.txt; fi; i=$((i+1)); done ) & done
wait
echo done
