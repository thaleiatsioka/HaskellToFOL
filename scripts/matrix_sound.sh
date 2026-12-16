cd /home/claude/haskelltofol
python3 scripts/matrix_run.py results/matrix_sound --true-pairs --limit 5 --bench isabelle,hts --guards cond --configs vampire
python3 scripts/matrix_run.py results/matrix_sound --true-pairs --limit 5 --bench hts_int --intenc axioms --guards cond --configs vampire
python3 scripts/matrix_run.py results/matrix_sound --true-pairs --limit 5 --bench hts_int --intenc builtin --guards aux,cond --configs vampire
echo ALLDONE
