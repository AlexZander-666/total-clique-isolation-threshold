#!/bin/bash
set -eu
umask 077
cd "$(dirname "$0")"/..
export SOURCE_DATE_EPOCH=1798358684 FORCE_SOURCE_DATE=1
export TEXMFVAR="$PWD/tmp/pdfs/texmf-var"
export TEXMFCONFIG="$PWD/tmp/pdfs/texmf-config"
export TEXMFHOME="$PWD/tmp/pdfs/texmf-home"
export TMPDIR="$PWD/tmp/pdfs"
mkdir -p logs "$TEXMFVAR" "$TEXMFCONFIG" "$TEXMFHOME" output/pdf
( cd paper
  for pass in 1 2; do
    pdflatex -interaction=nonstopmode -no-shell-escape -halt-on-error -output-directory=../tmp/pdfs threshold.tex > "../logs/pdflatex-$pass.log"
  done )
cp tmp/pdfs/threshold.pdf output/pdf/threshold.pdf
pdfinfo output/pdf/threshold.pdf | grep -E 'Title|Pages|Page size|Author'
grep -Ei 'Overfull|Underfull|Warning|output written' logs/pdflatex-2.log || true
pdftotext -layout output/pdf/threshold.pdf tmp/pdfs/threshold.txt
pdftoppm -scale-to 940 -png output/pdf/threshold.pdf tmp/pdfs/page
