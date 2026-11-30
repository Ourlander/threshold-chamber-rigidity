# Computational supplement

Historical scripts and logs from the review and proof-completion stages. These have not been freshly rerun for the release candidate. Install Python 3.10+ and NumPy, SciPy, SymPy (`python -m pip install -r requirements.txt`). Run from this directory without `-O` (assertions are used).

```
python check_dummy_series.py
python verify_reconstruction.py
python check_order_certificates.py
python independent_v6_check.py
python certify.py
python fifo_check.py
python check_accessibility.py
python check_end_to_end.py
python weighted_audit.py
```

`inverse_from_prefix.py` provides the decoder used by `check_end_to_end.py`. `check_order_certificates.py` shares the recursive generator in `verify_reconstruction.py`. The truth-table routines use LP to find witnesses and check integer certificates. The weighted direct counter uses the theoretically derived support bound. Finite experiments are not proofs of universal assertions. Historical logs are in `logs/`; compare new outputs rather than overwriting historical evidence. The historical dependency versions were not pinned.
