# Experimental offline settings controls, including both optimized Python refusals.
check:
    cd ../../.. && python3 -B ci/language_coverage/supplemental/test_settings.py -v 2>&1

# Experimental. Paths relative to repo root. Pass REVISION --trace PACKET PINS --rank PACKET PINS.
[positional-arguments]
join revision +packets:
    cd ../../.. && python3 -B ci/language_coverage/supplemental/settings.py "$@"
