"""Load the immutable upstream source used by the CKN fidelity checks in memory."""
from functools import lru_cache
import hashlib
import re
from urllib.error import URLError
from urllib.request import urlopen

URL = (
    'https://raw.githubusercontent.com/scottnarmstrong/CaffarelliKohnNirenberg/'
    'c26903f8e38b7b5a4594c80892e51b0599e8fd82/comparators/Challenge.lean'
)
SHA256 = '7cf586519768cacc3492a4ed1f13a6a79559b0a48a5565567d67ba870606522a'
# Both the original and renderer fixture have placeholder proofs; whitespace
# before `by sorry` differs. The pinned digest fixes the declaration boundaries.
THEOREM = re.compile(r'^theorem (\w+)(.*?) :=\s*by\s+sorry\b', re.M | re.S)


@lru_cache(maxsize=1)
def load_reference():
    try:
        with urlopen(URL, timeout=20) as response:
            contents = response.read()
    except (URLError, OSError) as error:
        raise RuntimeError(
            f'Cannot fetch the pinned CKN reference for fidelity checks: {URL}. '
            'Network access is required; the checks have not been skipped.'
        ) from error
    digest = hashlib.sha256(contents).hexdigest()
    if digest != SHA256:
        raise RuntimeError(f'Pinned CKN reference digest mismatch: expected {SHA256}, got {digest}')
    return contents.decode('utf-8')


def theorem_signatures(source):
    signatures = THEOREM.findall(source)
    if len(signatures) != 3:
        raise AssertionError('Reference theorem selection changed')
    return signatures
