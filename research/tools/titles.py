"""A title such as "over F_q" shows a small low q on a page, and plain Fq where only plain text fits."""
import re
from html import escape

LOW = re.compile(r'\b([A-Z])_(\w)\b')


def html(title):
    return LOW.sub(r'\1<sub>\2</sub>', escape(title))


def text(title):
    return LOW.sub(r'\1\2', title)
