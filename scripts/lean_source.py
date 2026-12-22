"""Comment removal for source inventories, preserving original line numbers.

This is bookkeeping, not a Lean parser or proof checker. The generated
names must still be accepted and printed by the pinned Lean compiler.
"""


def strip_comments(source):
    result = list(source)
    depth = 0
    quoted = False
    escaped = False
    i = 0
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == '/-':
                result[i:i + 2] = '  '
                depth += 1
                i += 2
            elif pair == '-/':
                result[i:i + 2] = '  '
                depth -= 1
                i += 2
            else:
                if source[i] not in '\r\n':
                    result[i] = ' '
                i += 1
        elif quoted:
            if escaped:
                escaped = False
            elif source[i] == '\\':
                escaped = True
            elif source[i] == '"':
                quoted = False
            i += 1
        elif pair == '/-':
            result[i:i + 2] = '  '
            depth = 1
            i += 2
        elif pair == '--':
            while i < len(source) and source[i] not in '\r\n':
                result[i] = ' '
                i += 1
        else:
            if source[i] == '"':
                quoted = True
            i += 1
    if depth:
        raise ValueError('Unclosed Lean block comment in inventory source')
    return ''.join(result)
