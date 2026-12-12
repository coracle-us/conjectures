"""Signed trace of an ordered Pauli product in the manuscript convention."""

def sign_word(word):
    # Ordered single-qubit product, tracked by its action on |0>.
    index = exponent = 0
    for w in reversed(word):
        if w=="Z":
            exponent+=2*index
        else:
            exponent+=(w=="Y")*(1+2*index)
            index^=1
    if index or ((word.count("X")+word.count("Y"))%2 or
                 (word.count("Y")+word.count("Z"))%2):
        return 0
    return (1,0,-1,0)[(exponent-len(word)%2)%4]
