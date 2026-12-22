from math import isqrt


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def run(initial, gap, word):
    section = [initial, initial+gap]
    for j in range(initial*len(word)):
        section.append(2*section[-1]-section[-2]+word[j % len(word)])
    return section


for first, gap, word in ((5,2,(4,)), (11,2,(2,-2)), (2,1,(1,))):
    vals = run(first,gap,word)
    i = first*len(word)
    actual = tuple(vals[j+2]-2*vals[j+1]+vals[j] for j in range(i))
    assert actual == word*first
    print("initial",first,"word",word,"boundary index",i,"value",vals[i],
          "remainder",vals[i]%first,"earliest composite",
          next((j for j in range(i+1) if not prime(vals[j])),None))
    if first == 5:
        assert all(prime(n) for n in vals[:i]) and not prime(vals[i])
    elif first == 11:
        assert vals[i] % first == 0
    else:
        assert vals[i] == 5 and prime(vals[i])
