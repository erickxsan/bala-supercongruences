from certificate import certify

for p, last in [(7,5),(11,4),(13,3),(17,3),(19,3),(23,3),
                (29,2),(31,2),(37,2),(41,2),(43,2),(47,2)]:
    for s in range(last+1):
        certify(p,s)

