import json;a=json.load(open('../vert_2.json'));b=json.load(open('../vert_1.json'))
json.dump([b[0],b[1],a[0],a[4],a[5],a[6]],open('T18.json','w'))
