import math
k=2000; L=math.log(k); c=1.03883
r21 = 2*L/(k-1) + math.log(2) + c*6
r32 = 3*L/(2*k-2) + (math.log(3)/2)*k/(2*k-2) + c*7.5
r52 = 5*L/(4*k-4) + (math.log(5)/4)*k/(4*k-4) + c*8.75
# (4,3): ((k+1)/(k-1))*(log(k+1) - 1 + log(4)/3) - log k  + sigma term + psi term
r43 = ((k+1)/(k-1))*(math.log(k+1) - 1 + math.log(4)/3) - L + (math.log(2)/3)*k/(k-1) + c*28/3
for name, r in [("21",r21),("32",r32),("52",r52),("43",r43)]:
    print(name, round(r,5), math.exp(r))
print("E bound", math.exp(c), "n-ratio", math.exp(c)/(3-math.exp(c)), "m/k", math.exp(c)*(math.exp(c)/(3-math.exp(c))+1))
