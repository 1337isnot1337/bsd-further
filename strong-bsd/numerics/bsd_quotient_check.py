import cypari2
pari = cypari2.Pari()
pari.allocatemem(3*10**9)
pari.set_real_precision(115)
pari("f(a,r)={my(E=ellinit(a),rk=ellrank(E),sat=ellsaturation(E,rk[4],300),R=matdet(ellheightmatrix(E,sat)),Lr=lfun(E,1,r)/r!,b=ellbsd(E),M=Lr/(b*R));[rk[1],rk[2],ellanalyticrank(E)[1],elltors(E)[1],precision(abs(M-1),19)]}")
for a,r in [([0,1,1,-2,0],2),([1,0,0,0,1],2),([1,-1,0,-4,4],2),([1,1,1,-15,16],2),([1,0,0,-4,3],2),([0,0,1,-7,6],3)]:
    print(a, r, pari("f")(a,r), flush=True)
