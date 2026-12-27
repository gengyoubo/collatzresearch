#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
using namespace std;
// Exploratory search. All reported candidates require exact integer verification.
const int M=387420489; // 3^18
int p[6561];
int n,r;
double mult;
struct Point{ double x; int rem; };
double evaluate(const string &w,double threshold,double &best){
    double x=0; int a=0;
    for(char c:w){
        if(c=='1'){x=1.5*x+0.5; a=3*a+1;}
        else x*=0.5;
        a=((a+(a%2)*M)/2)%M;
    }
    x*=mult;
    Point even[1024],odd[1024];int ne=0,no=0;
    for(char c:w){
        if(c=='1'){odd[no++]={x,a};x=1.5*x+0.5; a=3*a+1;}
        else{even[ne++]={x,a};x*=0.5;}
        a=((a+(a%2)*M)/2)%M;
    }
    double cost=0;
    best=1e100;
    for(int i=0;i<no;i++)for(int j=0;j<ne;j++){
        int dif=abs(odd[i].rem-even[j].rem);
        int m=p[dif%6561];
        if(m==6561){if(dif==0)m=M;else while(dif%(m*3)==0)m*=3;}
        double d=fabs(odd[i].x-even[j].x);
        best=min(best,d/m);
        if(d<threshold*m){double loss=1-d/(threshold*m);cost+=0.12+loss+loss*loss;}
    }
    return cost;
}
int main(int argc,char**argv){
    if(argc!=6)return 1;
    n=atoi(argv[1]);r=atoi(argv[2]);int rounds=atoi(argv[3]);int steps=atoi(argv[4]);mt19937 eng(atoi(argv[5]));
    if(n>1024 || r<18 || n<=r || n*log(2)<=r*log(3))return 2;
    mult=1/(1-exp(r*log(3)-n*log(2)));
    p[0]=6561;
    for(int i=1;i<6561;i++){p[i]=1;while(i%(p[i]*3)==0)p[i]*=3;}
    double peak=0,minimum=1e100;
    for(int round=0;round<rounds;round++){
        string cur=string(r,'1')+string(n-r,'0');
        shuffle(cur.begin(),cur.end(),eng);
        double level=(round%4==0?.82:1.05);
        double curMin,curCost=evaluate(cur,level,curMin);
        for(int step=0;step<steps;step++){
            string next=cur;
            int i=eng()%n,j=eng()%n;
            if(i>j)swap(i,j);
            if(i==j)continue;
            switch(eng()%6){
            case 0:reverse(next.begin()+i,next.begin()+j+1);break;
            case 1:rotate(next.begin()+i,next.begin()+i+1,next.begin()+j+1);break;
            case 2:rotate(next.begin()+i,next.begin()+j,next.begin()+j+1);break;
            case 3:rotate(next.begin()+i,next.begin()+i+1+eng()%(j-i),next.begin()+j+1);break;
            default:swap(next[i],next[j]);
            }
            if(next==cur)continue;
            double t,score=evaluate(next,level,t);
            if(t>peak || (score<minimum && level>1)){
                if(t>peak)peak=t;
                if(level>1)minimum=min(minimum,score);
                printf("%.9f %.9f %s\n",t,score,next.c_str()); fflush(stdout);
                if(peak>1.00000001)return 0;
            }
            double temp=.008+1.4*pow(1.-double(step)/steps,3.);
            if(score-curCost+0.8*(curMin-t)<temp*(-log((eng()+1.)/4294967297.))){
                curCost=score;curMin=t;cur=next;
            }
        }
    }
}
