#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int N = 12;
struct P { int x, y, z; };
int id(P p) { return (p.x * N + p.y) * N + p.z; }

std::vector<P> readPoints(const std::string& path) {
  std::ifstream in(path);
  std::vector<P> v;
  std::string line;
  while (std::getline(in, line)) {
    std::istringstream s(line);
    P p{};
    if (s >> p.x >> p.y >> p.z) v.push_back(p);
  }
  if (!in && v.empty()) throw std::runtime_error("cannot read candidate");
  return v;
}

struct State {
  std::vector<P> points;
  std::vector<int> load = std::vector<int>(N * N * N, 0);
  std::vector<unsigned char> used = std::vector<unsigned char>(N * N * N, 0);
  void mark(P p, P q) {
    int dx = q.x-p.x, dy=q.y-p.y, dz=q.z-p.z;
    int g=std::gcd(std::gcd(std::abs(dx),std::abs(dy)),std::abs(dz));
    dx/=g; dy/=g; dz/=g;
    while (p.x-dx>=0 && p.x-dx<N && p.y-dy>=0 && p.y-dy<N && p.z-dz>=0 && p.z-dz<N) {
      p.x-=dx; p.y-=dy; p.z-=dz;
    }
    while (p.x>=0 && p.x<N && p.y>=0 && p.y<N && p.z>=0 && p.z<N) {
      ++load[id(p)]; p.x+=dx; p.y+=dy; p.z+=dz;
    }
  }
  bool add(P p) {
    if (used[id(p)] || load[id(p)]) return false;
    for (P q:points) mark(p,q);
    points.push_back(p); used[id(p)]=1; return true;
  }
  void refill(std::mt19937_64& rng) {
    std::vector<P> free;
    for (;;) {
      free.clear();
      for (int x=0;x<N;++x) for(int y=0;y<N;++y) for(int z=0;z<N;++z) {
        P p{x,y,z}; if(!used[id(p)] && !load[id(p)]) free.push_back(p);
      }
      if(free.empty()) return;
      std::shuffle(free.begin(),free.end(),rng);
      add(free.front());
    }
  }
};

void audit(const std::vector<P>& v) {
  std::vector<unsigned char> seen(N*N*N,0);
  for(P p:v) {
    if(p.x<0||p.x>=N||p.y<0||p.y>=N||p.z<0||p.z>=N||seen[id(p)]++)
      throw std::runtime_error("out-of-range or duplicate point");
  }
  for(size_t i=0;i<v.size();++i) for(size_t j=i+1;j<v.size();++j) for(size_t k=j+1;k<v.size();++k) {
    int ax=v[j].x-v[i].x, ay=v[j].y-v[i].y, az=v[j].z-v[i].z;
    int bx=v[k].x-v[i].x, by=v[k].y-v[i].y, bz=v[k].z-v[i].z;
    if(ay*bz-az*by==0 && az*bx-ax*bz==0 && ax*by-ay*bx==0)
      throw std::runtime_error("all-triples exact audit failed");
  }
}
}

int main(int argc,char**argv) {
  const int iterations=argc>1?std::stoi(argv[1]):1000000;
  const uint64_t seed=argc>2?std::stoull(argv[2]):2026120201ULL;
  std::mt19937_64 rng(seed);
  std::cout<<"START iterations="<<iterations<<" seed="<<seed<<'\n'<<std::flush;
  const std::string start_path=argc>3?argv[3]:"research/cube_no3_n12_best_167.txt";
  auto best=readPoints(start_path); audit(best);
  std::cout<<"START_SET points="<<best.size()<<" file="<<start_path<<'\n'<<std::flush;
  auto current=best;
  int high=static_cast<int>(best.size());
  for(int it=1;it<=iterations;++it) {
    std::uniform_int_distribution<int> ruinDist(10,100);
    int ruin=std::min(ruinDist(rng),static_cast<int>(current.size())-1);
    std::vector<int> idx(current.size()); std::iota(idx.begin(),idx.end(),0);
    std::shuffle(idx.begin(),idx.end(),rng);
    std::vector<unsigned char> remove(current.size(),0);
    for(int i=0;i<ruin;++i) remove[idx[i]]=1;
    State s;
    for(size_t i=0;i<current.size();++i) if(!remove[i] && !s.add(current[i]))
      throw std::runtime_error("retained set unexpectedly invalid");
    s.refill(rng);
    int score=static_cast<int>(s.points.size());
    if(score>high) {
      audit(s.points); high=score; best=s.points;
      std::string filename="research/cube_no3_n12_best_"+std::to_string(high);
      if(seed!=2026120201ULL) filename+="_seed_"+std::to_string(seed);
      std::ofstream out(filename+".txt");
      for(P p:best) out<<p.x<<' '<<p.y<<' '<<p.z<<'\n';
      std::cout<<"NEW iteration="<<it<<" points="<<high<<" ruin="<<ruin<<" exact_audit=PASS output="<<filename<<".txt\n"<<std::flush;
    }
    double temp=3.5;
    double prob=std::exp((score-static_cast<int>(current.size()))/temp);
    std::uniform_real_distribution<double> u(0.0,1.0);
    if(score>=static_cast<int>(current.size()) || u(rng)<prob) current=std::move(s.points);
    if(it%100000==0) std::cout<<"PROGRESS iteration="<<it<<" current="<<current.size()<<" best="<<high<<'\n'<<std::flush;
  }
  std::cout<<"SUMMARY iterations="<<iterations<<" best="<<high<<"\n";
}
