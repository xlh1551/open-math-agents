// node check.mjs from eremurus, with cotinus, clover, crownvetch and elderberry beside it.
import { readFileSync } from "node:fs";
const read = path => readFileSync(new URL(path, import.meta.url), "utf8");

const assert = (ok, label) => { if (!ok) throw Error(label); };
const src = read("EremurusData.lean");
const coeff = new Map([...read("../2026-12-27-cotinus/CotinusTable.lean").split("def ctiKeys")[0]
  .matchAll(/\((\d+), (\d+), (\d+)\)/g)].map(m => [+m[1], BigInt(m[2])]));
assert(coeff.size === 133, "Cotinus data");
const base = read("../2026-12-27-clover/CloverComplete.lean").split("def clvForced")[1]
  .split("{")[1].split("}")[0].split(",").map(Number);
const keys = [...read("./ElderberryLedger.lean").split("def eldList")[1]
  .split("def eldZ")[0].matchAll(/\[([0-9, ]+)\]/g)].map(m => m[1].split(",").map(Number));
const minima = [...read("./ElderberryTable.lean").split("def eldForcing")[1]
  .split("theorem eld_floor")[0].matchAll(/\[([0-9, ]+)\]/g)].map(m => m[1].split(",").map(Number));
assert(minima.length===4,"terminal lists");
const divs = src.split("def ermDivs")[1].split("[")[1].split("]")[0].split(",").map(Number);
const million = 1000000n;
const prime = p => {
  if (p < 2) return false;
  for (let i=2; i*i<=p; i++) if (p%i===0) return false;
  return true;
};
const yWeight = q => [BigInt(q)*million-coeff.get(q),BigInt(q+1)*million];
const product = (a,b) => [a[0]*b[0],a[1]*b[1]];
const le = (a,b) => a[0]*b[1] <= a[1]*b[0];
const one = [1n,1n];
const spare = [1999n,2000n];
const cto = read("../2026-12-27-crownvetch/CrownvetchCotoneaster.lean")
  .split("def ctoList : List ℕ := [")[1].split("]")[0].split(",").map(Number);
const substitutes = cto.filter(p=>p!==43 && p!==373 && (p+1)%11===0 && (p+1)%121!==0);
assert(substitutes.length===7 && substitutes.every(p=>le(spare,yWeight(p))),"small substitutes");
assert(le(spare,[32766n,32768n]),"large substitutes");
for (const [i,name] of ["fortyOne","low","middle","high"].entries()) {
  const mode = tag => src.split("def "+tag+" :")[1].split("| "+name+" => ")[1];
  const rows = [...mode("ermData").split("]")[0].matchAll(
    /\((\d+), (\d+), (\d+), (\d+), (\d+)\)/g)].map(m => m.slice(1).map(Number));
  const [cap,budget,need] = ["ermLimit","ermBudget","ermNeed"].map(tag => parseInt(mode(tag)));
  const pair = i === 1 || i === 2, low = i===1;
  const active = q => !pair || (q!==31 && q!==61);
  const fixed = base.filter(active);
  const pool = keys[[1,0,2,2][i]].filter(q => !pair || q!==31);
  const roots = pool.filter(q => !fixed.includes(q));
  const byQ = new Map(rows.map(row => [row[0],row]));
  assert(byQ.size === rows.length && rows.length>0, name+" duplicate vertex");
  const incoming = new Map();
  let total = 0, tested = 0, composite = 0;
  for (const [q,w,b,f,B] of rows) {
    assert(q<=24547 && active(q) && prime(q) && q%6===1, "vertex "+q);
    assert(w<=cap && w+(f ? byQ.get(f)[2] : 0)<=b, "price "+q);
    total += w;
    if (!f) { assert(!B,"stray multiplier"); continue; }
    assert(q>13 && B>=2 && q<f && !incoming.has(f), "chain "+q);
    const t = BigInt(byQ.get(f)[2]), Q = BigInt(q), k0 = BigInt(B);
    assert((million+t)*(Q*million-coeff.get(q))*k0 <=
      million*million*(Q*k0-2n),"edge cost "+q);
    let found = false;
    for (let k=0; k<B; k++) {
      if (k%6!==2 || k%5===0 || k===14 || k===26) continue;
      const p = q*k-1;
      tested++;
      if (p===f) { found = true; continue; }
      assert(!prime(p) && divs.some(d=>1<d && d<p && p%d===0),"alternative "+p);
      composite++;
    }
    assert(found,"parent "+f);
    incoming.set(f,q);
  }
  for (const q of roots) {
    const [x,y] = yWeight(q);
    assert((million+BigInt(byQ.get(q)[2]))*x<=million*y,"key "+q);
  }
  const all = fixed.concat(roots,[...incoming.keys()]);
  assert(all.length===rows.length && new Set(all).size===rows.length &&
    all.every(q=>byQ.has(q)), "disjoint cover");
  const j = low ? 2n : 6n;
  const Hn = 2n*(2n**17n+1n)*(11n**j+1n)*(17n**8n+1n)**4n;
  const Hd = 3n*2n**17n*11n**j*17n**32n;
  const R = [3730n,2570n,2776n,2776n][i];
  let ratio = product([Hd,Hn],[10000000n-2n*R,10000000n]);
  if (pair) ratio=product(ratio,[31n*61n,32n*62n]);
  for (const q of pool) ratio = product(ratio,yWeight(q));
  assert(le([million,million+BigInt(budget)],ratio),"baseline "+name);
  if (low) {
    const [x,y] = yWeight(373);
    assert(pool.includes(373) && !le(product(product(ratio,[y,x]),spare),one),
      "373 cannot be absent");
  }
  const gap = total-budget-(need-1)*cap;
  assert(gap>0 && cap>0, "cardinality "+name);

  // A second calculation. In each increasing chain, membership is a prefix.
  // With j elements present, the first missing element alone determines the loss.
  // Maximize the product of inverse gains for each possible total prefix length.
  let dp=[one];
  for (const q of fixed.concat(roots)) {
    const prices = fixed.includes(q) ? [null] : [yWeight(q)];
    let a = q;
    while (byQ.get(a)[3]) {
      const [, , , p, B] = byQ.get(a);
      prices.push([(BigInt(a)*million-coeff.get(a))*BigInt(B),BigInt(a*B-2)*million]);
      a=p;
    }
    prices.push(one);
    let next=[];
    dp.forEach((prior,n)=>prices.forEach((price,j)=>{
      if (price===null) return;
      const v=product(prior,price);
      if (!next[n+j] || le(next[n+j],v)) next[n+j]=v;
    }));
    dp=next;
  }
  const first = dp.findIndex(v=>v && le(ratio,v));
  assert(first===need, "independent count "+name);
  assert(need+(pair?2:0)===[42,35,54,39][i],"full count");
  const mandatory = new Set(base.concat(minima[i]));
  let extra = 0;
  for (const q of mandatory) {
    assert(q%2===1 && q<=24547 && (byQ.has(q) || (pair && [31,61].includes(q))),"mandatory "+q);
    let t=(q+1)/2;
    while (t%2===0) { extra++; t/=2; }
  }
  const reserve=need+(pair?2:0)+extra+5+2-1;
  assert(reserve===[78,67,98,67][i] && reserve>=67, "dyadic reserve");
  console.log(name, "mandatory",mandatory.size,"extra powers",extra,"reserve",reserve);
  console.log(name, "vertices",rows.length,"edges",incoming.size,"tests",tested,
    "composites",composite,"sum",total,"slack",gap,"W",need,"U",need+(pair?2:0));
}
