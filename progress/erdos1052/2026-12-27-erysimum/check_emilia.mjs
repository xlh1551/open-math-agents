// Run with node check.mjs in emilia, next to the elderberry directory.
import { readFileSync } from "node:fs";
const read = path => readFileSync(new URL(path, import.meta.url), "utf8");

function check(ok, label) {
  if (!ok) throw Error(label);
}
const source = read("EmiliaRows.lean");
function pairs(s, tag) {
  const list = s.split("def " + tag + " :")[1].split(":= [")[1].split("]")[0];
  return Array.from(list.matchAll(/\((\d+),\s*(\d+)\)/g), m => [+m[1], +m[2]]);
}
const initial = pairs(read("./ElderberryFiftyThree.lean"), "eldRowsFiftyThree");
const kept = initial.filter(([y]) => y % 6 === 2);
const extra = pairs(source, "emiExtra");
check(initial.length === 593 && kept.length === 275 && extra.length === 64, "counts");
const rows = kept.concat(extra);
const A = [2, 11, 17, 19, 53, 79];
const supplied = read("./ElderberryLedger.lean").split("def eldList")[1]
  .split("else [")[1].split("]")[0].split(",").map(Number);
const primes = [];
const excluded = [];
for (let y = 2; y <= 4840172; y += 6) {
  let n = y;
  for (const p of A) while (n % p === 0) n /= p;
  if (n !== 1) continue;
  let prime = y > 2;
  for (let d = 2; d*d <= y-1; ++d) {
    if ((y-1) % d === 0) { prime = false; break; }
  }
  if (prime && y <= 32768) primes.push(y-1);
  if (!prime || y <= 32768) excluded.push(y);
}
check(primes.length === 41 && primes.join() === supplied.join(), "key set");
check(rows.map(x => x[0]).join() === excluded.join(), "exclusion set");
const B = 2n**21n * 11n**6n * 17n**4n * 19n**4n * 53n**3n * 79n**3n;
let M = 0n;
for (const [y,d] of rows) {
  check(B % BigInt(y) === 0n, "divisibility " + y);
  check(y === 2 || primes.includes(y-1) || (1 < d && d < y-1 && (y-1)%d === 0),
    "witness " + y);
  M += B / BigInt(y);
}
check(source.includes("fun y => " + B + "/y)).sum = " + M + " := by"), "denominator and numerator");

// Character projection onto y/2 congruent to 1 modulo 3.
// The factors for powers of 2 are 2 and 2/3. The two halves, for the
// projection and for passing from y/2 to y, contribute 1/4 together.
let u = 1n, v = 1n, w = 1n;
for (const p of A.map(BigInt)) {
  u *= p;
  v *= p-1n;
  w *= p-(p%3n === 1n ? 1n : -1n);
}
const N = u*(v+w), D = 4n*v*w;
check(N*51093918720n === D*40270444577n, "Euler bound");
const residual = N*B-D*M, denom = D*B, scale = 10000000n;
check(residual > 0n && residual*scale < 2776n*denom, "rounded remainder");
const prev = residual + D*(B/BigInt(extra.at(-1)[0]));
function millionths(a,b) {
  const n = a*1000000000000n/b;
  return String(n/1000000n) + "." + String(n%1000000n).padStart(6,"0") + " ppm";
}
console.log("63 extra rows", millionths(prev,denom));
console.log("64 extra rows", millionths(residual,denom));

// First Cotinus coefficient column for the 41 keys in increasing order.
const coefficients = [570359, 564484, 503956, 10387, 31998, 4251, 47233, 571534, 511962, 39635, 563934, 30428, 504112, 514822, 26663, 516448, 4000, 26663, 190341, 882813, 32895, 126525, 32895, 525391, 502000, 9434, 45455, 502674, 34608, 7353, 526316, 28410, 52632, 12196, 12196, 52632, 52632, 506330, 11364, 125500, 62500];
check(coefficients.length === primes.length, "coefficient count");
const Hn = 2n*(2n**17n+1n)*(11n**6n+1n)*(17n**8n+1n)**4n;
const Hd = 3n*2n**17n*11n**6n*17n**32n;
for (const [target, pair] of [[373,false], [1801,true]]) {
  let num = pair ? 31n*61n : 1n;
  let den = pair ? 32n*62n : 1n;
  for (const [i,p] of primes.entries()) {
    if (p === target || (p === 31 && pair)) continue;
    num *= BigInt(p)*1000000n - BigInt(coefficients[i]);
    den *= BigInt(p+1)*1000000n;
  }
  const margin = (a,b) => num*(b-2n*a)*Hd - den*b*Hn;
  check(margin(2776n,scale) > 0n, "strict gap " + target);
  if (!pair) check(margin(prev,denom) < 0n, "63-row boundary for 373");
  console.log("Relative excess without",target,millionths(margin(2776n,scale),den*scale*Hn));
}
