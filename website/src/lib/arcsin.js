// The exact sine (in seconds of arc) of the arc that exceeds its sine by k seconds, on the circle
// of circumference 21600 minutes: solve s − R sin(s/R) = k″ by Newton's method. For display only;
// the theorems in Yukti/Tantrasangraha/Arcsin.lean compare the verse with this value rigorously.
const R = 10800 / Math.PI; // arcminutes
export function exactSine(k) {
  let s = Math.cbrt((6 * R * R * k) / 60);
  for (let i = 0; i < 50; i++) s -= (s - R * Math.sin(s / R) - k / 60) / (1 - Math.cos(s / R));
  return (s - k / 60) * 60;
}
// 20209 → "202′ 09″"
export const fmtMinSec = (x) => `${Math.floor(x / 100)}′ ${String(x % 100).padStart(2, "0")}″`;
// seconds, with decimals → "202′ 08.52″"
export const fmtSeconds = (x, d = 2) => `${Math.floor(x / 60)}′ ${(x - 60 * Math.floor(x / 60)).toFixed(d).padStart(d + 3, "0")}″`;
