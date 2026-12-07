// Hand-written JavaScript counterpart of tools/bench/projection_sites.fl.
// Algorithm differences: uses JavaScript `Array.prototype.map` and `reduce`, and a `while`
// loop for tail-recursive `rounds`.
const sum = (xs) => xs.reduce((acc, x) => ((acc + x) | 0) % 1000003 | 0, 0);

const site0 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 0) | 0;
const site1 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 1) | 0;
const site2 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 2) | 0;
const site3 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 3) | 0;
const site4 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 4) | 0;
const site5 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 5) | 0;
const site6 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 6) | 0;
const site7 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 7) | 0;
const site8 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 8) | 0;
const site9 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 9) | 0;
const site10 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 10) | 0;
const site11 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 11) | 0;
const site12 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 12) | 0;
const site13 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 13) | 0;
const site14 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 14) | 0;
const site15 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 15) | 0;
const site16 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 16) | 0;
const site17 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 17) | 0;
const site18 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 18) | 0;
const site19 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 19) | 0;
const site20 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 20) | 0;
const site21 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 21) | 0;
const site22 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 22) | 0;
const site23 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 23) | 0;
const site24 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 24) | 0;
const site25 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 25) | 0;
const site26 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 26) | 0;
const site27 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 27) | 0;
const site28 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 28) | 0;
const site29 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 29) | 0;
const site30 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 30) | 0;
const site31 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 31) | 0;
const site32 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 32) | 0;
const site33 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 33) | 0;
const site34 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 34) | 0;
const site35 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 35) | 0;
const site36 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 36) | 0;
const site37 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 37) | 0;
const site38 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 38) | 0;
const site39 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 39) | 0;
const site40 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 40) | 0;
const site41 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 41) | 0;
const site42 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 42) | 0;
const site43 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 43) | 0;
const site44 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 44) | 0;
const site45 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 45) | 0;
const site46 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 46) | 0;
const site47 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 47) | 0;
const site48 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 48) | 0;
const site49 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 49) | 0;
const site50 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 50) | 0;
const site51 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 51) | 0;
const site52 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 52) | 0;
const site53 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 53) | 0;
const site54 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 54) | 0;
const site55 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 55) | 0;
const site56 = (rows, row) => (sum(rows.map((r) => r.name)) + row.place.code + 56) | 0;
const site57 = (rows, row) => (sum(rows.map((r) => r.place.code)) + row.place.address.zip + 57) | 0;
const site58 = (rows, row) => (sum(rows.map((r) => r.place.floor)) + row.place.address.country + 58) | 0;
const site59 = (rows, row) => (sum(rows.map((r) => r.place.door)) + row.place.floor + 59) | 0;
const site60 = (rows, row) => (sum(rows.map((r) => r.place.address.zip)) + row.place.address.street + 60) | 0;
const site61 = (rows, row) => (sum(rows.map((r) => r.place.address.street)) + row.name + 61) | 0;
const site62 = (rows, row) => (sum(rows.map((r) => r.place.address.city)) + row.place.door + 62) | 0;
const site63 = (rows, row) => (sum(rows.map((r) => r.place.address.country)) + row.place.address.city + 63) | 0;

const quarter0 = (rows, row) =>
  (site0(rows, row) + site1(rows, row) + site2(rows, row) + site3(rows, row) +
    site4(rows, row) + site5(rows, row) + site6(rows, row) + site7(rows, row) +
    site8(rows, row) + site9(rows, row) + site10(rows, row) + site11(rows, row) +
    site12(rows, row) + site13(rows, row) + site14(rows, row) + site15(rows, row)) | 0;

const quarter1 = (rows, row) =>
  (site16(rows, row) + site17(rows, row) + site18(rows, row) + site19(rows, row) +
    site20(rows, row) + site21(rows, row) + site22(rows, row) + site23(rows, row) +
    site24(rows, row) + site25(rows, row) + site26(rows, row) + site27(rows, row) +
    site28(rows, row) + site29(rows, row) + site30(rows, row) + site31(rows, row)) | 0;

const quarter2 = (rows, row) =>
  (site32(rows, row) + site33(rows, row) + site34(rows, row) + site35(rows, row) +
    site36(rows, row) + site37(rows, row) + site38(rows, row) + site39(rows, row) +
    site40(rows, row) + site41(rows, row) + site42(rows, row) + site43(rows, row) +
    site44(rows, row) + site45(rows, row) + site46(rows, row) + site47(rows, row)) | 0;

const quarter3 = (rows, row) =>
  (site48(rows, row) + site49(rows, row) + site50(rows, row) + site51(rows, row) +
    site52(rows, row) + site53(rows, row) + site54(rows, row) + site55(rows, row) +
    site56(rows, row) + site57(rows, row) + site58(rows, row) + site59(rows, row) +
    site60(rows, row) + site61(rows, row) + site62(rows, row) + site63(rows, row)) | 0;

const all = (rows, row) =>
  ((quarter0(rows, row) + quarter1(rows, row) + quarter2(rows, row) + quarter3(rows, row)) | 0) % 1000003 | 0;

const rounds = (rows, left0, acc0) => {
  if (rows.length === 0) return acc0 | 0;
  const row = rows[0];
  let left = left0 | 0;
  let acc = acc0 | 0;
  while (left !== 0) {
    acc = ((Math.imul(acc, 31) + all(rows, row)) | 0) % 1000003 | 0;
    left = (left - 1) | 0;
  }
  return acc;
};

const makeRow = (i) => ({
  name: i | 0,
  place: {
    code: Math.imul(i, 2),
    floor: i % 7 | 0,
    door: i % 11 | 0,
    address: {
      zip: i | 0,
      street: (i + 1) | 0,
      city: (i + 2) | 0,
      country: (i + 3) | 0,
    },
  },
});

const rows = Array.from({ length: 1000 }, (_, i) => makeRow(i));
process.stdout.write(`${rounds(rows, 200, 0)}\n`);
