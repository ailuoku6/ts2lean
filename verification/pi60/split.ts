// 42 Encode the two admitted layer names as a literal union.
// afec0e43d1b4167cdff1ee982b794d01aab30a9d apps/p4/src/plugin-sources/plugin-sources.ts:1128
// if (view.layer === "file" && staged.against.generation !== view.generation)
/**
 * @requires ((view.layer === "app" && view.generation === undefined) || (view.layer === "file" && view.generation !== undefined && view.generation >= 0)) && (staged.against.generation === undefined || staged.against.generation >= 0)
 * @prove r => r === !(view.generation === staged.against.generation)
 */
export function stalePlugin_before(view: {layer: "app" | "file", generation: number | undefined}, staged: {against: {generation: number | undefined}}) {
  if (view.layer === "file" && staged.against.generation !== view.generation) return true
  return false
}
// a1427d2833f86b5c6b7e145fb53ecb2a6541201f apps/p4/src/plugin-sources/plugin-sources.ts:1129
// if (staged.against.generation !== view.generation)
/**
 * @requires ((view.layer === "app" && view.generation === undefined) || (view.layer === "file" && view.generation !== undefined && view.generation >= 0)) && (staged.against.generation === undefined || staged.against.generation >= 0)
 * @prove r => r === !(view.generation === staged.against.generation)
 */
export function stalePlugin_after(view: {layer: "app" | "file", generation: number | undefined}, staged: {against: {generation: number | undefined}}) {
  if (staged.against.generation !== view.generation) return true
  return false
}


// 48 Case 1 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 1 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex1_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 1 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex1_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 2 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 2 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex2_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 2 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex2_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 3 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 3 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex3_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 3 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex3_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 4 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 4 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex4_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 4 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex4_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 5 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 5 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex5_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 5 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex5_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 6 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 6 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex6_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 6 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex6_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 7 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 7 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex7_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 7 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex7_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 8 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 8 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex8_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 8 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex8_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 9 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 9 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex9_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 9 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex9_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 10 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 10 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex10_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 10 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex10_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 11 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 11 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex11_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 11 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex11_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 12 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 12 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex12_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 12 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex12_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 13 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 13 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex13_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 13 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex13_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 14 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 14 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex14_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 14 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex14_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 15 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 15 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex15_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 15 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex15_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 16 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 16 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex16_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 16 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex16_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 17 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 17 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex17_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 17 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex17_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 18 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 18 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex18_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 18 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex18_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 19 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 19 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex19_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 19 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex19_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 20 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 20 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex20_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 20 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex20_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 21 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 21 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex21_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 21 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex21_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 22 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 22 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex22_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 22 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex22_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 23 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 23 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex23_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 23 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex23_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 24 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 24 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex24_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 24 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex24_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 25 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 25 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex25_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 25 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex25_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 26 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 26 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex26_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 26 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex26_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 27 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 27 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex27_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 27 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex27_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 28 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 28 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex28_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 28 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex28_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 29 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 29 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex29_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 29 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex29_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 30 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 30 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex30_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 30 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex30_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 31 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 31 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex31_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 31 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex31_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}


// 48 Case 32 of 32
// d233452862a08664612fb78d26be65dc02074ad0 packages/chord/src/store/read-index.ts:216
// if (combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 32 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex32_before(combinations: {length: number}, values: {length: number}) {
  if (combinations.length * values.length > 32) return true
  return false
}
// cc821856d382fa76e9127bde2fc682a3cbbefa5e packages/chord/src/store/read-index.ts:203
// if (values.length === 0 || combinations.length * values.length > COMBINATIONS) continue;
/**
 * @requires combinations.length === 32 && values.length >= 0 && values.length <= 4294967295
 * @prove r => values.length !== 0 || r
 */
export function skipEmptyIndex32_after(combinations: {length: number}, values: {length: number}) {
  if (values.length === 0 || combinations.length * values.length > 32) return true
  return false
}

