export function units(value: string) {
  return Array.from({ length: value.length }, (_, i) => value.charCodeAt(i))
}
export function textId(value: string) {
  let id = 0n
  for (let i = 0; i < value.length; i++) id = id * 65536n + BigInt(value.charCodeAt(i) + 1)
  return id
}
export function decodeText(id: bigint) {
  if (id < 0n) throw RangeError('Negative string ID')
  let value = ''
  while (id > 0n) {
    id--
    value = String.fromCharCode(Number(id % 65536n)) + value
    id /= 65536n
  }
  return value
}
export const validText = (value: string) => value.length <= 256 && !/[\ud800-\udfff\ufffd]/u.test(value)
