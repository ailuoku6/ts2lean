// The only root that could retain item here is the timer callback.
// Both exits clear the handle. At most one handle is live.
export function inspect(item: { count: bigint }, fail: boolean) {
  const timer = setInterval(() => item.count, 100)
  try {
    if (fail) throw 1
    return item.count
  } finally {
    clearInterval(timer)
  }
}
