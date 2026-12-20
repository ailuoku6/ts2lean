interface User {
  id: bigint
}

export function getId(user: User | null | undefined) {
  if (user == null) return 0n
  return user.id
}

export function withTimer(early: boolean) {
  const handle = setInterval(() => {}, 1000)
  try {
    if (early) return
    return
  } finally {
    clearInterval(handle)
  }
}
