import { contract, defineRules, equivalent, machine, ref } from 'ts2lean'

export default defineRules({
  apiVersion: 1,
  id: 'shop',
  rules: [
    contract({
      id: 'stock',
      target: ref('orders.ts', 'remaining'),
      requires: ref('spec.ts', 'valid'),
      ensures: [ref('spec.ts', 'nonnegative'), ref('spec.ts', 'exact')],
    }),
    machine({
      id: 'counter',
      init: ref('orders.ts', 'empty'),
      step: ref('orders.ts', 'step'),
      invariant: ref('spec.ts', 'invariant'),
      stepEnsures: [ref('spec.ts', 'reset')],
    }),
    equivalent({
      id: 'refactor',
      requires: ref('spec.ts', 'valid'),
      source: ref('spec.ts', 'reference'),
      target: ref('orders.ts', 'remaining'),
    }),
  ],
})
