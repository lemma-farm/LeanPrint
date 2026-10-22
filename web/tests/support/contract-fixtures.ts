/** Shared fixture mutations used verbatim by browser and native parity tests. */
export function mutateContractFixture(base: unknown, operations: {set?: string; delete?: string; value?: unknown}[]): any {
  const value = structuredClone(base);
  for (const operation of operations) {
    const keys = (operation.set ?? operation.delete!).slice(1).split('/');
    const key = keys.pop()!;
    const parent = keys.reduce((node: any, part) => node[part], value);
    if (operation.delete) delete parent[key]; else parent[key] = structuredClone(operation.value);
  }
  return value;
}
