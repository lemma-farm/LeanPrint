/** Pure schema-3 structural index shared by the compiler boundary and renderers.
 * A v2 plan serializes declarations only inside its ordered blocks. This view
 * retains those exact object references; it never clones or replans math.
 */
export class PlanContractError extends Error {}

function sameJson(left: any, right: any): boolean {
  if (left === right) return true;
  if (left === null || right === null || typeof left !== 'object' || typeof right !== 'object')
    return false;
  if (Array.isArray(left) || Array.isArray(right))
    return Array.isArray(left) && Array.isArray(right) && left.length === right.length
      && left.every((item, index) => sameJson(item, right[index]));
  const keys = Object.keys(left);
  return keys.length === Object.keys(right).length
    && keys.every(key => Object.hasOwn(right, key) && sameJson(left[key], right[key]));
}

export function declarationsOf(plan: any): any[] {
  if (plan?.schema !== 3) throw new PlanContractError('Expected LeanPrint plan schema 3');
  if (plan.contractVersion !== 1 && plan.contractVersion !== 2)
    throw new PlanContractError('Unsupported LeanPrint plan contract version');
  if (!Array.isArray(plan.blocks)) throw new PlanContractError('Plan blocks must be an array');
  const declarations: any[] = [];
  const visit = (blocks: any[]): void => {
    for (const block of blocks) {
      if (block?.kind === 'declaration') declarations.push(block.value);
      else if (block?.kind === 'section' || block?.kind === 'inclusion') {
        if (!Array.isArray(block.children))
          throw new PlanContractError('Nested block children must be an array');
        visit(block.children);
      }
    }
  };
  visit(plan.blocks);
  if (plan.contractVersion === 1) {
    if (!Array.isArray(plan.declarations) || !sameJson(plan.declarations, declarations))
      throw new PlanContractError('Flat declaration index contradicts ordered blocks');
  } else if (Object.hasOwn(plan, 'declarations'))
    throw new PlanContractError('Contract version 2 must not serialize a duplicate declaration index');
  return declarations;
}
