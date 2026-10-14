/** Validated schema-3 structural index. References are retained without cloning. */
import {decodePlan, type PlannedDeclaration} from './contract.ts';
export {PlanContractError, decodePlan, validatePlan} from './contract.ts';
export type {RenderPlan, PlannedDeclaration, PlannedLogical, PlannedBinding, Formula, MathFragment, NavigationTarget, SourceSpan} from './contract.ts';

export function declarationsOf(value: unknown): PlannedDeclaration[] {
  const plan = decodePlan(value);
  const declarations: PlannedDeclaration[] = [];
  const visit = (blocks: typeof plan.blocks): void => {
    for (const block of blocks) {
      if (block.kind === 'declaration') declarations.push(block.value);
      else if (block.kind === 'section' || block.kind === 'inclusion') visit(block.children);
    }
  };
  visit(plan.blocks);
  return declarations;
}
