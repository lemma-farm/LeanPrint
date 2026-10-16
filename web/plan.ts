/** Validated schema-3 structural index. References are retained without cloning. */
import {decodePlan, type RenderPlan, type PlannedDeclaration} from './contract.ts';
export {PlanContractError, decodePlan, validatePlan, resolvedFieldPresentation, resolvedDeclarationIntroduction} from './contract.ts';
export type {RenderPlan, PlannedDeclaration, PlannedLogical, PlannedBinding, Formula, MathFragment, NavigationTarget, SourceSpan, PlannedField, FieldPresentation, DeclarationIntroduction} from './contract.ts';

/** Internal operation-local result, not an immutable cache or trust token.
 * Consume synchronously within the operation that called checkPlan. Public
 * entry points always check their own input, including previously seen objects.
 */
export interface CheckedPlan {
  plan: RenderPlan;
  declarations: PlannedDeclaration[];
}

export function checkPlan(value: unknown): CheckedPlan {
  const plan = decodePlan(value);
  const declarations: PlannedDeclaration[] = [];
  const visit = (blocks: typeof plan.blocks): void => {
    for (const block of blocks) {
      if (block.kind === 'declaration') declarations.push(block.value);
      else if (block.kind === 'attachedDeclarations') {
        declarations.push(block.owner, ...block.attachments.map(attachment => attachment.declaration));
      }
      else if (block.kind === 'section' || block.kind === 'editorialGroup' || block.kind === 'inclusion') visit(block.children);
    }
  };
  visit(plan.blocks);
  return {plan, declarations};
}

export function declarationsOf(value: unknown): PlannedDeclaration[] {
  return checkPlan(value).declarations;
}
