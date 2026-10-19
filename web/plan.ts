/** Validated schema-3 structural index. References are retained without cloning. */
import {checkPlan, type PlannedDeclaration} from './contract.ts';
export {checkPlan, PlanContractError, decodePlan, validatePlan, resolvedFieldPresentation, resolvedDeclarationIntroduction} from './contract.ts';
export type {CheckedPlan, RenderPlan, PlannedDeclaration, PlannedLogical, PlannedBinding, Formula, MathFragment, NavigationTarget, SourceSpan, PlannedField, FieldPresentation, DeclarationIntroduction} from './contract.ts';

export function declarationsOf(value: unknown): PlannedDeclaration[] {
  return checkPlan(value).declarations;
}
