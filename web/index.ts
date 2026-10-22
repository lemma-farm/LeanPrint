/** Host-independent presentation API. No DOM, KaTeX, editor, or Node imports.
 * Browser mounting is the separate `./mount` entry point; compilation and
 * request scheduling remain optional host adapters.
 */
export {renderPlan, referenceTex, RenderError} from './render.ts';
export type {RenderOptions, RenderResult, MathRenderer, TraceEvent} from './render.ts';
export {declarationsOf} from './plan.ts';
export {presentationOf, checkPresentation, decodePlan, validatePlan, PlanContractError, projectionRelationshipOf} from './contract.ts';
export type {PresentationPlan, RenderPlan, PlannedDeclaration, PlannedBlock, PlannedLogical,
  PlannedBinding, PlannedField, FieldPresentation, DeclarationIntroduction, ProjectionRelationship,
  Formula, FormulaPart, MathFragment, SourceSpan} from './contract.ts';
export type {NavigationTarget, NavigationContext, NavigationPreviewContext, NavigationBindings} from './navigation.ts';
