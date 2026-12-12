import VLFProof
import Lean.Util.CollectAxioms

/-! Adapted from the DM-MAC Verify.lean audit. Run after lake build.
    A statement is a definition of a proposition, not evidence of that proposition. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  let mut files : Nat := 0
  for file in ← (System.FilePath.mk "VLFProof").readDir do
    if file.path.extension == some "lean" then
      let some stem := file.path.fileStem | throwError "Missing module name for {file.path}"
      let mod := Name.str `VLFProof stem
      unless env.header.moduleNames.contains mod do
        throwError "Source module {mod} is missing from the root imports"
      files := files + 1
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`VLFProof).isPrefixOf mod do continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial project declaration {name}"
    if info matches .axiomInfo _ then
      throwError "Project axiom {name}"
    count := count + 1
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "Unreviewed axiom {ax} in {name} (module {mod})"
      seen := seen.insert ax
  if count == 0 then throwError "No project declarations found"
  let mut targets : NameSet := {}
  let manifest ← IO.FS.readFile "verification/targets.tsv"
  for row in (manifest.splitOn "\n").drop 1 do
    if row.trimAscii.isEmpty then continue
    let [kind, _, file, raw] := row.splitOn "\t" | throwError "Malformed entry {row}"
    let name := raw.trimAscii.toString.toName
    if targets.contains name then throwError "Repeated declaration {name}"
    if kind == "proof" then
      let some (.thmInfo _) := env.find? name | throwError "Expected a proof for {name}"
    else
      let some (.defnInfo info) := env.find? name | throwError "Expected a definition for {name}"
      unless info.type.getForallBody == mkSort Level.zero do
        throwError "{name} is not a proposition-valued definition"
    let some idx := env.getModuleIdxFor? name | throwError "Missing module for {name}"
    let expected := (file.dropEnd 5).toString.replace "/" "."
    unless env.header.moduleNames[idx.toNat]!.toString == expected do
      throwError "Wrong module recorded for {name}"
    targets := targets.insert name
  if targets.toList.length != 265 then throwError "Incomplete target inventory"
  logInfo m!"Audited {count} local declarations, {files} source modules plus root. Transitive axioms: {seen.toList}"
  logInfo m!"Checked {targets.toList.length} statement and proof entries, including their source modules."

#print axioms VLF.paperStatements_proof
#print axioms VLF.mainStatements_proof
#print axioms VLF.lemmaStatements_proof
#print axioms VLF.BEC.fixedErrorExpansion_proof

/-! Every goal in the reviewed inventory has a proof of its declared proposition.
The four literature statements enter as explicit parameters. -/
section ReviewedGoals
open VLF
variable (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [MeasurableSpace Y]
  (W : X → Y → ℝ) (ejs : ejsInput Y) (sibson : sibsonInput W)
  (yt : Ach.yavasTanInput W) (devassy : BEC.devassyZeroInput)

#check (historyRepresentation_proof : historyRepresentation (Y := Y))
#check (pathExistence_proof W : pathExistence W)
#check (show finiteTerminalLaw W from by
  intro hms
  letI : MeasurableSingletonClass Y := hms
  exact finiteTerminalLaw_proof W hms)
section
variable [MeasurableSingletonClass Y]
#check (terminalLaw_proof W : terminalLaw W)
end
#check (strictCapacityGap_proof W : strictCapacityGap W)
#check (operationalMaximum_proof W : operationalMaximum W)
#check ((fundamentalExpansion_proof W ejs sibson yt).1 : uniformAchievability W)
#check ((fundamentalExpansion_proof W ejs sibson yt).2.1 : uniformConverse W)
#check ((fundamentalExpansion_proof W ejs sibson yt).2.2 : uniformExpansion W)
#check (fundamentalExpansion_proof W ejs sibson yt : fundamentalExpansion W)
#check (sequenceExpansion_of_uniform W (fundamentalExpansion_proof W ejs sibson yt).2.2 : sequenceExpansion W)
#check (fixedError_of_uniform W (fundamentalExpansion_proof W ejs sibson yt).2.2 : fixedError W)
#check (polynomialError_of_uniform W (fundamentalExpansion_proof W ejs sibson yt).2.2 : polynomialError W)
#check (exponentialError_of_uniform W (fundamentalExpansion_proof W ejs sibson yt).2.2 : exponentialError W)
#check (show threeRegimes W from
  let h := (fundamentalExpansion_proof W ejs sibson yt).2.2
  ⟨fixedError_of_uniform W h,polynomialError_of_uniform W h,exponentialError_of_uniform W h⟩)
#check (moderateDeviations_of_uniform W (fundamentalExpansion_proof W ejs sibson yt).2.2 : moderateDeviations W)
#check (stopFeedbackUpper_of_uniform W (uniformConverse_proof W ejs sibson) : stopFeedbackUpper W)
#check (firstOrderStructure_proof W sibson : firstOrderStructure W)
#check (secondOrderStructure_proof W ejs sibson : secondOrderStructure W)
#check (optimalCodeStructure_proof W ejs sibson : optimalCodeStructure W)
#check (BEC.minimumLength_proof devassy : BEC.minimumLength)
#check (BEC.fixedErrorExpansion_proof devassy : BEC.fixedErrorExpansion)
#check (paddedPosterior_proof W : paddedPosterior W)
#check (mapOptimality_proof W : mapOptimality W)
#check (bayesStep_proof W : bayesStep W)
#check (oneStepShannon_proof W : oneStepShannon W)
#check (sibsonMaximum_proof W : sibsonMaximum W)
#check (stoppedRenyi_proof W : stoppedRenyi W)
#check (sibsonExcess_proof W sibson : sibsonExcess W)
#check (comparisonExample_proof : comparisonExample)
#check (endpointPenalty_proof : endpointPenalty)
#check (pointwiseRenyi_proof : pointwiseRenyi)
#check (stoppedShannon_proof W : stoppedShannon W)
#check (deficitIdentity_proof W : deficitIdentity W)
#check (terminalConcentration_proof W sibson : terminalConcentration W)
#check (scalarBound_proof : scalarBound)
#check (supportFacts_proof W : supportFacts W)
#check (oneStepDrifts_proof W ejs : oneStepDrifts W)
#check (oneMessage_proof W : oneMessage W)
#check (stoppedDrifts_proof W ejs : stoppedDrifts W)
#check (driftComparison_proof W ejs : driftComparison W)
#check (competitiveScale_proof W : competitiveScale W)
#check (lengthPotential_proof W ejs sibson : lengthPotential W)
#check (reliabilityPotential_proof W ejs : reliabilityPotential W)
#check (thresholdLimits_proof W : thresholdLimits W)
#check (uniformDeficit_proof W ejs sibson : uniformDeficit W)
#check (Early.correctTime_proof W : correctTime W)
#check (branchMeans_proof W sibson : branchMeans W)
#check (saturation_proof W ejs sibson : saturation W)
#check (BEC.uniformPrefixLength_proof : BEC.uniformPrefixLength)
#check (BEC.pathIncrement_proof : BEC.pathIncrement)
#check (BEC.pathwiseLength_proof : BEC.pathwiseLength)
#check (BEC.counterfactualPrefix_proof : BEC.counterfactualPrefix)
#check (BEC.stoppedCount_proof : BEC.stoppedCount)
#check (BEC.guessMixture_proof : BEC.guessMixture)
#check (Ach.designFacts_proof W : Ach.designFacts W)
#check (Ach.reduceSeeds_proof W : Ach.reduceSeeds W)
#check (Ach.tuning_proof : Ach.tuning)
#check (Ach.durationEstimate_proof W : Ach.durationEstimate W)
#check (Ach.growth_proof W : Ach.growth W)
#check (Ach.rounding_proof : Ach.rounding)
#check (Ach.uniformWitness_proof W yt (Ach.reduceSeeds_proof W) : Ach.uniformWitness W)
#check (oneStepRenyi_proof W : oneStepRenyi W)
#check (rowRenyi_proof W : rowRenyi W)
#check (Early.martingaleSteps_proof W : Early.martingaleSteps W)
#check (Early.fixedTimeTail_proof W : Early.fixedTimeTail W)
#check (Early.lawComparison_proof W : Early.lawComparison W)
#check (Early.changeOfMeasure_of_lawComparison W (Early.lawComparison_proof W) : Early.changeOfMeasure W)
#check (Early.thresholdGap_proof W : Early.thresholdGap W)
#check (Early.gaussianSum_proof : Early.gaussianSum)
#check (Early.aggregate_of_gaussian W Early.gaussianSum_proof : Early.aggregate W)
#check (Early.layerCake_proof W : Early.layerCake W)
#check (realFixedError_proof W ejs sibson yt : realFixedError W)
#check (realStopFeedbackUpper_proof W ejs sibson : realStopFeedbackUpper W)
#check (Operational.burnashevAll_proof W ejs sibson yt : Operational.burnashevAll W)
#check (Operational.moderateAll_proof W ejs sibson yt : Operational.moderateAll W)
#check (BEC.devassyComparison_proof devassy : BEC.devassyComparison)
end ReviewedGoals

