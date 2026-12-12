module

public import VLFProof.Achievability
public import VLFProof.Observation
public import VLFProof.Early
public import VLFProof.Converse
public import VLFProof.BEC
public import VLFProof.AchievabilityProofs
public import VLFProof.BECProofs
public import VLFProof.ConverseProofs
public import VLFProof.EarlyProofs
public import VLFProof.PointwiseProofs
public import VLFProof.PosteriorProofs
public import VLFProof.PathLawProofs
public import VLFProof.CapacityProofs
public import VLFProof.FanoProofs
public import VLFProof.EndpointProofs
public import VLFProof.ConcentrationProofs
public import VLFProof.ScalarProofs
public import VLFProof.PotentialProofs
public import VLFProof.SquareProofs
public import VLFProof.LogQuadraticProofs
public import VLFProof.MixtureRatioProofs
public import VLFProof.HighPosteriorProofs
public import VLFProof.RegimeExpansionProofs
public import VLFProof.AggregateTailProofs
public import VLFProof.SecondOrderStructureProofs
public import VLFProof.BECStoppedCountProofs
public import VLFProof.BECMixtureProofs
public import VLFProof.BECExpansionProofs
public import VLFProof.MartingaleStepProofs
public import VLFProof.ComparisonExampleProofs
public import VLFProof.CodeEquivalenceProofs
public import VLFProof.DivergenceProofs
public import VLFProof.PosteriorMartingaleProofs
public import VLFProof.PaddedInformationProofs
public import VLFProof.OperationalRegimeProofs
public import VLFProof.OrderComparisonProofs
public import VLFProof.BECComparisonProofs
public import VLFProof.StopFeedbackComparisonProofs
public import VLFProof.DomainCertificateProofs
public import VLFProof.GuardedStatisticsProofs
public import VLFProof.ManuscriptLawProofs
public import VLFProof.ExtendedFormulaProofs
public import VLFProof.AllIndexRegimeProofs
public import VLFProof.RealBudgetProofs
public import VLFProof.SupplementaryProofs
public import VLFProof.StructureExamplesProofs
public import VLFProof.PPVComparisonProofs

/-! VLF v1.7.3. The public statements below are proved from the reviewed inputs. -/
@[expose] public section
namespace VLF

/-- A closed reading of every numbered main result, including the operational maximum.
    All finite channel alphabets and transition laws are universally quantified. -/
def mainStatements : Prop :=
  (∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ),
    operationalMaximum W ∧ fundamentalExpansion W ∧ threeRegimes W ∧
    moderateDeviations W ∧ optimalCodeStructure W) ∧ BEC.minimumLength

/-- Lemmas 1–7, with arbitrary finite alphabets given their discrete sigma-fields. -/
def lemmaStatements : Prop :=
  pointwiseRenyi ∧ scalarBound ∧
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ),
    (∀ [MeasurableSpace Y], paddedPosterior W) ∧
    stoppedRenyi W ∧ sibsonExcess W ∧ terminalConcentration W ∧
    driftComparison W ∧ correctTime W

end VLF

/-! Proofs of the reviewed bundles. -/
public section
namespace VLF

theorem BEC.minimumLength_proof (hDevassy : BEC.devassyZeroInput) : BEC.minimumLength :=
  BEC.minimumLength_of_stoppedCount hDevassy BEC.guessMixture_proof BEC.stoppedCount_proof

theorem BEC.fixedErrorExpansion_proof (hDevassy : BEC.devassyZeroInput) : BEC.fixedErrorExpansion :=
  BEC.fixedErrorExpansion_of_minimumLength (BEC.minimumLength_proof hDevassy)

theorem mainStatements_proof
    (hEJS : ∀ (Y : Type) [Fintype Y], ejsInput Y)
    (hSibson : ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ), sibsonInput W)
    (hYavasTan : ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ), Ach.yavasTanInput W)
    (hDevassy : BEC.devassyZeroInput) : mainStatements := by
  refine ⟨?_,BEC.minimumLength_proof hDevassy⟩
  intro X Y _ _ W
  have h := fundamentalExpansion_proof W (hEJS Y) (hSibson X Y W) (hYavasTan X Y W)
  exact ⟨operationalMaximum_proof W,h,
    ⟨fixedError_of_uniform W h.2.2,polynomialError_of_uniform W h.2.2,exponentialError_of_uniform W h.2.2⟩,
    moderateDeviations_of_uniform W h.2.2,optimalCodeStructure_proof W (hEJS Y) (hSibson X Y W)⟩

theorem lemmaStatements_proof
    (hEJS : ∀ (Y : Type) [Fintype Y], ejsInput Y)
    (hSibson : ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ), sibsonInput W) :
    lemmaStatements := by
  refine ⟨pointwiseRenyi_proof,scalarBound_proof,?_⟩
  intro X Y _ _ W
  refine ⟨?_,stoppedRenyi_proof W,sibsonExcess_proof W (hSibson X Y W),
    terminalConcentration_proof W (hSibson X Y W),driftComparison_proof W (hEJS Y),Early.correctTime_proof W⟩
  intro hMeasure
  exact paddedPosterior_proof W

/-- The paper's finite-code and operational consequences together with the two-way
sample-space interpretation of the maximum. Each component has a separate proof
so that the actual literature requirements of each bound remain visible. -/
def paperStatements : Prop :=
  mainStatements ∧ lemmaStatements ∧ BEC.fixedErrorExpansion ∧ BEC.devassyComparison ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ),
      realFixedError W ∧ realStopFeedbackUpper W ∧ Operational.burnashevAll W ∧
      Operational.moderateAll W ∧ branchMeans W ∧
      (∀ [MeasurableSpace Y] [MeasurableSingletonClass Y], terminalLaw W ∧
        (dmc W → ∀ N e : ℝ, sizes W N e = DefinitionOne.manuscriptSizes W N e))

theorem paperStatements_proof
    (hEJS : ∀ (Y : Type) [Fintype Y], ejsInput Y)
    (hSibson : ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ), sibsonInput W)
    (hYavasTan : ∀ (X Y : Type) [Fintype X] [Fintype Y] (W : X → Y → ℝ), Ach.yavasTanInput W)
    (hDevassy : BEC.devassyZeroInput) : paperStatements := by
  refine ⟨mainStatements_proof hEJS hSibson hYavasTan hDevassy,lemmaStatements_proof hEJS hSibson,
    BEC.fixedErrorExpansion_proof hDevassy,BEC.devassyComparison_proof hDevassy,?_⟩
  intro X Y _ _ W
  have hs := hSibson X Y W
  have he := hEJS Y
  have hy := hYavasTan X Y W
  refine ⟨realFixedError_proof W he hs hy,realStopFeedbackUpper_proof W he hs,
    Operational.burnashevAll_proof W he hs hy,Operational.moderateAll_proof W he hs hy,
    branchMeans_proof W hs,?_⟩
  intro _ _
  exact ⟨terminalLaw_proof W,fun hw => DefinitionOne.sizes_eq_manuscript hw⟩

end VLF
