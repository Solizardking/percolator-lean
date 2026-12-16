import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.AbstractReduceOnlyWriteback
import Percolator.Verify.AbstractReduceOnlyWorld
import Percolator.Verify.AbstractReduceOnlyTradeGates
import Percolator.Verify.AbstractReduceOnlyTradeBase
import Percolator.Verify.AbstractReduceOnlySpread
import Percolator.Verify.AbstractReduceOnlySeq
import Percolator.Verify.AbstractReduceOnlyQuoteSteps
import Percolator.Verify.AbstractReduceOnlyPayingIm
import Percolator.Verify.AbstractReduceOnlyOffMark
import Percolator.Verify.AbstractReduceOnlyNettedPrims
import Percolator.Verify.AbstractReduceOnlyNettedOffMark
import Percolator.Verify.AbstractReduceOnlyNetted
import Percolator.Verify.AbstractReduceOnlyMultiFresh
import Percolator.Verify.AbstractReduceOnlyMultiCore
import Percolator.Verify.AbstractReduceOnlyMatcherTail
import Percolator.Verify.AbstractReduceOnlyMatcherPre
import Percolator.Verify.AbstractReduceOnlyMatcherFront
import Percolator.Verify.AbstractReduceOnlyMatcherCpi
import Percolator.Verify.AbstractReduceOnlyGuard
import Percolator.Verify.AbstractReduceOnlyEwma
import Percolator.Verify.AbstractReduceOnlyDispatch
import Percolator.Verify.AbstractReduceOnlyCoreHelpers
import Percolator.Verify.AbstractReduceOnlyBilatPrims
import Percolator.Verify.AbstractReduceOnlyBilat
import Percolator.Verify.TypedProofBAndD
import Percolator.Verify.TypedModuleMathAndIns
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.AbstractWindDownAndLiveness
import Percolator.Verify.AbstractWindDownTrace
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqEnv4
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.AbstractCensorshipBounds
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedGenesisReachable
import Percolator.Verify.AbstractCompanionOco
import Percolator.Verify.AbstractCompanionLimitRetrace
import Percolator.Verify.AbstractCompanionEwmaCrank
import Percolator.Verify.AbstractCompanionEwmaState
import Percolator.Verify.AbstractCompanionMatchers
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedVaultAmmRewards
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs
import Percolator.Verify.TypedIncentivesGenesisSpecs
import Percolator.Verify.TypedMigrationBounty
import Percolator.Verify.TypedVaultExitLiveness
import Percolator.Verify.TypedInsExitLiveness
import Percolator.Verify.TypedIncentivesNotice
import Percolator.Verify.TypedMarketCreateRules
import Percolator.Verify.AbstractPortfolioSumsSV
import Percolator.Verify.AbstractPortfolioSumsT1
import Percolator.Verify.AbstractPortfolioSumsKernels
import Percolator.Verify.AbstractPortfolioSumsLiqFee
import Percolator.Verify.AbstractPortfolioSumsLiqCommit
import Percolator.Verify.AbstractPortfolioSumsLiq
import Percolator.Verify.TypedUnwindStutter
import Percolator.Verify.TypedRewardExitLiveness
import Percolator.Verify.TypedWithdrawQueueNi
import Percolator.Verify.TypedWithdrawQueueNiAgave
import Percolator.Verify.AbstractPortfolioSumsTrace
import Percolator.Verify.TypedLiqChainCommit
import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.AbstractLiqForwardHelpersA
import Percolator.Verify.AbstractLiqForwardHelpersB
import Percolator.Verify.AbstractLiqForwardHelpersC
import Percolator.Verify.AbstractLiqForwardHelpersD
import Percolator.Verify.AbstractMarketSumsLaw
import Percolator.Verify.AbstractMarketSumsTrace
import Percolator.Verify.AbstractMarketSumsTransport
import Percolator.Verify.TypedGovCpiDisjoint
import Percolator.Verify.TypedGenesisFlatExit
import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.AbstractWindDownComplete
import Percolator.Verify.AbstractWindDownMulti
import Percolator.Verify.TypedCoreOwnerScopedNi
import Percolator.Verify.AbstractPortfolioSumsT3
import Percolator.Verify.AbstractMultiDexIsolation
import Percolator.Verify.TypedBufferExitLiveness
import Percolator.Verify.TypedVetoComposition
import Percolator.Verify.TypedLiqAdlExports
import Percolator.Verify.TypedSequentialShortfall
import Percolator.Verify.AbstractRewardClaimExists
import Percolator.Verify.AbstractRewardClaimTailA
import Percolator.Verify.AbstractRewardClaimTailB
import Percolator.Verify.AbstractRewardClaimTailC
import Percolator.Verify.AbstractRewardClaimTailD
import Percolator.Verify.AbstractRewardClaimTailE
import Percolator.Verify.AbstractRewardTraceInvA
import Percolator.Verify.AbstractRewardTraceInvB
import Percolator.Verify.AbstractRewardTraceInvC
import Percolator.Verify.TypedRewardCompiledTrace
import Percolator.Verify.AbstractRewardFullTraceA
import Percolator.Verify.AbstractRewardFullTraceB
import Percolator.Verify.AbstractRewardFullTraceC
import Percolator.Verify.AbstractRewardFullTraceD
import Percolator.Verify.AbstractRewardAccountDb
import Percolator.Verify.AbstractRewardAccountReadback
import Percolator.Verify.AbstractRewardAccountTrace
import Percolator.Verify.AbstractRewardAccountWitnesses
import Percolator.Verify.AbstractTokenOwnerPin
import Percolator.Verify.AbstractRewardAccountComplete
import Percolator.Verify.AbstractRewardAccountDbWitness
import Percolator.Verify.AbstractRewardAccountCpiInputs
import Percolator.Verify.AbstractRewardAccountNativePost
import Percolator.Verify.AbstractRewardAccountBurnSettle
import Percolator.Verify.AbstractRewardAccountNativeStage
import Percolator.Verify.AbstractRewardAccountNativeSettle
import Percolator.Verify.AbstractRewardAccountOpStart
import Percolator.Verify.AbstractRewardAccountOpBid
import Percolator.Verify.AbstractRewardAccountOpSettle
import Percolator.Verify.AbstractRewardAccountOpClaim
import Percolator.Verify.AbstractRewardAccountVerifiedTrace
import Percolator.Verify.AbstractRewardAccountLiveness
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.TypedInsWithdrawExists
import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.AbstractInsWithdrawMinPayout
import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedInsCoreLiveOpsLaw
import Percolator.Verify.TypedBufferNavAndBounty
import Percolator.Verify.AbstractVaultWithdrawPricing
import Percolator.Verify.AbstractVaultWithdrawMarket
import Percolator.Verify.AbstractVaultWithdrawFlat
import Percolator.Verify.AbstractVaultWithdrawWitness
import Percolator.Verify.AbstractVaultWithdrawExistsA
import Percolator.Verify.AbstractVaultWithdrawExistsB
import Percolator.Verify.AbstractVaultWithdrawExistsC
import Percolator.Verify.AbstractVaultWithdrawCpi
import Percolator.Verify.AbstractVaultWithdrawFinal
import Percolator.Verify.TypedDustRouting
import Percolator.Verify.AbstractVaultWithdrawFullA
import Percolator.Verify.AbstractVaultWithdrawFullB
import Percolator.Verify.AbstractVaultWithdrawFullC
import Percolator.Verify.AbstractVaultWithdrawFullD
import Percolator.Verify.AbstractVaultWithdrawFullE
import Percolator.Verify.AbstractVaultWithdrawFullF
import Percolator.Verify.AbstractVaultWithdrawFullG
import Percolator.Verify.AbstractVaultWithdrawFullH
import Percolator.Verify.AbstractVaultWithdrawFullI
import Percolator.Verify.AbstractVaultWithdrawFullJ
import Percolator.Verify.AbstractVaultWithdrawFullK
import Percolator.Verify.AbstractVaultWithdrawFullL
import Percolator.Verify.AbstractVaultWithdrawFullM
import Percolator.Verify.AbstractVaultWithdrawSpotSafetyA
import Percolator.Verify.AbstractVaultWithdrawSpotSafetyB
import Percolator.Verify.AbstractVaultWithdrawSpotSafetyC
import Percolator.Verify.AbstractVaultWithdrawSpotSafetyD
import Percolator.Verify.AbstractVaultWithdrawSpotSafetyE
import Percolator.Verify.TypedVaultSpotAlignedSufficiency
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.AbstractToken2022VaultBase
import Percolator.Verify.AbstractToken2022VaultOps
import Percolator.Verify.AbstractToken2022OpLiqFee
import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.AbstractToken2022Scope
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractToken2022Lifecycle
import Percolator.Verify.AbstractToken2022Vault
import Percolator.Verify.AbstractToken2022Dmp
import Percolator.Verify.AbstractToken2022Trade
import Percolator.Verify.AbstractToken2022LiqFee
import Percolator.Verify.AbstractToken2022LiqTail
import Percolator.Verify.AbstractToken2022Chain
import Percolator.Verify.AbstractToken2022Witness
import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.TypedEntrypointDispatch
import Percolator.Verify.AbstractLiqMultiExistsL
import Percolator.Verify.AbstractWindDownLosingLeg
import Percolator.Verify.AbstractLiqMultiMode1F
import Percolator.Verify.AbstractWindDownLosingComplete
import Percolator.Verify.AbstractWindDownClearClaim
import Percolator.Verify.TypedLiveRefresh
import Percolator.Verify.TypedResolveFrontedDebt
import Percolator.Verify.TypedCorePoolHistoryProjection
import Percolator.Verify.AbstractLiqBankruptcyFee
import Percolator.Verify.AbstractOpenOwnerBase
import Percolator.Verify.AbstractOpenOwnerMatcherDefs
import Percolator.Verify.AbstractOpenOwnerKernelRules
import Percolator.Verify.AbstractOpenOwnerTxRulesA
import Percolator.Verify.AbstractOpenOwnerTxRulesB
import Percolator.Verify.AbstractOpenOwnerTxRulesC
import Percolator.Verify.AbstractOpenOwnerDelta
import Percolator.Verify.AbstractOpenOwnerBandFrame
import Percolator.Verify.AbstractOpenOwnerQuadFrame
import Percolator.Verify.AbstractOpenOwnerTradeCore
import Percolator.Verify.AbstractOpenOwnerTrade
import Percolator.Verify.AbstractOpenOwnerMatcherBand
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix
import Percolator.Verify.AbstractOpenOwnerTok22
import Percolator.Verify.AbstractOpenOwnerInitDex
import Percolator.Verify.AbstractOpenOwnerVaultKeep
import Percolator.Verify.AbstractOpenOwnerVaultOps
import Percolator.Verify.AbstractOpenOwnerSimpleVault
import Percolator.Verify.AbstractOpenOwnerSettle
import Percolator.Verify.AbstractOpenOwnerLiqFee
import Percolator.Verify.AbstractOpenOwnerLiq
import Percolator.Verify.AbstractOpenOwnerMatcherStep
import Percolator.Verify.AbstractOpenOwnerHistory
import Percolator.Verify.AbstractVaultOpenMargin
import Percolator.Verify.AbstractVaultOpenFresh
import Percolator.Verify.AbstractVaultOpenCore
import Percolator.Verify.AbstractVaultOpenTrailBase
import Percolator.Verify.AbstractVaultOpenCpi
import Percolator.Verify.AbstractVaultOpenPay
import Percolator.Verify.AbstractVaultOpenCompose
import Percolator.Verify.AbstractVaultOpenDispatch
import Percolator.Verify.AbstractVaultOpenDelayedData
import Percolator.Verify.AbstractVaultOpenDelayedSafety
import Percolator.Verify.AbstractVaultOpenTrailGeom
import Percolator.Verify.AbstractVaultOpenTrailCodec
import Percolator.Verify.AbstractVaultOpenTrailAccess
import Percolator.Verify.AbstractVaultOpenTrailReloc
import Percolator.Verify.AbstractVaultOpenTrailHelpers
import Percolator.Verify.AbstractVaultOpenTrailFresh
import Percolator.Verify.AbstractVaultOpenTrailMeta
import Percolator.Verify.AbstractVaultOpenTrailSpl
import Percolator.Verify.AbstractVaultOpenTrailCallee
import Percolator.Verify.AbstractVaultOpenTrailFinal
import Percolator.Verify.TypedCloseAccountExists
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import Percolator.Verify.AbstractRewardSettleAndTraceA
import Percolator.Verify.AbstractRewardSettleAndTraceB
import Percolator.Verify.AbstractRewardSettleAndTraceC
import Percolator.Verify.AbstractRewardSettleAndTraceD
import Percolator.Verify.AbstractRewardSettleAndTraceE
import Percolator.Verify.AbstractRewardSettleAndTraceF
import Percolator.Verify.TypedCorePoolNavComplete
import Percolator.Verify.AbstractLiqMultiCompleteD
import Percolator.Verify.AbstractCoreLiveRules
import Percolator.Verify.AbstractCoreLiveInsBuf
import Percolator.Verify.AbstractCoreLiveFields
import Percolator.Verify.AbstractCoreLiveRefresh
import Percolator.Verify.AbstractCoreLiveSweep
import Percolator.Verify.AbstractCoreLiveClaim
import Percolator.Verify.AbstractCoreLiveTradeCore
import Percolator.Verify.AbstractCoreLiveTradeSettle
import Percolator.Verify.AbstractCoreLiveMatcherSetup
import Percolator.Verify.AbstractCoreLiveMatcherPrefix
import Percolator.Verify.AbstractCoreLiveLiqEffects
import Percolator.Verify.AbstractCoreLiveOps
import Percolator.Verify.AbstractCoreLiveFrameVault
import Percolator.Verify.AbstractCoreLiveFrameSimple
import Percolator.Verify.AbstractCoreLiveFrameTrade
import Percolator.Verify.AbstractCoreLiveFrameLiq
import Percolator.Verify.AbstractCoreLiveFrameMatcher
import Percolator.Verify.AbstractVaultDepositPre
import Percolator.Verify.AbstractVaultDepositCpi
import Percolator.Verify.AbstractVaultDepositWitness
import Percolator.Verify.AbstractVaultDepositSpotWitness
import Percolator.Verify.AbstractExactVaultSpecDeposit
import Percolator.Verify.AbstractExactVaultSpecCommit
import Percolator.Verify.AbstractExactVaultSpecAdminExit
import Percolator.Verify.AbstractExactVaultSpecAdminMatcher
import Percolator.Verify.AbstractExactVaultSpecAdminInit
import Percolator.Verify.AbstractExactVaultSpecQueueCancel
import Percolator.Verify.AbstractExactVaultSpecQueueRequest
import Percolator.Verify.AbstractExactVaultSpecSettle
import Percolator.Verify.AbstractExactVaultSpecWithdraw
import Percolator.Verify.AbstractExactVaultSpecTakeoverUse
import Percolator.Verify.AbstractExactVaultSpecTakeoverDeferred
import Percolator.Verify.AbstractVaultCancelUnlockedGuard
import Percolator.Verify.AbstractVaultCancelPendingGuard
import Percolator.Verify.AbstractVaultDustSettleGeom
import Percolator.Verify.AbstractVaultDustSettleGuard
import Percolator.Verify.AbstractVaultDustSettleAccounting
import Percolator.Verify.AbstractVaultDustSettleWitness
import Percolator.Verify.AbstractVaultSettleStage
import Percolator.Verify.AbstractVaultSettleNav
import Percolator.Verify.AbstractVaultSettleBurn
import Percolator.Verify.AbstractVaultSettleFrame
import Percolator.Verify.AbstractVaultSettleBook
import Percolator.Verify.AbstractVaultSettleClear
import Percolator.Verify.AbstractSameSlotPoolVaultSettle
import Percolator.Verify.AbstractVaultQueueNiSettle
import Percolator.Verify.AbstractVaultQueueLiveSettle
import Percolator.Verify.AbstractShareLedgerInsWithdrawA
import Percolator.Verify.AbstractShareLedgerInsWithdrawB
import Percolator.Verify.AbstractShareLedgerInsWithdrawC
import Percolator.Verify.AbstractShareLedgerInsWithdrawD
import Percolator.Verify.AbstractShareLedgerInsWithdrawE
import Percolator.Verify.AbstractShareLedgerVaultDepositA
import Percolator.Verify.AbstractShareLedgerVaultDepositB
import Percolator.Verify.AbstractShareLedgerVaultDepositC
import Percolator.Verify.AbstractShareLedgerVaultDepositD
import Percolator.Verify.AbstractShareLedgerVaultDepositE
import Percolator.Verify.AbstractShareLedgerVaultDepositF
import Percolator.Verify.AbstractShareLedgerVaultDepositG
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitA
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitB
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitC
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitD
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import Percolator.Verify.AbstractShareLedgerVaultTraceA
import Percolator.Verify.AbstractShareLedgerVaultTraceB
import Percolator.Verify.AbstractShareLedgerVaultTraceC
import Percolator.Verify.AbstractShareLedgerVaultTraceD
import Percolator.Verify.AbstractShareLedgerVaultTraceE
import Percolator.Verify.AbstractShareLedgerVaultTraceF
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractLiqLiveSelected
import Percolator.Verify.AbstractLiqLiveFixture
import Percolator.Verify.AbstractLiqLiveWitness
import Percolator.Verify.AbstractAuthenticPoolWitness
import Percolator.Verify.AbstractExactCompanionSpecIns
import Percolator.Verify.AbstractExactCompanionSpecGov
import Percolator.Verify.AbstractExactCompanionSpecInc
import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.TypedCertifiedEvilMatcher
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedLimitMatcher
import Percolator.Verify.TypedCertifiedMatcher
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedOracleAmmMatcher
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.AbstractClearDeadLegWitness
import Percolator.Verify.AbstractGenesisNonFlatExits
import Percolator.Verify.AbstractIncClaimWitness
import Percolator.Verify.AbstractIncSafetyWitness
import Percolator.Verify.AbstractIncInitPoolExists
import Percolator.Verify.AbstractIncSubmitExists
import Percolator.Verify.AbstractInsDelayedAuthExec
import Percolator.Verify.AbstractPoolDelayedExitGenesis
import Percolator.Verify.AbstractBufDelayedWitness
import Percolator.Verify.AbstractInsDelayedExitWitness
import Percolator.Verify.AbstractCpiWitnessMarshal
import Percolator.Verify.AbstractCpiWitnessFrame
import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Verify.AbstractInsResolvedExitWitness
import Percolator.Verify.AbstractLiqSameMktWitness
import Percolator.Verify.AbstractLiqSlotFeeBound
import Percolator.Verify.AbstractOp23CloseShortCor
import Percolator.Verify.AbstractOp23LpGrowWitness
import Percolator.Verify.AbstractOp23SettledCloseLongCor
import Percolator.Verify.AbstractOp23SettledCloseShortCor
import Percolator.Verify.AbstractOp23SettledWitness
import Percolator.Verify.AbstractOpenStepOracleMatcher
import Percolator.Verify.AbstractOpenStepClearTx
import Percolator.Verify.AbstractOpenStepClaimTx
import Percolator.Verify.AbstractOpenStepDelta
import Percolator.Verify.AbstractOpenStepIndexedDelta
import Percolator.Verify.AbstractOracleFieldFrameFinal
import Percolator.Verify.AbstractRewardOpenWitnessFull
import Percolator.Verify.AbstractResolveDebtWitness
import Percolator.Verify.AbstractExactCoreSpecBilateral
import Percolator.Verify.AbstractExactCoreSpecClaimResolved
import Percolator.Verify.AbstractExactCoreSpecClaimResolvedPost
import Percolator.Verify.AbstractExactCoreSpecClearDeadLeg
import Percolator.Verify.AbstractExactCoreSpecClearDeadLegPost
import Percolator.Verify.AbstractExactCoreSpecDuo
import Percolator.Verify.AbstractExactCoreSpecDuoFrame
import Percolator.Verify.AbstractExactCoreSpecLegRaw
import Percolator.Verify.AbstractExactCoreSpecLegSlot
import Percolator.Verify.AbstractExactCoreSpecLiquidate
import Percolator.Verify.AbstractExactCoreSpecLiquidateAdl
import Percolator.Verify.AbstractExactCoreSpecLiquidateFee
import Percolator.Verify.AbstractExactCoreSpecLiquidateFeePrep
import Percolator.Verify.AbstractExactCoreSpecLiquidateMode0
import Percolator.Verify.AbstractExactCoreSpecLiquidateMode1
import Percolator.Verify.AbstractExactCoreSpecMatcherHandler
import Percolator.Verify.AbstractExactCoreSpecMatcherLoop
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractExactCoreSpecRefreshLegPost
import Percolator.Verify.AbstractExactCoreSpecSettle
import Percolator.Verify.AbstractExactCoreSpecSettleFrame
import Percolator.Verify.AbstractExactCoreSpecSettleModel
import Percolator.Verify.AbstractExactCoreSpecSettleNet
import Percolator.Verify.AbstractExactCoreSpecSpread
import Percolator.Verify.AbstractExactCoreSpecSpreadFrame
import Percolator.Verify.AbstractExactCoreSpecTradeCloseStep
import Percolator.Verify.AbstractExactCoreSpecTradeHandler
import Percolator.Verify.AbstractExactCoreSpecTradeHandlerArgs
import Percolator.Verify.AbstractExactCoreSpecTradeHandlerTx
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffFee
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffStep
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffSteps
import Percolator.Verify.AbstractExactCoreSpecTradeNetted
import Percolator.Verify.AbstractExactCoreSpecTradeNettedSteps
import Percolator.Verify.AbstractExactCoreSpecTradeOpenCalc
import Percolator.Verify.AbstractExactCoreSpecTradeOpenFee
import Percolator.Verify.AbstractExactCoreSpecTradeOpenStep
import Percolator.Verify.AbstractResolveDebtBase
import Percolator.Verify.AbstractResolveDebtBase0
import Percolator.Verify.AbstractResolveDebtClaim
import Percolator.Verify.AbstractResolveDebtClaimStep
import Percolator.Verify.AbstractResolveDebtClear
import Percolator.Verify.AbstractResolveDebtClearRest
import Percolator.Verify.AbstractResolveDebtClearTail
import Percolator.Verify.AbstractResolveDebtDmp
import Percolator.Verify.AbstractResolveDebtDmp0
import Percolator.Verify.AbstractResolveDebtDmpOps
import Percolator.Verify.AbstractResolveDebtDust
import Percolator.Verify.AbstractResolveDebtHandoff
import Percolator.Verify.AbstractResolveDebtHandoffTail
import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtLegOps
import Percolator.Verify.AbstractResolveDebtLegRaw
import Percolator.Verify.AbstractResolveDebtLegSlot
import Percolator.Verify.AbstractResolveDebtLiq
import Percolator.Verify.AbstractResolveDebtLiqAdl
import Percolator.Verify.AbstractResolveDebtLiqClose
import Percolator.Verify.AbstractResolveDebtLiqCreditDelta
import Percolator.Verify.AbstractResolveDebtLiqDebitDelta
import Percolator.Verify.AbstractResolveDebtLiqFee
import Percolator.Verify.AbstractResolveDebtLiqFeeStage
import Percolator.Verify.AbstractResolveDebtLiqFinish0
import Percolator.Verify.AbstractResolveDebtLiqFinish1
import Percolator.Verify.AbstractResolveDebtLiqLegRaw
import Percolator.Verify.AbstractResolveDebtLiqMode0
import Percolator.Verify.AbstractResolveDebtLiqMode1
import Percolator.Verify.AbstractResolveDebtLiqMode1Aux
import Percolator.Verify.AbstractResolveDebtLiqPrefix
import Percolator.Verify.AbstractResolveDebtMatcherBase
import Percolator.Verify.AbstractResolveDebtMatcherCommit
import Percolator.Verify.AbstractResolveDebtMatcherFrame
import Percolator.Verify.AbstractResolveDebtMatcherLoop
import Percolator.Verify.AbstractResolveDebtMatcherOp
import Percolator.Verify.AbstractResolveDebtMatcherPre
import Percolator.Verify.AbstractResolveDebtMatcherRun
import Percolator.Verify.AbstractResolveDebtNetted
import Percolator.Verify.AbstractResolveDebtNettedTop
import Percolator.Verify.AbstractResolveDebtRawDelta
import Percolator.Verify.AbstractResolveDebtRawDeltaA
import Percolator.Verify.AbstractResolveDebtRefresh
import Percolator.Verify.AbstractResolveDebtSettle
import Percolator.Verify.AbstractResolveDebtSettleNet
import Percolator.Verify.AbstractResolveDebtSimple
import Percolator.Verify.AbstractResolveDebtSimpleA
import Percolator.Verify.AbstractResolveDebtSimpleB
import Percolator.Verify.AbstractResolveDebtSimpleC
import Percolator.Verify.AbstractResolveDebtSlot
import Percolator.Verify.AbstractResolveDebtSteps
import Percolator.Verify.AbstractResolveDebtT2C
import Percolator.Verify.AbstractResolveDebtT2D
import Percolator.Verify.AbstractResolveDebtT2E
import Percolator.Verify.AbstractResolveDebtT2F0
import Percolator.Verify.AbstractResolveDebtT2FeeA
import Percolator.Verify.AbstractResolveDebtTrace
import Percolator.Verify.AbstractResolveDebtTraceNoSat
import Percolator.Verify.AbstractResolveDebtTradeClose
import Percolator.Verify.AbstractResolveDebtTradeCoreA
import Percolator.Verify.AbstractResolveDebtTradeCoreB0
import Percolator.Verify.AbstractResolveDebtTradeOp
import Percolator.Verify.AbstractResolveDebtTradeOpBase
import Percolator.Verify.AbstractResolveDebtTradeOpCommit
import Percolator.Verify.AbstractResolveDebtTradeOpen
import Percolator.Verify.AbstractResolveDebtTradeOpenTail
import Percolator.Verify.AbstractResolveDebtTradeRules
import Percolator.Verify.AbstractResolveDebtTradeRulesB
import Percolator.Verify.AbstractResolveDebtTradeRulesC
import Percolator.Verify.AbstractResolveDebtTradeRulesD
import Percolator.Verify.AbstractResolveDebtTradeRulesD0
import Percolator.Verify.AbstractResolveDebtTradeRulesE
import Percolator.Verify.AbstractResolveDebtTradeRulesE0
import Percolator.Verify.AbstractResolveDebtTradeRulesF
import Percolator.Verify.AbstractResolveDebtVault
import Percolator.Verify.AbstractResolveDebtWitFix
import Percolator.Verify.AbstractResolveDebtWitKit
import Percolator.Verify.AbstractResolveDebtWitRun
import Percolator.Verify.AbstractResolveDebtWitRunB
import Percolator.Verify.AbstractResolveDebtWitRunC
import Percolator.Verify.AbstractResolveDebtWitSetup
import Percolator.Verify.AbstractResolveDebtWitnessDepIns
import Percolator.Verify.AbstractResolveDebtWitnessDepInsA
import Percolator.Verify.AbstractResolveDebtWitnessEndC
import Percolator.Verify.AbstractResolveDebtWitnessMktPfl
import Percolator.Verify.AbstractResolveDebtWitnessPfl
import Percolator.Verify.AbstractVaultQueueLiveWitness
import Percolator.Verify.AbstractWindDownFlatWitness
import Percolator.Verify.AbstractWinnerFrontedWitness
import Percolator.Verify.AbstractWinnerFrontedMultiLegWitness
import Percolator.Verify.AbstractWinnerFrontedShortWitness
import Percolator.Verify.AbstractWinnerDeferredChain
import Percolator.Verify.AbstractWinnerDeferredWitness
import Percolator.Verify.AbstractWinnerMode4Chain
import Percolator.Verify.AbstractWinnerMode4Witness
import Percolator.Verify.AbstractWinnerPayoutWitness
import Percolator.Verify.AbstractWinnerPayoutGeneral
import Percolator.Verify.AbstractWinnerPayoutStage1
import Percolator.Verify.AbstractWinnerPayoutWithdraw
import Percolator.Verify.TypedResolveWinnerClaim
import Percolator.Verify.TypedResolveWinnerGenesisWitness
import Percolator.Verify.AbstractCoreProofDemo
import Percolator.Verify.AbstractCoreExecWitness
import Percolator.Verify.AbstractCorePoolDemo
import Percolator.Verify.AbstractCore14Demo
import Percolator.Verify.AbstractCoreMaintDemo
import Percolator.Verify.AbstractCoreTradeDemo
import Percolator.Verify.AbstractCore21ForeignFrame
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCore21ForeignInflowData
import Percolator.Verify.AbstractCore21ForeignInflowWitness
import Percolator.Verify.AbstractCompShares
import Percolator.Verify.AbstractCompQueueShares
import Percolator.Verify.AbstractComp6Shares
import Percolator.Verify.AbstractCompLpDemo
import Percolator.Verify.AbstractComp6Demo
import Percolator.Verify.AbstractComp6NonIdentity
import Percolator.Verify.AbstractInsLinkedCpiRefine
import Percolator.Verify.AbstractInsLinkedCpiPool
import Percolator.Verify.AbstractInsLinkedDeposit
import Percolator.Verify.AbstractInsLinkedWithdraw
import Percolator.Verify.AbstractComp6CpiTrace
import Percolator.Verify.AbstractComp6CpiWitness
import Percolator.Verify.AbstractLinkedCpi7Bridge
import Percolator.Verify.AbstractLinkedCpi7Replay
import Percolator.Verify.AbstractLinkedCpi7Other
import Percolator.Verify.AbstractLinkedCpi7Commit
import Percolator.Verify.AbstractLinkedCpi7Finish
import Percolator.Verify.AbstractLinkedCpi7Collateral
import Percolator.Verify.AbstractLinkedCpi7CollateralRefine
import Percolator.Verify.AbstractVaultLinkedDepositTx
import Percolator.Verify.AbstractVaultLinkedDepositStage
import Percolator.Verify.AbstractVaultLinkedDepositCpi
import Percolator.Verify.AbstractVaultLinkedDepositSlots
import Percolator.Verify.AbstractVaultLinkedDepositPre
import Percolator.Verify.AbstractVaultLinkedDeposit
import Percolator.Verify.AbstractVaultLinkedDepositShares
import Percolator.Verify.AbstractComp6VaultCpiTrace
import Percolator.Verify.AbstractComp6VaultCpiWitness
import Percolator.Verify.AbstractComp6VaultMint
import Percolator.Verify.AbstractComp6VaultCpiShares
import Percolator.Verify.AbstractCoreShareFrame
import Percolator.Verify.AbstractCoreShareFrameVault
import Percolator.Verify.AbstractCoreShareFrameSimple
import Percolator.Verify.AbstractCoreShareFrameMaint
import Percolator.Verify.AbstractCoreShareFrameTrade
import Percolator.Verify.AbstractCoreShareFrameAll
import Percolator.Verify.AbstractBufferShortfall
import Percolator.Verify.AbstractBufferShortfallCoexist
import Percolator.Verify.AbstractInsSlippageAndNoSat
import Percolator.Verify.AbstractLiveWinnerOpenSeq
import Percolator.Verify.AbstractResolveAndRewardWitnesses
import Percolator.Verify.AbstractInsAndVaultDelayedExit
import Percolator.Verify.AbstractLiveWinnerHaircut
import Percolator.Verify.AbstractInsPoolWitnesses
import Percolator.Verify.AbstractMode4BothImDispatch
import Percolator.Verify.AbstractWindDownReachablePlan
import Percolator.Verify.AbstractVaultWitnessPack
import Percolator.Verify.AbstractTradeLiqDispatch
import Percolator.Verify.AbstractVaultLpPosPnlWitness
import Percolator.Verify.AbstractVaultLpRequestWitness
import Percolator.Verify.AbstractVaultOpenDelayedFixture
import Percolator.Verify.AbstractVaultOpenDelayedFinal
import Percolator.Verify.AbstractGovToIncApplyWitness
import Percolator.Verify.AbstractGovUnlockCpiPre
import Percolator.Verify.AbstractGovUnlockCpiPost
import Percolator.Verify.AbstractGovUnlockStep
import Percolator.Verify.AbstractGovVaultOpsA
import Percolator.Verify.AbstractGovVaultOp3
import Percolator.Verify.AbstractGovVaultOp4
import Percolator.Verify.AbstractGovVaultOp6
import Percolator.Verify.AbstractGovVaultClose
import Percolator.Verify.AbstractGovVaultCloseB
import Percolator.Verify.AbstractGovSafetyTrace
import Percolator.Verify.AbstractGovPropAuthBase
import Percolator.Verify.AbstractGovPropAuthClose
import Percolator.Verify.AbstractGovPropAuthCloseB
import Percolator.Verify.AbstractGovPropAuthOp3
import Percolator.Verify.AbstractGovPropAuthOp4
import Percolator.Verify.AbstractGovPropAuthOp5
import Percolator.Verify.AbstractGovPropAuthOp10
import Percolator.Verify.AbstractGovPropAuthTrace
import Percolator.Verify.AbstractGovIncApplyTgt
import Percolator.Verify.AbstractGovIncApplyAuth
import Percolator.Verify.AbstractGovSafetyWitness
import Percolator.Verify.AbstractVaultLpWdFlatRun
import Percolator.Verify.AbstractSameSlotPool
import Percolator.Verify.AbstractInsPostResolveExit
import Percolator.Verify.AbstractInsPostResolveWitnessHyps
import Percolator.Verify.AbstractInsPostResolveWitnessPre
import Percolator.Verify.AbstractInsPostResolveWitnessSteps
import Percolator.Verify.AbstractInsPostResolveWitness
import Percolator.Verify.AbstractSealevelLts
import Percolator.Verify.AbstractJustMustExit
import Percolator.Verify.AbstractReadySim
import Percolator.Verify.AbstractEconPotential
import Percolator.Verify.AbstractVaultSovereignModel
import Percolator.Verify.AbstractVaultSovereignMustExit
import Percolator.Verify.AbstractVaultSovereignNav
import Percolator.Verify.AbstractVaultSovereignDispatch
import Percolator.Verify.AbstractVaultSovereignOpenDispatch
import Percolator.Verify.AbstractVaultSovereignOpenFive
import Percolator.Verify.AbstractVaultSovereignConcState
import Percolator.Verify.AbstractVaultSovereignConcTx
import Percolator.Verify.AbstractVaultSovereignConcWd
import Percolator.Verify.AbstractVaultSovereignExit
import Percolator.Verify.AbstractVaultSovereignTrace
import Percolator.Verify.AbstractVaultSovereignWitnessHdr
import Percolator.Verify.AbstractVaultSovereignWitnessCore
import Percolator.Verify.AbstractVaultSovereignWitnessCpi
import Percolator.Verify.AbstractVaultSovereignWitnessBase
import Percolator.Verify.AbstractVaultSovereignWitness
import Percolator.Verify.AbstractVaultSovereignOpenWitness
import Percolator.Verify.AbstractVaultInvExitKit
import Percolator.Verify.AbstractVaultInvExitData
import Percolator.Verify.AbstractVaultInvExitRuns
import Percolator.Verify.AbstractVaultInvExitStates
import Percolator.Verify.AbstractVaultInvExitArm
import Percolator.Verify.AbstractVaultInvExitFill
import Percolator.Verify.AbstractVaultInvExitGate
import Percolator.Verify.AbstractVaultInvExitOpenHdr
import Percolator.Verify.AbstractVaultInvExitOpenSpot
import Percolator.Verify.AbstractVaultInvExitOpenCore
import Percolator.Verify.AbstractVaultInvExitWitness
import Percolator.Verify.AbstractExitTactics
import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractResolvedExitStep
import Percolator.Verify.AbstractResolvedExitGameBase
import Percolator.Verify.AbstractResolvedExitGame
import Percolator.Verify.AbstractResolvedExitFixture
import Percolator.Verify.AbstractResolvedExitFixtureInv
import Percolator.Verify.AbstractResolvedExitCases
import Percolator.Verify.AbstractCoreDustClear
import Percolator.Verify.AbstractExactCoreSpecLiqModel
import Percolator.Verify.AbstractExactCoreSpecLiqAlgebra
import Percolator.Verify.AbstractExactCoreSpecLiqAlgebraLeg
import Percolator.Verify.AbstractExactCoreSpecLiqClose
import Percolator.Verify.AbstractExactCoreSpecLiqLeg
import Percolator.Verify.AbstractExactCoreSpecLiqClear
import Percolator.Verify.AbstractExactCoreSpecLiqSweep
import Percolator.Verify.AbstractExactCoreSpecLiqResolve
import Percolator.Verify.AbstractExactCoreSpecLiqInv
import Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra
import Percolator.Verify.AbstractExactCoreSpecTradeOpenCore
import Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore
import Percolator.Verify.AbstractExactCoreSpecTradeUse
import Percolator.Verify.AbstractExactCoreSpecSettlePnl
import Percolator.Verify.AbstractCoreRelWireTrace
import Percolator.Verify.AbstractExactCoreSpecMode1
import Percolator.Verify.AbstractExactCoreSpecMode1Alloc
import Percolator.Verify.AbstractExactCoreSpecMode1Leg
import Percolator.Verify.AbstractExactCoreSpecNetted
import Percolator.Verify.AbstractExactCoreSpecNettedCall
import Percolator.Verify.AbstractExactCoreSpecNettedCap
import Percolator.Verify.AbstractExactCoreSpecNettedSplit
import Percolator.Verify.AbstractExactCoreSpecNettedUse
import Percolator.Verify.AbstractExactCoreSpecSettleRel
import Percolator.Verify.AbstractExactCoreSpecSettleAlgebra
import Percolator.Verify.AbstractExactCoreSpecSettleLoss
import Percolator.Verify.AbstractExactCoreSpecSettleRelModel
import Percolator.Verify.AbstractExactCoreSpecSettleTail
import Percolator.Verify.AbstractExactCoreSpecSettleWin
import Percolator.Verify.AbstractLiqMode1Base
import Percolator.Verify.AbstractLiqMode1HelpersB
import Percolator.Verify.AbstractLiqMode1StackFrame
import Percolator.Verify.AbstractLiqMode1ExistsC
import Percolator.Verify.AbstractLiqMode1ChainC

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

`TypedKernelSpecs.lean` declares its theorems in `Percolator.Core.Kernels.Specs` and
`TypedKernelInvMkt.lean` in `Percolator.Core.Kernels.Specs.InvMkt`. All other proof modules
live under `Percolator.Verify.*`. Auditing `"Percolator.Core.Kernels.Specs."` and
`"Percolator.Verify."` dynamically covers every theorem across every imported module.
-/

namespace Percolator.Verify.TypedHygieneCheck

open Lean Elab Command

/-- Attach source locations to the names printed by LeanSVM's audit. Its existential
findings use the user name, while its axiom findings use the environment name. -/
private def locateFindings (nsPrefix report : String) : MetaM String := do
  let env ← getEnv
  let mut declarations : Std.HashMap String Name := {}
  for (name, info) in env.constants do
    let userName := (privateToUserName? name).getD name
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo _ := info then
        declarations := declarations.insert name.toString name
        declarations := declarations.insert userName.toString name

  let mut lines := #[]
  for line in report.splitOn "\n" do
    let theoremName := (line.splitOn ": ").head!
    let mut diagnostic := line
    if let some name := declarations[theoremName]? then
      if let some ranges ← findDeclarationRanges? name then
        let moduleName := (← findModuleOf? name).getD env.mainModule
        let file := moduleName.toString.replace "." "/"
        diagnostic := s!"{file}.lean:{ranges.selectionRange.pos.line}: {line}"
    lines := lines.push diagnostic
  return String.intercalate "\n" lines.toList

private def parseHygieneShards : IO Nat := do
  match ← IO.getEnv "PERCOLATOR_HYGIENE_SHARDS" with
  | none => return 8
  | some raw =>
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      return 8
    match trimmed.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid PERCOLATOR_HYGIENE_SHARDS value '{raw}'")

private def verifySubPrefix (userString : String) : Option String :=
  match userString.splitOn "." with
  | "Percolator" :: "Verify" :: seg :: _ :: _ =>
    some ("Percolator.Verify." ++ seg ++ ".")
  | "Percolator" :: "Verify" :: seg :: [] =>
    some ("Percolator.Verify." ++ seg)
  | _ => none

private def collectVerifyBins (env : Environment) (numShards : Nat) :
    Except String (Nat × Array (Nat × Array String)) := do
  let verifyPfx := "Percolator.Verify."
  let mut counts : Std.HashMap String Nat := {}
  let mut expectedTotal := 0
  for (n, info) in env.constants do
    if let .thmInfo _ := info then
      let userName := (Lean.privateToUserName? n).getD n
      let userString := userName.toString
      if userString.startsWith verifyPfx then
        expectedTotal := expectedTotal + 1
        let some sub := verifySubPrefix userString
          | throw s!"Unable to derive sub-prefix for `{userString}`"
        counts := counts.insert sub (counts.getD sub 0 + 1)
  if expectedTotal == 0 then
    throw s!"Statement hygiene audit: 0 theorems matched prefix `{verifyPfx}`."
  let sorted := counts.toArray.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let mut partitionSum := 0
  for (_, cnt) in sorted do
    partitionSum := partitionSum + cnt
  if partitionSum != expectedTotal then
    throw s!"Partition theorem count mismatch: {partitionSum} != {expectedTotal}"
  let binCount := Nat.min numShards sorted.size
  let mut bins : Array (Nat × Array String) := Array.replicate binCount (0, #[])
  for (sub, cnt) in sorted do
    let mut bestIdx := 0
    let mut bestLoad := (bins[0]!).1
    for i in [1:binCount] do
      let load := (bins[i]!).1
      if load < bestLoad then
        bestIdx := i
        bestLoad := load
    bins := bins.modify bestIdx fun (load, pfxs) => (load + cnt, pfxs.push sub)
  return (expectedTotal, bins)

private def parsePassedCounts (stdout : String) : Except String (Nat × Nat) := do
  let passedPfx := "[Hygiene & Axiom Audit PASSED] "
  let mut lineCount := 0
  let mut thmSum := 0
  for line in stdout.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    if !trimmed.startsWith passedPfx then
      throw s!"Unexpected hygiene audit output line: {trimmed}"
    let rest := (trimmed.drop passedPfx.length).toString
    let countTok := (rest.splitOn " ").head!
    let some cnt := countTok.toNat?
      | throw s!"Failed to parse audited theorem count from: {trimmed}"
    lineCount := lineCount + 1
    thmSum := thmSum + cnt
  return (lineCount, thmSum)

private def runSequentialAudit (nsPrefix : String) : TermElabM Bool := do
  try
    LeanSVM.Verify.Hygiene.auditNamespace nsPrefix
    return true
  catch ex =>
    let report ← ex.toMessageData.toString
    let located ← locateFindings nsPrefix report
    logError m!"{nsPrefix}\n{located}"
    return false

private def spawnAuditTask (prefixes : List String)
    (coreCtx : Core.Context) (coreState : Core.State) (metaCtx : Meta.Context) :
    IO (Task (Except IO.Error (String × Unit))) :=
  IO.asTask do
    IO.FS.withIsolatedStreams (isolateStderr := false) do
      let ((), _, _) ← (LeanSVM.Verify.Hygiene.auditNamespaces prefixes).toIO
        coreCtx coreState metaCtx {}
      pure ()

-- Log each failed audit as a build error and continue so all namespaces are checked.
#eval show CommandElabM Unit from liftTermElabM do
  let shards ← parseHygieneShards
  if shards ≤ 1 then
    for nsPrefix in [
      "Percolator.Core.Kernels.Specs.",
      "Percolator.Verify."
    ] do
      let _ ← runSequentialAudit nsPrefix
  else
    let env := (← getEnv).setExporting false
    let (expectedTotal, bins) ← IO.ofExcept <| (collectVerifyBins env shards).mapError IO.userError
    let coreCtx ← readThe Core.Context
    let coreState ← getThe Core.State
    let cleanCoreState : Core.State :=
      { coreState with messages := {}, traceState := {}, cache := {}, infoState := {} }
    let metaCtx ← readThe Meta.Context
    let coreTask ← spawnAuditTask ["Percolator.Core.Kernels.Specs."] coreCtx cleanCoreState metaCtx
    let mut shardTasks := #[]
    for (expectedLoad, pfxs) in bins do
      let t ← spawnAuditTask pfxs.toList coreCtx cleanCoreState metaCtx
      shardTasks := shardTasks.push (expectedLoad, pfxs.size, t)
    let coreRes ← IO.wait coreTask
    match coreRes with
    | .ok (coreOut, ()) =>
      let trimmed := coreOut.trimAscii.toString
      if !trimmed.isEmpty then
        IO.println trimmed
    | .error err =>
      let ok ← runSequentialAudit "Percolator.Core.Kernels.Specs."
      if ok then
        logError m!"Sharded core hygiene audit task failed: {err.toString}"
    let mut firstErr : Option IO.Error := none
    let mut auditedTotal := 0
    let mut countErr : Option String := none
    for (expectedLoad, pfxCount, t) in shardTasks do
      match ← IO.wait t with
      | .ok (shardOut, ()) =>
        match parsePassedCounts shardOut with
        | .ok (lineCount, thmSum) =>
          if lineCount != pfxCount then
            countErr := countErr.orElse fun _ =>
              some s!"Shard line count mismatch: expected {pfxCount}, got {lineCount}"
          else if thmSum != expectedLoad then
            countErr := countErr.orElse fun _ =>
              some s!"Shard theorem count mismatch: audited {thmSum} != expected {expectedLoad}"
          auditedTotal := auditedTotal + thmSum
        | .error msg =>
          countErr := countErr.orElse fun _ => some msg
      | .error err =>
        firstErr := firstErr.orElse fun _ => some err
    if let some err := firstErr then
      let ok ← runSequentialAudit "Percolator.Verify."
      if ok then
        logError m!"Sharded verify hygiene audit task failed: {err.toString}"
    else if let some msg := countErr then
      logError m!"Sharded verify hygiene audit verification failed: {msg}"
    else if auditedTotal != expectedTotal then
      logError m!"Sharded verify theorem count mismatch: audited {auditedTotal} != total {expectedTotal}"
    else
      IO.println (s!"[Hygiene & Axiom Audit PASSED] {auditedTotal} theorems under `Percolator.Verify.` " ++
        s!"({bins.size} shards): 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].")

end Percolator.Verify.TypedHygieneCheck
