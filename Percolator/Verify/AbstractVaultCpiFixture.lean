import Percolator.Verify.AbstractCoreCpiAlgebra

/-! Concrete positive-payout regression inputs, serialized exactly as runtime inputs. -/

namespace Percolator.Verify.AbstractVaultCpiDischarge

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists

private def pkCore : Pubkey := ⟨100, 0, 0, 0⟩

private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩

private def pkMarket : Pubkey := ⟨102, 0, 0, 0⟩

private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩

private def pkDest : Pubkey := ⟨104, 0, 0, 0⟩

private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩

private def pkReceipt : Pubkey := ⟨106, 0, 0, 0⟩

private def pkVault : Pubkey := ⟨107, 0, 0, 0⟩

private def pkPortfolio : Pubkey := ⟨108, 0, 0, 0⟩

private def pkIns : Pubkey := ⟨200, 0, 0, 0⟩

private def pkPv : Pubkey := ⟨201, 0, 0, 0⟩

private def pkTokenVault : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩

private def pkPool (kind : UInt8) : Pubkey :=
  if kind == 0 then ⟨9489718147160650906, 4218328964676077537, 12696625935865390396, 8860290273203341270⟩
  else ⟨16908630496319026849, 16319216020110525484, 1158100330320911923, 3402103403193637063⟩

private def pkAuth : Pubkey :=
  ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩

private def dataImage (words : List (UInt64 × UInt64 × Nat)) (keys : List (UInt64 × Pubkey))
    (n : Nat) : UInt8 :=
  match keys.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + 32) with
  | some kv => pubkeyByte kv.2 (n - kv.1.toNat)
  | none =>
    match words.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + kv.2.2) with
    | some kv => u64Byte kv.2.1 (n - kv.1.toNat)
    | none => 0

private def dexImage : Nat → UInt8 :=
  dataImage [(DexOff.magic, MAGIC_DEX.toUInt64, 4), (DexOff.decimals, 6, 1),
    (DexOff.totalCapital, 2000, 8), (DexOff.vaultBalance, 2000, 8),
    (DexOff.totalInsurance, 2000, 8), (DexOff.totalBuffer, 2000, 8)]
    [(DexOff.quoteMint, pkMint), (DexOff.vaultPda, pkTokenVault)]

private def tokImage (auth : Pubkey) (bal : UInt64) : Nat → UInt8 :=
  dataImage [(64, bal, 8), (108, 1, 1)] [(0, pkMint), (32, auth)]

private def mintImage : Nat → UInt8 := dataImage [(44, 6, 1), (45, 1, 1)] []

private def poolImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(InsPoolOff.poolKind, kind.toUInt64, 1), (InsPoolOff.magic, MAGIC_INS_POOL.toUInt64, 4),
    (InsPoolOff.totalShares, 2000, 8)]
    [(InsPoolOff.percolatorProg, pkCore), (InsPoolOff.dex, pkDex), (InsPoolOff.market, pkMarket),
      (InsPoolOff.quoteMint, pkMint)]

private def insReceiptImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(InsRecOff.magic, MAGIC_INS_RECPT.toUInt64, 4), (InsRecOff.shares, 100, 8)]
    [(InsRecOff.pool, pkPool kind), (InsRecOff.owner, pkOwner)]

private def marketImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(MktOff.magic, MAGIC_MARKET.toUInt64, 4), (poolCashOff kind, 2000, 8)]
    [(MktOff.dex, pkDex), (poolAuthOff kind, pkPool kind)]

private def vaultImage : Nat → UInt8 :=
  dataImage [(PvOff.magic, MAGIC_PVAULT.toUInt64, 4), (PvOff.pdaBump, 3, 1),
    (PvOff.totalShares, 2000, 8)]
    [(PvOff.percProg, pkCore), (PvOff.dex, pkDex), (PvOff.vaultPortfolio, pkPortfolio)]

private def pvReceiptImage : Nat → UInt8 :=
  dataImage [(PvRecOff.magic, MAGIC_PVREC.toUInt64, 4), (PvRecOff.shares, 100, 8)]
    [(PvRecOff.vault, pkVault), (PvRecOff.owner, pkOwner)]

private def portfolioImage : Nat → UInt8 :=
  dataImage [(PflOff.magic, MAGIC_PORTFOLIO.toUInt64, 4), (PflOff.capital, 2000, 8)]
    [(PflOff.dex, pkDex), (PflOff.owner, pkAuth)]

private structure FixtureAcc where
  spec : SerializedAccSpec
  data : Nat → UInt8

private def fixtureAcc (key owner : Pubkey) (len : UInt64) (data : Nat → UInt8 := fun _ => 0)
    (signer : UInt8 := 0) : FixtureAcc :=
  ⟨{ key, owner, dataLen := len, lamports := 1000, isSigner := signer, isWritable := 1 }, data⟩

def insAccounts (kind : UInt8) : List FixtureAcc :=
  [fixtureAcc (pkPool kind) pkIns InsPoolOff.size (poolImage kind),
    fixtureAcc pkReceipt pkIns InsRecOff.size (insReceiptImage kind),
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkMarket pkCore MktOff.size (marketImage kind),
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100),
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0]

def pvAccounts : List FixtureAcc :=
  [fixtureAcc pkVault pkPv PvOff.size vaultImage, fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage,
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100), fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage, fixtureAcc pkAuth systemProgId 0,
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0]

def fixtureSpecs (accs : List FixtureAcc) : List SerializedAccSpec := accs.map (·.spec)

private def fixtureByte (a : FixtureAcc) (rel : Nat) : UInt8 :=
  cpiSlotByte (fun p => a.data p.toNat) a.spec ⟨0, 0, 0, a.spec.dataLen, 0, 0, false, false⟩ rel

private def fixtureSlots (base : Nat) : List FixtureAcc → List (Nat × Nat × FixtureAcc)
  | [] => []
  | a :: rest =>
    let next := base + a.spec.stride.toNat
    (base, next, a) :: fixtureSlots next rest

private def readSlots (r : Nat) : List (Nat × Nat × FixtureAcc) → UInt8
  | [] => 0
  | (lo, hi, a) :: rest => if r < hi then fixtureByte a (r - lo) else readSlots r rest

private def insSlots0 : List (Nat × Nat × FixtureAcc) := fixtureSlots 8 (insAccounts 0)

private def insSlots1 : List (Nat × Nat × FixtureAcc) := fixtureSlots 8 (insAccounts 1)

private def pvSlots : List (Nat × Nat × FixtureAcc) := fixtureSlots 8 pvAccounts

private def fixtureMem (slots : List (Nat × Nat × FixtureAcc)) (len : UInt64) (tot : Nat)
    (op : UInt8) (progId : Pubkey) : Ptr → UInt8 :=
  fun addr =>
    let n := addr.toNat
    if n < ACC_MEM_LO.toNat then 0
    else
      let r := n - ACC_MEM_LO.toNat
      if r < 8 then u64Byte len r
      else if r < 8 + tot then readSlots r slots
      else if r < 8 + tot + 8 then u64Byte 9 (r - (8 + tot))
      else if r == 8 + tot + 8 then op
      else if r < 8 + tot + 17 then u64Byte 1 (r - (8 + tot + 9))
      else if r < 8 + tot + 49 then pubkeyByte progId (r - (8 + tot + 17))
      else 0

private def fixtureState (slots : List (Nat × Nat × FixtureAcc)) (len : UInt64) (tot : Nat)
    (op : UInt8) (progId : Pubkey) : SvmState :=
  { mem := fixtureMem slots len tot op progId, stackSp := STACK_MEM_HI,
    callerProgramId := pubkeyToBytes progId,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore Core.dispatch defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }

def insState (kind : UInt8) : SvmState :=
  fixtureState (if kind == 0 then insSlots0 else insSlots1) 10 104688 2 pkIns

abbrev insAcc (_kind : UInt8) (k : Nat) : AccountView :=
  #[17179869192, 17179879696, 17179890168, 17179900504, 17179910976,
    17179921776, 17179932280, 17179942704, 17179953208, 17179963544][k]?.getD 17179973880

abbrev insIx (_kind : UInt8) : LeanSVM.ByteSlice := ⟨17179973888, 9⟩

abbrev insPid (_kind : UInt8) : Ptr := 17179973897

def pvState : SvmState := fixtureState pvSlots 11 115688 3 pkPv

abbrev pvAcc (k : Nat) : AccountView :=
  #[17179869192, 17179879832, 17179890320, 17179900656, 17179911160, 17179921632,
    17179932944, 17179943280, 17179953704, 17179964208, 17179974544][k]?.getD 17179984880

abbrev pvIx : LeanSVM.ByteSlice := ⟨17179984888, 9⟩

abbrev pvPid : Ptr := 17179984897

def pvAccs : Accs :=
  ⟨pvAcc 0, pvAcc 1, pvAcc 2, pvAcc 3, pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 7, pvAcc 8, pvAcc 9, pvAcc 10⟩

theorem valid_of_fin {s : SvmState} {specs : List SerializedAccSpec} {n : Nat}
    (h2 : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + (9 : UInt64).toNat + 32 < 2 ^ 64)
    (h3 : specs.length < 2 ^ 64) (h4 : s.readU64 ACC_MEM_LO = UInt64.ofNat specs.length) (hl : specs.length = n)
    (h5 : ∀ j : Fin n, ValidAccSlot s (accPtr ACC_MEM_LO specs j.val) (specs[j.val]'(hl.symm ▸ j.isLt)))
    (h6 : s.readU64 (afterAccsPtr ACC_MEM_LO specs) = 9) :
    ValidSerializedInput s ACC_MEM_LO specs 9 :=
  ⟨Nat.le_refl _, h2, h3, h4, fun k hk => h5 ⟨k, hl ▸ hk⟩, h6⟩

abbrev CoreSplProp (s : SvmState) (dex tokProg vault mint destTok : AccountView) : Prop :=
  accKey s tokProg = splTokenProgId ∧
  s.readU64 (vault + ABI.accDataLenOffset) = 165 ∧
  s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧
  s.readU64 (destTok + ABI.accDataLenOffset) = 165 ∧
  accOwner s vault = splTokenProgId ∧
  accOwner s mint = splTokenProgId ∧
  accOwner s destTok = splTokenProgId ∧
  s.mem (mint.dataPtr + 45) = 1 ∧
  s.mem (mint.dataPtr + 44) = s.mem (dex.dataPtr + DexOff.decimals) ∧
  s.mem (vault.dataPtr + 108) = 1 ∧
  s.mem (destTok.dataPtr + 108) = 1 ∧
  readPubkey s vault.dataPtr = accKey s mint ∧
  readPubkey s destTok.dataPtr = accKey s mint ∧
  s.readU32 (vault.dataPtr + 109) = 0 ∧
  s.readU32 (destTok.dataPtr + 109) = 0 ∧
  readPubkey s (vault.dataPtr + 32) = accKey s vault ∧
  (s.readU32 (vault.dataPtr + 72) ≠ 1 ∨ readPubkey s (vault.dataPtr + 76) ≠ accKey s vault) ∧
  (1 : UInt64).toNat ≤ (splBalance s vault).toNat ∧
  (splBalance s destTok).toNat + (1 : UInt64).toNat < 2 ^ 64

end Percolator.Verify.AbstractVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCpiDischarge."
