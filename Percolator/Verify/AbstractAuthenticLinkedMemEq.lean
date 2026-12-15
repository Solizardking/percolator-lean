import Percolator.Verify.AbstractAuthenticLinkedMarshal

/-!
Pure byte-level and list-level marshaling equivalence lemmas comparing `marshalCpiCalleeMem`
against `serializeMem` and `txAccSpecsAux` for non-duplicate 7-account Core CPIs.
-/
namespace Percolator.Verify.AbstractAuthenticLinkedMemEq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Verify.AbstractAuthenticLinkedMarshal

theorem findKeyIdx_none_of_not_mem {k : Pubkey} :
    ∀ {xs : List Pubkey}, k ∉ xs → findKeyIdx k xs = none := by
  intro xs h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hbx : (x == k) = false := beq_false_of_ne fun heq => h (heq ▸ List.mem_cons_self)
    simp only [findKeyIdx, hbx, Bool.false_eq_true, ↓reduceIte]
    rw [ih fun hm => h (List.mem_cons_of_mem x hm)]
    rfl

theorem txAccSpecs_of_nodup (c : Chain) (allMetas : List TxAccMeta) (sg : List Pubkey) :
    ∀ (seen : List Pubkey) (ms : List TxAccMeta),
      (seen.reverse ++ ms.map TxAccMeta.key).Nodup →
      txAccSpecsAux c allMetas sg seen ms = ms.map fun m =>
        let a := c.acctOrEmpty m.key
        { isDup := false, dupIdx := ABI.nonDupMarker,
          isSigner := if sg.contains m.key then 1 else 0,
          isWritable := if metaIsWritable allMetas m.key then 1 else 0,
          isExecutable := if a.executable then 1 else 0,
          key := m.key, owner := a.owner, lamports := a.lamports,
          dataLen := UInt64.ofNat a.data.size } := by
  intro seen ms hNd
  induction ms generalizing seen with
  | nil => rfl
  | cons m rest ih =>
    have hNot : m.key ∉ seen.reverse := fun hm =>
      (List.nodup_append.mp hNd).2.2 m.key hm m.key List.mem_cons_self rfl
    unfold txAccSpecsAux
    simp only [findKeyIdx_none_of_not_mem hNot]
    congr 1
    apply ih (m.key :: seen)
    have hEq : (m.key :: seen).reverse ++ rest.map TxAccMeta.key =
        seen.reverse ++ (m.key :: rest.map TxAccMeta.key) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hEq]
    exact hNd

private theorem cpiSlotByte_eq_slotByte {mem : UInt64 → UInt8} {spec : SerializedAccSpec}
    {info : CpiAccountInfo} {data : ByteArray} {rel : Nat} (hNd : spec.isDup = false)
    (hSz : info.dataLen.toNat = data.size)
    (hBytes : ∀ d, d < info.dataLen.toNat → mem (info.dataPtr + UInt64.ofNat d) = byteArrayRead data d) :
    cpiSlotByte mem spec info rel = slotByte spec data rel := by
  unfold cpiSlotByte slotByte
  simp only [hNd, Bool.false_eq_true, ↓reduceIte, hSz]
  by_cases h0 : (rel == 0) = true
  · simp [h0]
  · by_cases h1 : (rel == 1) = true
    · simp [h0, h1]
    · by_cases h2 : (rel == 2) = true
      · simp [h0, h1, h2]
      · by_cases h3 : (rel == 3) = true
        · simp [h0, h1, h2, h3]
        · by_cases h8 : rel < 8
          · simp [h0, h1, h2, h3, h8]
          · by_cases h40 : rel < 40
            · simp [h0, h1, h2, h3, h8, h40]
            · by_cases h72 : rel < 72
              · simp [h0, h1, h2, h3, h8, h40, h72]
              · by_cases h80 : rel < 80
                · simp [h0, h1, h2, h3, h8, h40, h72, h80]
                · by_cases h88 : rel < 88
                  · simp [h0, h1, h2, h3, h8, h40, h72, h80, h88]
                  · by_cases hd : rel < 88 + data.size
                    · simp only [h0, h1, h2, h3, h8, h40, h72, h80, h88, hd, ↓reduceIte]
                      exact hBytes (rel - 88) (by omega)
                    · simp [h0, h1, h2, h3, h8, h40, h72, h80, h88, hd]

theorem readCpiAccsMem_eq_readAccsMem {mem : UInt64 → UInt8} {c : Chain} :
    ∀ (infos : List CpiAccountInfo) (ms : List TxAccMeta) (specs : List SerializedAccSpec) (rel : Nat)
      (hl1 : infos.length = ms.length) (hl2 : ms.length = specs.length),
      (∀ (i : Nat) (hi : i < infos.length),
        let info := infos[i]'hi
        let m := ms[i]'(hl1 ▸ hi)
        let spec := specs[i]'(hl2 ▸ hl1 ▸ hi)
        spec.isDup = false ∧ info.dataLen.toNat = (c.acctOrEmpty m.key).data.size ∧
        ∀ d, d < info.dataLen.toNat →
          mem (info.dataPtr + UInt64.ofNat d) = byteArrayRead (c.acctOrEmpty m.key).data d) →
      readCpiAccsMem mem rel (infos.zip specs) = readAccsMem c rel (ms.zip specs) := by
  intro infos
  induction infos with
  | nil =>
    intro ms specs rel hl1 hl2 h
    cases ms with
    | nil => rfl
    | cons m ms' => simp at hl1
  | cons info rest ih =>
    intro ms specs rel hl1 hl2 h
    cases ms with
    | nil => simp at hl1
    | cons m ms' =>
      cases specs with
      | nil => simp at hl2
      | cons spec specs' =>
        have h0 := h 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        obtain ⟨hNd, hSz, hBytes⟩ := h0
        rw [List.zip_cons_cons, List.zip_cons_cons]
        rw [readCpiAccsMem, readAccsMem]
        rw [cpiSlotByte_eq_slotByte (spec := spec) (info := info) hNd hSz hBytes]
        by_cases hlt : rel < spec.stride.toNat
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]
          exact ih ms' specs' (rel - spec.stride.toNat)
            (by simpa using hl1) (by simpa using hl2) (by
              intro i hi
              have := h (i + 1) (by simpa using hi)
              simpa using this)

theorem byteArrayRead_ix9 (op : UInt8) (amt : UInt64) (i : Nat) (hi : i < 9) :
    byteArrayRead (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)) i =
      if i = 0 then op else u64Byte amt (i - 1) := by
  unfold byteArrayRead
  have hSz : (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)).size = 9 := by
    simp [ByteArray.size, u64ToLeBytes]
  simp only [hSz, hi, ↓reduceDIte]
  have hElem : ∀ k : Fin 9,
      (#[op] ++ (u64ToLeBytes amt).toArray)[k.val]'(by
        simp only [Array.size_append, List.size_toArray, u64ToLeBytes]
        exact k.isLt) =
      if k.val = 0 then op else u64Byte amt (k.val - 1) := by
    intro ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [u64ToLeBytes, u64Byte]
  exact hElem ⟨i, hi⟩

theorem memRead_ix9_byte {mem : UInt64 → UInt8} {p : Ptr} {op : UInt8} {amt : UInt64}
    (hNW : p.toNat + 9 ≤ 2 ^ 64) (hOp : mem p = op) (hAmt : memReadU64 mem (p + 1) = amt)
    (i : Nat) (hi : i < 9) :
    mem (p + UInt64.ofNat i) = byteArrayRead (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)) i := by
  rw [byteArrayRead_ix9 op amt i hi]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hP1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by omega)
  have hBytes : memReadBytes mem (p + 1) 8 = u64ToLeBytes amt := by
    rw [← hAmt]
    exact memReadBytes_8_eq_u64ToLeBytes mem (p + 1)
  have hElem (k : Nat) (hk : k < 8) : mem (p + 1 + UInt64.ofNat k) = u64Byte amt k := by
    have hB := congrArg (fun xs => xs[k]?) hBytes
    have hL : (memReadBytes mem (p + 1) 8)[k]? = some (mem (p + 1 + UInt64.ofNat k)) := by
      have hStep (m : Nat) (q : Ptr) (j : Nat) (hj : j < m) :
          (memReadBytes mem q m)[j]? = some (mem (q + UInt64.ofNat j)) := by
        induction m generalizing q j with
        | zero => omega
        | succ m ih =>
          cases j with
          | zero => simp [memReadBytes, show UInt64.ofNat 0 = 0 from rfl]
          | succ j' =>
            simp only [memReadBytes, List.getElem?_cons_succ]
            rw [ih (q + 1) j' (by omega), u64_add_assoc]
            have h1j : (1 : UInt64) + UInt64.ofNat j' = UInt64.ofNat (j' + 1) := by
              rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
            rw [h1j]
      exact hStep 8 (p + 1) k hk
    have hR : (u64ToLeBytes amt)[k]? = some (u64Byte amt k) := by
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [u64ToLeBytes, u64Byte]
    rw [hL, hR] at hB
    exact Option.some.inj hB
  cases i with
  | zero => simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, ↓reduceIte] using hOp
  | succ i' =>
    have hEqA : p + UInt64.ofNat (i' + 1) = p + 1 + UInt64.ofNat i' := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), hP1]
      omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hEqA]
    exact hElem i' (by omega)

theorem marshalCpiCalleeMem_eq_serializeMem {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cMid : Chain} {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {coreId : Pubkey}
    {op : UInt8} {amt : UInt64}
    (hRes : resolveCpiInfos mem inv = some inv.infos)
    (hSpecs : cpiCalleeAccSpecs mem inv = txAccSpecs cMid cpiMetas cpiSg)
    (hLenI : inv.infos.length = cpiMetas.length)
    (hDLen : inv.dataLen = 9) (hNW : inv.dataPtr.toNat + 9 ≤ 2 ^ 64)
    (hOp : mem inv.dataPtr = op) (hAmt : memReadU64 mem (inv.dataPtr + 1) = amt)
    (hAccs : ∀ (i : Nat) (hi : i < inv.infos.length),
      let info := inv.infos[i]'hi
      let m := cpiMetas[i]'(hLenI ▸ hi)
      let spec := (txAccSpecs cMid cpiMetas cpiSg)[i]'(by
        rw [txAccSpecs_length]
        omega)
      spec.isDup = false ∧ info.dataLen.toNat = (cMid.acctOrEmpty m.key).data.size ∧
      ∀ d, d < info.dataLen.toNat →
        mem (info.dataPtr + UInt64.ofNat d) = byteArrayRead (cMid.acctOrEmpty m.key).data d) :
    marshalCpiCalleeMem coreId mem inv =
      serializeMem cMid cpiMetas cpiSg (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)) coreId := by
  funext addr
  unfold marshalCpiCalleeMem serializeMem
  have hIxSz : (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)).size = 9 := by
    simp [ByteArray.size, u64ToLeBytes]
  have hDLU64 : inv.dataLen = UInt64.ofNat (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)).size := by
    rw [hDLen, hIxSz]
    rfl
  have hOf9 : (UInt64.ofNat 9).toNat = 9 := rfl
  simp only [hRes, Option.getD_some, hSpecs, hIxSz, hDLU64, hOf9]
  by_cases hLo : addr.toNat < ACC_MEM_LO.toNat
  · simp [hLo]
  · simp only [hLo, ↓reduceIte]
    generalize addr.toNat - ACC_MEM_LO.toNat = r
    by_cases h8 : r < 8
    · simp [h8]
    · simp only [h8, ↓reduceIte]
      by_cases hA : r < 8 + totalAccsBytes (txAccSpecs cMid cpiMetas cpiSg)
      · simp only [hA, ↓reduceIte]
        exact readCpiAccsMem_eq_readAccsMem inv.infos cpiMetas (txAccSpecs cMid cpiMetas cpiSg) (r - 8)
          hLenI (txAccSpecs_length cMid cpiMetas cpiSg).symm hAccs
      · simp only [hA, ↓reduceIte]
        by_cases hL : r < 8 + totalAccsBytes (txAccSpecs cMid cpiMetas cpiSg) + 8
        · simp [hL]
        · simp only [hL, ↓reduceIte]
          by_cases hIx : r < 8 + totalAccsBytes (txAccSpecs cMid cpiMetas cpiSg) + 8 + 9
          · simp only [hIx, ↓reduceIte]
            exact memRead_ix9_byte hNW hOp hAmt (r - (8 + totalAccsBytes (txAccSpecs cMid cpiMetas cpiSg) + 8))
              (by omega)
          · simp [hIx]

end Percolator.Verify.AbstractAuthenticLinkedMemEq
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedMemEq."
