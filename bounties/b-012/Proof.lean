import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- A computation that either succeeds with postcondition `P`, or fails with a nonzero code. -/
private def Good (m : SolanaM Unit) (s : SvmState) (P : SvmState → Prop) : Prop :=
  (∀ s', m s = .ok () s' → P s') ∧ ∀ code s', m s = .err code s' → code ≠ 0

/-- A read-only step: success leaves the state unchanged and yields `Q`; failure code is nonzero. -/
private def Step {α : Type} (m : SolanaM α) (s : SvmState) (Q : α → Prop) : Prop :=
  (∀ a s', m s = .ok a s' → s' = s ∧ Q a) ∧ ∀ code s', m s = .err code s' → code ≠ 0

private theorem good_bind_step {α : Type} {m : SolanaM α} {f : α → SolanaM Unit}
    {s : SvmState} {Q : α → Prop} {P : SvmState → Prop}
    (hm : Step m s Q) (hf : ∀ a, Q a → Good (f a) s P) : Good (m >>= f) s P := by
  constructor
  · intro s' h
    cases hms : m s with
    | err code s1 =>
      simp only [Bind.bind, SolanaM.bind, hms] at h
      cases h
    | ok a s1 =>
      obtain ⟨rfl, hQ⟩ := hm.1 a s1 hms
      simp only [Bind.bind, SolanaM.bind, hms] at h
      exact (hf a hQ).1 s' h
  · intro code s' h
    cases hms : m s with
    | err c s1 =>
      simp only [Bind.bind, SolanaM.bind, hms] at h
      cases h
      exact hm.2 _ _ hms
    | ok a s1 =>
      obtain ⟨rfl, hQ⟩ := hm.1 a s1 hms
      simp only [Bind.bind, SolanaM.bind, hms] at h
      exact (hf a hQ).2 code s' h

private theorem step_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s : SvmState} {Q : α → Prop} {R : β → Prop}
    (hm : Step m s Q) (hf : ∀ a, Q a → Step (f a) s R) : Step (m >>= f) s R := by
  constructor
  · intro b s' h
    cases hms : m s with
    | err code s1 =>
      simp only [Bind.bind, SolanaM.bind, hms] at h
      cases h
    | ok a s1 =>
      obtain ⟨rfl, hQ⟩ := hm.1 a s1 hms
      simp only [Bind.bind, SolanaM.bind, hms] at h
      exact (hf a hQ).1 b s' h
  · intro code s' h
    cases hms : m s with
    | err c s1 =>
      simp only [Bind.bind, SolanaM.bind, hms] at h
      cases h
      exact hm.2 _ _ hms
    | ok a s1 =>
      obtain ⟨rfl, hQ⟩ := hm.1 a s1 hms
      simp only [Bind.bind, SolanaM.bind, hms] at h
      exact (hf a hQ).2 code s' h

private theorem step_require {cond : Bool} {code : UInt64} (hcode : code ≠ 0) (s : SvmState) :
    Step (SolanaM.require cond code) s (fun _ => cond = true) := by
  constructor
  · intro u s' h
    exact ⟨((require_ok_iff cond code u s s').mp h).2, ((require_ok_iff cond code u s s').mp h).1⟩
  · intro c s' h
    cases cond <;> simp [SolanaM.require, SolanaM.fail, SolanaM.pure] at h
    · obtain ⟨rfl, -⟩ := h
      exact hcode

private theorem step_require_true {cond : Bool} {code : UInt64} (hcode : code ≠ 0) (s : SvmState) :
    Step (SolanaM.require cond code) s (fun _ => True) :=
  ⟨fun u s' h => ⟨((require_ok_iff cond code u s s').mp h).2, trivial⟩,
   (step_require hcode s).2⟩

private theorem step_rawLoadU64 (ptr : Ptr) (s : SvmState) :
    Step (rawLoadU64 ptr) s (fun v => v = s.readU64 ptr) := by
  constructor
  · intro v s' h
    unfold rawLoadU64 at h
    cases h
    exact ⟨rfl, rfl⟩
  · intro c s' h
    unfold rawLoadU64 at h
    cases h

private theorem step_rawLoadU8 (ptr : Ptr) (s : SvmState) :
    Step (rawLoadU8 ptr) s (fun v => v = s.readU8 ptr) := by
  constructor
  · intro v s' h
    unfold rawLoadU8 at h
    cases h
    exact ⟨rfl, rfl⟩
  · intro c s' h
    unfold rawLoadU8 at h
    cases h

private theorem step_pure {α : Type} (a : α) (s : SvmState) :
    Step (Pure.pure a : SolanaM α) s (fun v => v = a) := by
  constructor
  · intro v s' h
    simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro c s' h
    simp only [Pure.pure, SolanaM.pure] at h
    cases h

private theorem step_true_of_step {α : Type} {m : SolanaM α} {s : SvmState} {Q : α → Prop}
    (hm : Step m s Q) : Step m s (fun _ => True) :=
  ⟨fun a s' h => ⟨(hm.1 a s' h).1, trivial⟩, hm.2⟩

private theorem step_nextCursor (acc : AccountView) (s : SvmState) :
    Step (AccountView.nextCursor acc) s (fun _ => True) := by
  unfold AccountView.nextCursor
  apply step_bind (step_true_of_step (step_rawLoadU8 acc s))
  intro dup _
  by_cases hd : dup == ABI.nonDupMarker
  · simp only [hd]
    apply step_bind (step_true_of_step (step_rawLoadU64 (acc + ABI.accDataLenOffset) s))
    intro dlen _
    exact step_true_of_step (step_pure _ s)
  · simp only [hd]
    exact step_true_of_step (step_pure _ s)

private theorem step_nextCursor_eq {acc authority : AccountView} {s : SvmState}
    (h : AccountView.nextCursor acc s = .ok authority s) :
    Step (AccountView.nextCursor acc) s (fun next => next = authority) := by
  constructor
  · intro next s' hok
    rw [h] at hok
    cases hok
    exact ⟨rfl, rfl⟩
  · intro c s' herr
    rw [h] at herr
    cases herr

private theorem step_skipAccounts : ∀ (n : Nat) (k : UInt64), k.toNat = n →
    ∀ (cursor : Ptr) (s : SvmState), Step (Input.skipAccounts cursor k) s (fun _ => True)
  | 0, k, hk, cursor, s => by
      have hk0 : k = 0 := UInt64.toNat_inj.mp (by rw [hk]; rfl)
      subst hk0
      unfold Input.skipAccounts
      simp only [↓reduceDIte]
      exact step_true_of_step (step_pure cursor s)
  | n + 1, k, hk, cursor, s => by
      unfold Input.skipAccounts
      by_cases hk0 : k = 0
      · subst hk0
        simp at hk
      · simp only [hk0, ↓reduceDIte]
        apply step_bind (step_nextCursor cursor s)
        intro next _
        apply step_skipAccounts n (k - 1) _ next s
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hle : (1 : UInt64) ≤ k := by
          rw [UInt64.le_iff_toNat_le, h1, hk]
          omega
        rw [UInt64.toNat_sub_of_le _ _ hle, h1, hk]
        omega

private theorem step_parse2 {input authority : Ptr} {state : SvmState}
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state) :
    Step (Input.parse2 input) state
      (fun t => t.1 = Input.firstAccount input ∧ t.2.1 = authority) := by
  unfold Input.parse2 Input.numAccounts
  apply step_bind (step_true_of_step (step_rawLoadU64 input state))
  intro n _
  apply step_bind (step_require_true (by decide) state)
  intro _ _
  apply step_bind (step_nextCursor_eq second)
  intro acc1 hacc1
  apply step_bind (step_nextCursor acc1 state)
  intro after1 _
  apply step_bind (step_skipAccounts (n - 2).toNat (n - 2) rfl after1 state)
  intro after _
  apply step_bind (step_true_of_step (step_rawLoadU64 after state))
  intro ixLen _
  exact ⟨fun t s' h => by
      simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
      exact ⟨h.2.symm, by rw [← h.1]; exact ⟨rfl, hacc1⟩⟩,
    fun c s' h => by
      simp only [Pure.pure, SolanaM.pure] at h
      cases h⟩

private theorem step_requireSigner (acc : AccountView) (s : SvmState) :
    Step (AccountView.requireSigner acc) s
      (fun _ => s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0) := by
  unfold AccountView.requireSigner AccountView.isSigner
  apply step_bind (Q := fun ok : Bool => ok = (s.readU8 (acc + ABI.accIsSignerOffset) != 0))
  · apply step_bind (step_rawLoadU8 (acc + ABI.accIsSignerOffset) s)
    intro b hb
    exact ⟨fun v s' h => by
        simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
        exact ⟨h.2.symm, by rw [← h.1, hb]⟩,
      fun c s' h => by
        simp only [Pure.pure, SolanaM.pure] at h
        cases h⟩
  · intro ok hok
    have := step_require (s := s) (cond := ok) (code := Err.missingRequiredSignature) (by decide)
    refine ⟨fun u s' h => ⟨(this.1 u s' h).1, ?_⟩, this.2⟩
    have hcond := (this.1 u s' h).2
    dsimp only at hcond ⊢
    rw [hok] at hcond
    exact bne_iff_ne.mp hcond

private theorem step_pubkeyEq (p1 p2 : Ptr) (s : SvmState) :
    Step (pubkeyEq p1 p2) s (fun b => b = decide (readPubkey s p1 = readPubkey s p2)) := by
  constructor
  · intro b s' h
    obtain ⟨hb, hs⟩ := (pubkeyEq_ok_iff p1 p2 b s s').mp h
    exact ⟨hs, hb⟩
  · intro c s' h
    have hok : pubkeyEq p1 p2 s =
        .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
      (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩
    rw [hok] at h
    cases h

private theorem step_requireKeyEq {p1 p2 : Ptr} {err : UInt64} (herr : err ≠ 0) (s : SvmState) :
    Step (requireKeyEq p1 p2 err) s (fun _ => readPubkey s p1 = readPubkey s p2) := by
  unfold requireKeyEq
  apply step_bind (step_pubkeyEq p1 p2 s)
  intro b hb
  have := step_require (s := s) (cond := b) (code := err) herr
  refine ⟨fun u s' h => ⟨(this.1 u s' h).1, ?_⟩, this.2⟩
  have hcond := (this.1 u s' h).2
  dsimp only at hcond ⊢
  rw [hb] at hcond
  exact of_decide_eq_true hcond

private theorem step_requireNonDup (acc : AccountView) (s : SvmState) :
    Step (AccountView.requireNonDup acc) s (fun _ => True) := by
  unfold AccountView.requireNonDup
  apply step_bind (step_true_of_step (step_rawLoadU8 acc s))
  intro _ _
  exact step_require_true (by decide) s

private theorem step_requireWritable (acc : AccountView) (s : SvmState) :
    Step (AccountView.requireWritable acc) s (fun _ => True) := by
  unfold AccountView.requireWritable AccountView.isWritable
  apply step_bind (Q := fun _ : Bool => True)
  · apply step_bind (step_true_of_step (step_rawLoadU8 (acc + ABI.accIsWritableOffset) s))
    intro b _
    exact step_true_of_step (step_pure _ s)
  · intro _ _
    exact step_require_true (by decide) s

private theorem step_dataLen (acc : AccountView) (s : SvmState) :
    Step (AccountView.dataLen acc) s (fun _ => True) := by
  unfold AccountView.dataLen
  exact step_true_of_step (step_rawLoadU64 _ s)

private theorem step_loadU64 (ptr off : UInt64) (s : SvmState) :
    Step (loadU64 ptr off) s (fun _ => True) := by
  unfold loadU64
  exact step_true_of_step (step_rawLoadU64 _ s)

private theorem step_readDataU64 (acc : AccountView) (off : UInt64) (s : SvmState) :
    Step (AccountView.readDataU64 acc off) s (fun _ => True) := by
  unfold AccountView.readDataU64
  exact step_true_of_step (step_rawLoadU64 _ s)

private theorem good_fail {code : UInt64} (hcode : code ≠ 0) (s : SvmState)
    (P : SvmState → Prop) : Good (SolanaM.fail code) s P := by
  constructor
  · intro s' h
    unfold SolanaM.fail at h
    cases h
  · intro c s' h
    unfold SolanaM.fail at h
    cases h
    exact hcode

private theorem good_rawStoreU64 (ptr : Ptr) (v : UInt64) (s : SvmState)
    {P : SvmState → Prop} (hP : ∀ s', P s') : Good (rawStoreU64 ptr v) s P := by
  constructor
  · intro s' _
    exact hP s'
  · intro c s' h
    unfold rawStoreU64 at h
    cases h

private theorem good_bind_unit {f : Unit → SolanaM Unit} {s : SvmState}
    {P : SvmState → Prop} {m : SolanaM Unit}
    (hm : Good m s (fun s1 => Good (f ()) s1 P)) : Good (m >>= f) s P := by
  constructor
  · intro s' h
    cases hms : m s with
    | err code s1 =>
      simp only [Bind.bind, SolanaM.bind, hms] at h
      cases h
    | ok u s1 =>
      cases u
      simp only [Bind.bind, SolanaM.bind, hms] at h
      exact (hm.1 s1 hms).1 s' h
  · intro code s' h
    cases hms : m s with
    | err c s1 =>
      simp only [Bind.bind, SolanaM.bind, hms] at h
      cases h
      exact hm.2 _ _ hms
    | ok u s1 =>
      cases u
      simp only [Bind.bind, SolanaM.bind, hms] at h
      exact (hm.1 s1 hms).2 code s' h

private theorem step_reserve (budget perRequest reserved expected sequence amount : UInt64)
    (s : SvmState) :
    Step (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) s
      (fun _ => True) := by
  unfold Foundra.SpendQuota.reserve
  by_cases h1 : sequence ≠ expected <;> by_cases h2 : amount = 0 ∨ perRequest < amount <;>
    by_cases h3 : reserved + amount < reserved ∨ expected + 1 ≤ expected <;>
    by_cases h4 : budget < reserved + amount <;>
    simp [h1, h2, h3, h4, SolanaM.fail, SolanaM.pure, Step,
      Foundra.SpendQuota.unexpectedSequence, Foundra.SpendQuota.invalidAmount,
      Foundra.SpendQuota.budgetExceeded, Err.arithmeticOverflow]

private theorem good_initializeQuota {quota authority : AccountView}
    {budget perRequest : UInt64} {state : SvmState} {P : SvmState → Prop}
    (hinit : state.readU64 (AccountView.dataPtr quota) ≠ 0) :
    Good (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) state P := by
  have h := Foundra.SpendQuota.initializeQuotaRejectsInitialized quota authority budget
    perRequest state hinit
  constructor
  · intro s' hok
    have hrun : SolanaM.runEntry
        (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) state = (0, s') := by
      unfold SolanaM.runEntry
      rw [hok]
    rw [hrun] at h
    dsimp only at h
    exact absurd h.1 (by decide)
  · intro code s' herr
    have hrun : SolanaM.runEntry
        (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) state =
        (code, s') := by
      unfold SolanaM.runEntry
      rw [herr]
    rw [hrun] at h
    dsimp only at h
    exact h.1

private theorem good_reserveQuota {quota authority : AccountView}
    {sequence amount : UInt64} {state : SvmState} {P : SvmState → Prop}
    (hP : readPubkey state
        (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) → ∀ s', P s') :
    Good (Foundra.SpendQuota.reserveQuota quota authority sequence amount) state P := by
  unfold Foundra.SpendQuota.reserveQuota
  apply good_bind_step (step_readDataU64 quota 0 state)
  intro version _
  apply good_bind_step (step_require_true (by decide) state)
  intro _ _
  apply good_bind_step (step_requireKeyEq (by decide) state)
  intro _ hkey
  apply good_bind_step (step_readDataU64 quota Foundra.SpendQuota.budgetOffset state)
  intro budget _
  apply good_bind_step (step_readDataU64 quota Foundra.SpendQuota.perRequestOffset state)
  intro perRequest _
  apply good_bind_step (step_readDataU64 quota Foundra.SpendQuota.reservedOffset state)
  intro reserved _
  apply good_bind_step (step_readDataU64 quota Foundra.SpendQuota.sequenceOffset state)
  intro expected _
  apply good_bind_step (step_reserve budget perRequest reserved expected sequence amount state)
  intro values _
  obtain ⟨total, following⟩ := values
  unfold AccountView.writeDataU64
  apply good_bind_unit
  exact good_rawStoreU64 _ _ state (fun s1 => good_rawStoreU64 _ _ s1 (hP hkey))

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)

    (state result : SvmState)

    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)

    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)

    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :

    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧

      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =

        readPubkey state (AccountView.keyPtr authority) := by
  have hgood : Good (entrypoint input) state (fun _ =>
      state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)) := by
    unfold entrypoint
    apply good_bind_step (step_true_of_step (step_rawLoadU64 input state))
    intro count _
    apply good_bind_step (step_require_true (by decide) state)
    intro _ _
    apply good_bind_step (step_parse2 second)
    intro t ht
    obtain ⟨quota, auth, ix, programId⟩ := t
    dsimp only at ht
    obtain ⟨rfl, rfl⟩ := ht
    apply good_bind_step (step_require_true (by decide) state)
    intro _ _
    apply good_bind_step (step_requireNonDup _ state)
    intro _ _
    apply good_bind_step (step_requireNonDup _ state)
    intro _ _
    apply good_bind_step (step_requireWritable _ state)
    intro _ _
    apply good_bind_step (step_requireSigner _ state)
    intro _ hsigner
    apply good_bind_step (step_true_of_step (step_requireKeyEq (by decide) state))
    intro _ _
    apply good_bind_step (step_dataLen _ state)
    intro size _
    apply good_bind_step (step_require_true (by decide) state)
    intro _ _
    apply good_bind_step (step_loadU64 _ _ state)
    intro operation _
    apply good_bind_step (step_loadU64 _ _ state)
    intro first _
    apply good_bind_step (step_loadU64 _ _ state)
    intro secondVal _
    by_cases hop1 : operation = 1
    · simp only [hop1, beq_self_eq_true, ↓reduceIte]
      apply good_initializeQuota
      rw [initialized]
      decide
    · by_cases hop2 : operation = 2
      · simp only [hop2, beq_self_eq_true, ↓reduceIte]
        apply good_reserveQuota
        intro hkey s'
        exact ⟨hsigner, hkey⟩
      · simp only [show (operation == 1) = false from beq_false_of_ne hop1,
          show (operation == 2) = false from beq_false_of_ne hop2]
        exact good_fail (by decide) state _
  cases h : entrypoint input state with
  | ok u s' =>
    cases u
    exact hgood.1 s' h
  | err code s' =>
    have hcode : code = 0 := by
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      exact congrArg Prod.fst accepted
    exact absurd hcode (hgood.2 code s' h)
